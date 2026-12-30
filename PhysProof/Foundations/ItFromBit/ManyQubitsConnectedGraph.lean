import PhysProof.Foundations.ItFromBit.ManyQubitsFromBalls
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Many qubits from a connected interaction graph — n 3-balls read by parts with local turns and a connected interaction graph match relabeled n-qubit states (closure; MState if closed); qubits only, affine questions assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Kronecker

section InteractionGraphs

def UndirectedConnected {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun u v => E u v ∨ E v u) i j

def InteractingEdge {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    (R : ReadByNParts n S P) (i j : Fin n) : Prop :=
  i ≠ j ∧ R.PairInteracts i j

def InteractionGraphConnected {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    (R : ReadByNParts n S P) : Prop :=
  UndirectedConnected (InteractingEdge R)

def pathEdge (n : ℕ) (i j : Fin n) : Prop :=
  i.val + 1 = j.val

def HasSignedPairGen {n : ℕ} (K : Set (NTable n)) (i j : Fin n) (s : Bool) : Prop :=
  i ≠ j ∧ ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
    Keeps K (liftPair i j (signedPairGen s H))

def boolXorFin : {m : ℕ} → (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, s => xor (boolXorFin (fun r => s r.castSucc)) (s (Fin.last _))

def PartPermutationSymmetry {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    (R : ReadByNParts n S P) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∃ e : SameStates P P,
    ∀ qs ρ, (R.joint qs).yes (e.toEquiv ρ) = (R.joint (qs ∘ σ)).yes ρ

theorem interactingEdge_symm {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    {R : ReadByNParts n S P} {i j : Fin n} (h : InteractingEdge R i j) :
    InteractingEdge R j i := by
  rcases h with ⟨hij, Φ, t, ωs, honly, hcorr⟩
  refine ⟨hij.symm, Φ, t, ωs, ?_, ?_⟩
  · intro s νs qs
    have h1 := honly s νs qs
    have hor : (fun k : Fin n => if k = j ∨ k = i then qs k else Question.always S) =
        fun k : Fin n => if k = i ∨ k = j then qs k else Question.always S :=
      funext fun k => by by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp [h1, h2]
    have hfilt : Finset.univ.filter (fun k : Fin n => k ≠ j ∧ k ≠ i) =
        Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j) := by
      ext k; simp [and_comm]
    rw [hor, hfilt]
    exact h1
  · intro hunc
    apply hcorr
    intro q r
    have hpair : ∀ q' r' : Question S, R.pairJoint i j q' r' = R.pairJoint j i r' q' := by
      intro q' r'
      refine congrArg R.joint (funext fun k => ?_)
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij.symm]
        · simp [hki, hkj]
    rw [hpair q r, hpair q (Question.always S), hpair (Question.always S) r, hunc r q, mul_comm]

theorem pathEdge_connected (n : ℕ) : UndirectedConnected (pathEdge n) := by
  have hstep : ∀ (a b : Fin n), a.val ≤ b.val →
      Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) a b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      have hb : b.val < n := b.isLt
      let prev : Fin n := ⟨a.val + d, by omega⟩
      have h1 : Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) a prev :=
        ih prev (by dsimp only [prev]; omega) rfl
      have h2 : pathEdge n prev b := by
        dsimp only [pathEdge, prev]
        omega
      exact Relation.ReflTransGen.tail h1 (Or.inl h2)
  have hsymm : ∀ {a b : Fin n},
      Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) a b →
      Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      exact Relation.ReflTransGen.head (he.elim Or.inr Or.inl) ih
  intro i j
  rcases le_total i.val j.val with hij | hji
  · exact hstep i j hij
  · exact hsymm (hstep j i hji)

theorem interactionGraphConnected_of_edge_graph {n : ℕ} {V U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {P : StateSpace U} (R : ReadByNParts n S P)
    (E : Fin n → Fin n → Prop) (hConn : UndirectedConnected E)
    (hEdges : ∀ i j : Fin n, E i j → i ≠ j ∧ R.PairInteracts i j) :
    InteractionGraphConnected R := by
  intro i j
  induction hConn i j with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    exact Relation.ReflTransGen.tail ih
      (huv.elim (fun h => Or.inl (hEdges _ _ h)) (fun h => Or.inr (hEdges _ _ h)))

theorem interactionGraphConnected_of_path {n : ℕ} {V U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {P : StateSpace U} (R : ReadByNParts (n + 1) S P)
    (hPath : ∀ k : Fin n, R.PairInteracts k.castSucc k.succ) :
    InteractionGraphConnected R :=
  interactionGraphConnected_of_edge_graph R (pathEdge (n + 1)) (pathEdge_connected (n + 1))
    fun i j hij => by
      dsimp only [pathEdge] at hij
      have hj : j.val < n + 1 := j.isLt
      let k : Fin n := ⟨i.val, by omega⟩
      have hki : k.castSucc = i := Fin.ext rfl
      have hkj : k.succ = j := Fin.ext hij
      refine ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩
      rw [← hki, ← hkj]
      exact hPath k

end InteractionGraphs

section SignedPairGraphAlgebra

private theorem pauli_herm_cg (o : Option (Fin 3)) : (pauli o).IsHermitian := by
  rcases o with _ | i
  · exact isHermitian_one
  · fin_cases i <;>
      (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [pauli])

private theorem pauli_mul_tr_cg (a b : Option (Fin 3)) :
    (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  rcases a with _ | i <;> rcases b with _ | j
  · simp [pauli]
  · fin_cases j <;> simp [pauli, trace_fin_two]
  · fin_cases i <;> simp [pauli, trace_fin_two]
  · fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> simp [pauli, trace_fin_two, one_add_one_eq_two])

private theorem pauli_transp_cg (o : Option (Fin 3)) :
    (pauli o)ᵀ = if o = some (1 : Fin 3) then -pauli o else pauli o := by
  rcases o with _ | i
  · simp [pauli]
  · fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli])

private theorem pauliProd_isHermitian_cg {n : ℕ} (α : Fin n → Option (Fin 3)) :
    (pauliProd α).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, pauliProd, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [conjTranspose_apply] using
    congrFun (congrFun (pauli_herm_cg (α i)).eq (x i)) (y i)

private theorem pauliProd_mul_cg {n : ℕ} (α β : Fin n → Option (Fin 3)) (x z : Fin n → Fin 2) :
    (pauliProd α * pauliProd β) x z = ∏ i : Fin n, (pauli (α i) * pauli (β i)) (x i) (z i) := by
  simp only [Matrix.mul_apply, pauliProd]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

private theorem pauli_comm_cyclic_cg (a : Fin 3) :
    ∃ c d : Fin 3,
      Complex.I • (pauli (some c) * pauli (some d) - pauli (some d) * pauli (some c)) =
        (-2 : ℂ) • pauli (some a) := by
  fin_cases a
  · refine ⟨1, 2, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;> (apply Complex.ext <;> simp [pauli] <;> norm_num)
  · refine ⟨2, 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;> (apply Complex.ext <;> simp [pauli] <;> norm_num)
  · refine ⟨0, 1, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;> (apply Complex.ext <;> simp [pauli] <;> norm_num)

private theorem nTableMatrix_add_cg {n : ℕ} (w₁ w₂ : NTable n) :
    nTableMatrix (w₁ + w₂) = nTableMatrix w₁ + nTableMatrix w₂ := by
  simp only [nTableMatrix, Pi.add_apply, Complex.ofReal_add, add_smul, sum_add_distrib, smul_add]

private theorem nTableMatrix_smul_cg {n : ℕ} (c : ℝ) (w : NTable n) :
    nTableMatrix (c • w) = (c : ℂ) • nTableMatrix w := by
  simp only [nTableMatrix, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, ← smul_sum,
    smul_comm ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) (c : ℂ)]

private theorem nMatrixTable_add_cg {n : ℕ} (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable (A + B) = nMatrixTable A + nMatrixTable B := by
  funext α
  simp [nMatrixTable, Matrix.mul_add]

private theorem nMatrixTable_sub_cg {n : ℕ} (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable (A - B) = nMatrixTable A - nMatrixTable B := by
  funext α
  simp [nMatrixTable, Matrix.mul_sub, trace_sub]

private theorem nMatrixTable_smul_real_cg {n : ℕ} (c : ℝ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable ((c : ℂ) • A) = c • nMatrixTable A := by
  funext α
  simp [nMatrixTable, trace_smul, Complex.mul_re]

private theorem nMatrixTable_zero_cg {n : ℕ} :
    nMatrixTable (0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 0 := by
  funext α
  simp [nMatrixTable]

private theorem nUnitaryGen_add_cg {n : ℕ}
    (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nUnitaryGen (A + B) = nUnitaryGen A + nUnitaryGen B := by
  ext w α
  change nMatrixTable (Complex.I • ((A + B) * nTableMatrix w - nTableMatrix w * (A + B))) α =
    nMatrixTable (Complex.I • (A * nTableMatrix w - nTableMatrix w * A)) α +
      nMatrixTable (Complex.I • (B * nTableMatrix w - nTableMatrix w * B)) α
  rw [← Pi.add_apply, ← nMatrixTable_add_cg]
  congr 1
  rw [Matrix.add_mul, Matrix.mul_add, ← smul_add]
  congr 1
  abel

private theorem nUnitaryGen_smul_real_cg {n : ℕ} (c : ℝ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nUnitaryGen ((c : ℂ) • A) = c • nUnitaryGen A := by
  ext w α
  change nMatrixTable (Complex.I • (((c : ℂ) • A) * nTableMatrix w -
      nTableMatrix w * ((c : ℂ) • A))) α =
    c * nMatrixTable (Complex.I • (A * nTableMatrix w - nTableMatrix w * A)) α
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm Complex.I (c : ℂ),
    nMatrixTable_smul_real_cg, Pi.smul_apply, smul_eq_mul]

private theorem nUnitaryGen_zero_cg {n : ℕ} :
    nUnitaryGen (0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 0 := by
  ext w α
  change nMatrixTable (Complex.I • (0 * nTableMatrix w - nTableMatrix w * 0)) α = 0
  simp [nMatrixTable]

private theorem nUnitaryGen_one_cg {n : ℕ} :
    nUnitaryGen (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 0 := by
  ext w α
  change nMatrixTable (Complex.I • (1 * nTableMatrix w - nTableMatrix w * 1)) α = 0
  rw [Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero, nMatrixTable_zero_cg, Pi.zero_apply]

private theorem isHermitian_I_comm_cg {n : ℕ}
    {A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • (A * B - B * A)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hA.eq, hB.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

private theorem nUnitaryGen_comm_cg {n : ℕ}
    {A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    nUnitaryGen A * nUnitaryGen B - nUnitaryGen B * nUnitaryGen A =
      nUnitaryGen (Complex.I • (A * B - B * A)) := by
  ext w α
  let M := nTableMatrix w
  have hM : M.IsHermitian := nTableMatrix_isHermitian w
  change nMatrixTable (Complex.I • (A * nTableMatrix (nMatrixTable (Complex.I • (B * M - M * B))) -
      nTableMatrix (nMatrixTable (Complex.I • (B * M - M * B))) * A)) α -
    nMatrixTable (Complex.I • (B * nTableMatrix (nMatrixTable (Complex.I • (A * M - M * A))) -
      nTableMatrix (nMatrixTable (Complex.I • (A * M - M * A))) * B)) α =
    nMatrixTable (Complex.I • ((Complex.I • (A * B - B * A)) * M -
      M * (Complex.I • (A * B - B * A)))) α
  rw [nTableMatrix_nMatrixTable (isHermitian_I_comm_cg hB hM),
    nTableMatrix_nMatrixTable (isHermitian_I_comm_cg hA hM),
    ← Pi.sub_apply, ← nMatrixTable_sub_cg]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul]
  noncomm_ring

private noncomputable def flipYAtCLM_cg {n : ℕ} (ε : Fin n → Bool) :
    NTable n →L[ℝ] NTable n :=
  LinearMap.toContinuousLinearMap
    { toFun := flipYAt ε
      map_add' := fun _ _ => funext fun _ => by simp only [flipYAt, Pi.add_apply]; ring
      map_smul' := fun _ _ => funext fun _ => by
        simp only [flipYAt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private theorem flipYAt_involutive_cg {n : ℕ} (ε : Fin n → Bool) (w : NTable n) :
    flipYAt ε (flipYAt ε w) = w := by
  funext α
  simp only [flipYAt, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hsq : ∀ i : Fin n,
      (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
        (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 := fun i => by
    split_ifs <;> norm_num
  simp_rw [hsq]
  simp

private theorem flipYAtCLM_mul_self_cg {n : ℕ} (ε : Fin n → Bool) :
    flipYAtCLM_cg ε * flipYAtCLM_cg ε = 1 := by
  ext w α
  exact congrFun (flipYAt_involutive_cg ε w) α

private theorem keeps_flipYAt_image_cg {n : ℕ} {K : Set (NTable n)}
    {X : NTable n →L[ℝ] NTable n} (ε : Fin n → Bool) (hX : Keeps K X) :
    Keeps (flipYAt ε '' K) (flipYAtCLM_cg ε * X * flipYAtCLM_cg ε) := by
  let _ : NormedAlgebra ℚ (NTable n →L[ℝ] NTable n) := NormedAlgebra.restrictScalars ℚ ℝ _
  let u : (NTable n →L[ℝ] NTable n)ˣ :=
    ⟨flipYAtCLM_cg ε, flipYAtCLM_cg ε, flipYAtCLM_mul_self_cg ε, flipYAtCLM_mul_self_cg ε⟩
  rintro t _ ⟨w, hw, rfl⟩
  have e : t • (flipYAtCLM_cg ε * X * flipYAtCLM_cg ε) = u * (t • X) * ↑u⁻¹ := by
    simp [u, mul_assoc]
  rw [e, exp_units_conj]
  refine ⟨exp (t • X) w, hX t w hw, ?_⟩
  symm
  change flipYAt ε (exp (t • X) (flipYAt ε (flipYAt ε w))) = flipYAt ε (exp (t • X) w)
  rw [flipYAt_involutive_cg]

private theorem flipYAt_image_involutive_cg {n : ℕ} (ε : Fin n → Bool) (K : Set (NTable n)) :
    flipYAt ε '' (flipYAt ε '' K) = K := by
  ext w
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rwa [flipYAt_involutive_cg]
  · intro hw
    exact ⟨flipYAt ε w, ⟨w, hw, rfl⟩, flipYAt_involutive_cg ε w⟩

private theorem isClosed_flipYAt_image_cg {n : ℕ} {K : Set (NTable n)} (hKcl : IsClosed K)
    (ε : Fin n → Bool) : IsClosed (flipYAt ε '' K) := by
  have himg : flipYAt ε '' K = flipYAtCLM_cg ε ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change flipYAt ε (flipYAt ε z) ∈ K
      rwa [flipYAt_involutive_cg]
    · intro hw
      exact ⟨flipYAt ε w, hw, flipYAt_involutive_cg ε w⟩
  rw [himg]
  exact hKcl.preimage (flipYAtCLM_cg ε).continuous

private def flipRowYAt_cg (b : Bool) (ζ : Row (Fin 3)) : Row (Fin 3) :=
  fun o => if b = true ∧ o = some (1 : Fin 3) then -ζ o else ζ o

private theorem evN_apply_cg {n : ℕ} (ξ : Fin n → Row (Fin 3)) (w : NTable n) :
    evN ξ w = ∑ α : Fin n → Option (Fin 3), (∏ i : Fin n, ξ i (α i)) * w α := by
  simp [evN]

private theorem evN_flipYAt_cg {n : ℕ} (ε : Fin n → Bool) (ξ : Fin n → Row (Fin 3))
    (w : NTable n) :
    evN ξ (flipYAt ε w) = evN (fun i => flipRowYAt_cg (ε i) (ξ i)) w := by
  simp only [evN_apply_cg, flipYAt]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [flipRowYAt_cg]
  split_ifs <;> ring

private theorem nChanceTables_flipYAt_cg {n : ℕ} {K : Set (NTable n)}
    (hK : NChanceTables n K) (ε : Fin n → Bool) : NChanceTables n (flipYAt ε '' K) := by
  have href : ∀ (b : Bool) (x : E 3),
      flipRowYAt_cg b (one + hat x) = one + hat (if b then reflectYVec x else x) := fun b x => by
    ext o
    cases b
    · simp [flipRowYAt_cg]
    · rcases o with _ | k
      · simp [flipRowYAt_cg, one, hat]
      · fin_cases k <;> simp [flipRowYAt_cg, one, hat, reflectYVec]
  have hnorm : ∀ (b : Bool) (x : E 3), ‖if b then reflectYVec x else x‖ = ‖x‖ := fun b x => by
    cases b
    · simp
    · simp only [ite_true]
      have hsq : ‖reflectYVec x‖ ^ 2 = ‖x‖ ^ 2 := by simp [norm_sq_three, reflectYVec]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  refine ⟨isClosed_flipYAt_image_cg hK.closed ε, ?_, ?_, ?_⟩
  · intro x hx
    let x' : Fin n → E 3 := fun i => if ε i then reflectYVec (x i) else x i
    have hx' : ∀ i, ‖x' i‖ ≤ 1 := fun i => by rw [hnorm]; exact hx i
    refine ⟨tensN (fun i => one + hat (x' i)), hK.product_mem x' hx', ?_⟩
    funext α
    simp only [flipYAt, tensN, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hε : ε i
    · simp [x', hε]
    · simp only [x', hε, ite_true, true_and]
      rcases α i with _ | k
      · simp [one, hat]
      · fin_cases k <;> simp [one, hat, reflectYVec]
  · rintro _ ⟨w, hw, rfl⟩
    rw [evN_flipYAt_cg]
    have hone : (fun i : Fin n => flipRowYAt_cg (ε i) (one : Row (Fin 3))) = fun _ => one := by
      funext i; ext o; rcases o with _ | k <;> simp [flipRowYAt_cg, one]
    rw [hone]
    exact hK.total w hw
  · rintro _ ⟨w, hw, rfl⟩ u hu
    rw [evN_flipYAt_cg]
    simp_rw [href]
    exact hK.chance w hw (fun i => if ε i then reflectYVec (u i) else u i)
      (fun i => by rw [hnorm]; exact hu i)

private theorem flipSecondYOp_mul_self_cg : flipSecondYOp * flipSecondYOp = 1 := by
  ext w p
  change flipSecondY (flipSecondY w) p = w p
  simp only [flipSecondY]
  split_ifs <;> simp

private noncomputable def flipPairOp_cg (b1 b2 : Bool) : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w p =>
        (if b1 = true ∧ p.1 = some (1 : Fin 3) then (-1 : ℝ) else 1) *
        (if b2 = true ∧ p.2 = some (1 : Fin 3) then (-1 : ℝ) else 1) * w p
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private theorem flipPairOp_conj_unitaryGen_cg
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    flipPairOp_cg true true * unitaryGen H * flipPairOp_cg true true = unitaryGen (-Hᵀ) := by
  have hkronT : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := fun _ _ => rfl
  have hkron_neg_l : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (-A) ⊗ₖ B = -(A ⊗ₖ B) := fun A B => by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
  have hkron_neg_r : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B => by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
  have htm_T : ∀ w : Table (Fin 3), tableMatrix (flipPairOp_cg true true w) = (tableMatrix w)ᵀ := by
    intro w
    simp only [tableMatrix, Matrix.transpose_smul, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hkronT, pauli_transp_cg p.1, pauli_transp_cg p.2]
    simp only [flipPairOp_cg, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, true_and]
    split_ifs <;> simp [hkron_neg_l, hkron_neg_r]
  have hmt_T : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      flipPairOp_cg true true (matrixTable M) = matrixTable Mᵀ := by
    intro M
    funext p
    simp only [flipPairOp_cg, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, true_and, matrixTable]
    have htr : ((pauli p.1 ⊗ₖ pauli p.2) * Mᵀ).trace =
        (((pauli p.1)ᵀ ⊗ₖ (pauli p.2)ᵀ) * M).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        hkronT, Matrix.trace_mul_comm]
    rw [htr, pauli_transp_cg p.1, pauli_transp_cg p.2]
    split_ifs <;> simp [hkron_neg_l, hkron_neg_r]
  ext w p
  change (flipPairOp_cg true true (matrixTable (Complex.I •
    (H * tableMatrix (flipPairOp_cg true true w) -
      tableMatrix (flipPairOp_cg true true w) * H)))) p =
    matrixTable (Complex.I • ((-Hᵀ) * tableMatrix w - tableMatrix w * (-Hᵀ))) p
  rw [htm_T, hmt_T]
  have hmat : (Complex.I • (H * (tableMatrix w)ᵀ - (tableMatrix w)ᵀ * H))ᵀ =
      Complex.I • ((-Hᵀ) * tableMatrix w - tableMatrix w * (-Hᵀ)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hmat]

private theorem flipYAt_conj_liftPair_signedPairGen_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (ε : Fin n → Bool) (s : Bool) (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    flipYAtCLM_cg ε * liftPair i j (signedPairGen s H) * flipYAtCLM_cg ε =
      liftPair i j (signedPairGen (xor (xor s (ε i)) (ε j)) (if ε i then -Hᵀ else H)) := by
  have hconj_lift : ∀ A : Table (Fin 3) →L[ℝ] Table (Fin 3),
      flipYAtCLM_cg ε * liftPair i j A * flipYAtCLM_cg ε =
        liftPair i j (flipPairOp_cg (ε i) (ε j) * A * flipPairOp_cg (ε i) (ε j)) := by
    intro A
    ext w α
    change flipYAt ε (liftPair i j A (flipYAt ε w)) α = _
    let cRest : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j,
      if ε k = true ∧ α k = some (1 : Fin 3) then (-1 : ℝ) else 1
    have hcRest_sq : cRest * cRest = 1 := by
      simp only [cRest, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ => by split_ifs <;> norm_num
    have hsign_split : ∀ (β : Fin n → Option (Fin 3)),
        (∀ k, k ≠ i → k ≠ j → β k = α k) →
        (∏ k : Fin n, if ε k = true ∧ β k = some (1 : Fin 3) then (-1 : ℝ) else 1) =
          cRest * (if ε i = true ∧ β i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
            (if ε j = true ∧ β j = some (1 : Fin 3) then (-1 : ℝ) else 1) := by
      intro β hβ
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest_eq : ∏ k ∈ (Finset.univ.erase i).erase j,
          (if ε k = true ∧ β k = some (1 : Fin 3) then (-1 : ℝ) else 1) = cRest := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        rw [hβ k hki hkj]
      rw [hrest_eq]
      ring
    have hslice_eq : slicePair i j α (flipYAt ε w) =
        cRest • flipPairOp_cg (ε i) (ε j) (slicePair i j α w) := by
      funext ⟨a, b⟩
      change flipYAt ε w (Function.update (Function.update α i a) j b) = _
      simp only [flipYAt]
      rw [hsign_split (Function.update (Function.update α i a) j b) (fun k hki hkj => by
        simp [hki, hkj])]
      simp only [Function.update_of_ne hij, Function.update_self, Pi.smul_apply, smul_eq_mul,
        flipPairOp_cg, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        slicePair]
      ring
    simp only [flipYAt]
    rw [hsign_split α (fun _ _ _ => rfl)]
    change _ * A (slicePair i j α (flipYAt ε w)) (α i, α j) = _
    rw [hslice_eq, map_smul, Pi.smul_apply, smul_eq_mul]
    change _ = (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      (if ε j = true ∧ α j = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      A (flipPairOp_cg (ε i) (ε j) (slicePair i j α w)) (α i, α j)
    linear_combination (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      (if ε j = true ∧ α j = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      A (flipPairOp_cg (ε i) (ε j) (slicePair i j α w)) (α i, α j) * hcRest_sq
  have hflipFT : flipPairOp_cg false true = flipSecondYOp := by
    ext w p
    simp only [flipPairOp_cg, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, false_and, ↓reduceIte, one_mul, true_and]
    split_ifs <;> ring
  have hflipFF : flipPairOp_cg false false = 1 := by
    ext w p
    simp [flipPairOp_cg]
  have hflipTF : flipPairOp_cg true false = flipPairOp_cg true true * flipSecondYOp := by
    ext w p
    change (if true = true ∧ p.1 = some (1 : Fin 3) then (-1 : ℝ) else 1) *
        (if false = true ∧ p.2 = some (1 : Fin 3) then (-1 : ℝ) else 1) * w p =
      flipPairOp_cg true true (flipSecondYOp w) p
    simp only [flipPairOp_cg, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, false_and, ↓reduceIte, mul_one, true_and]
    split_ifs <;> ring
  have hflipTT_comm :
      flipPairOp_cg true true * flipSecondYOp = flipSecondYOp * flipPairOp_cg true true := by
    ext w p
    change flipPairOp_cg true true (flipSecondYOp w) p =
      flipSecondYOp (flipPairOp_cg true true w) p
    simp only [flipPairOp_cg, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, true_and]
    split_ifs <;> ring
  have hflipTT_conj :
      flipPairOp_cg true true * unitaryGen H * flipPairOp_cg true true = unitaryGen (-Hᵀ) :=
    flipPairOp_conj_unitaryGen_cg H
  rw [hconj_lift]
  refine congrArg (liftPair i j) ?_
  cases hεi : ε i <;> cases hεj : ε j <;> cases s
  · simp [signedPairGen, hflipFF]
  · simp [signedPairGen, hflipFF]
  · simp [signedPairGen, hflipFT]
  · simp only [signedPairGen, Bool.bne_false, Bool.bne_true, Bool.not_true, ite_true, hflipFT]
    calc flipSecondYOp * (flipSecondYOp * unitaryGen H * flipSecondYOp) * flipSecondYOp
        = (flipSecondYOp * flipSecondYOp) * unitaryGen H * (flipSecondYOp * flipSecondYOp) := by
            simp only [mul_assoc]
      _ = unitaryGen H := by rw [flipSecondYOp_mul_self_cg, one_mul, mul_one]
  · simp only [signedPairGen, Bool.bne_true, Bool.bne_false, Bool.not_false, ite_true, hflipTF]
    calc flipPairOp_cg true true * flipSecondYOp * unitaryGen H *
          (flipPairOp_cg true true * flipSecondYOp)
        = (flipSecondYOp * flipPairOp_cg true true) * unitaryGen H *
            (flipPairOp_cg true true * flipSecondYOp) := by rw [hflipTT_comm]
      _ = flipSecondYOp * (flipPairOp_cg true true * unitaryGen H *
            flipPairOp_cg true true) * flipSecondYOp := by simp only [mul_assoc]
      _ = flipSecondYOp * unitaryGen (-Hᵀ) * flipSecondYOp := by rw [hflipTT_conj]
  · simp only [signedPairGen, Bool.bne_true, Bool.bne_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hflipTF]
    calc flipPairOp_cg true true * flipSecondYOp *
          (flipSecondYOp * unitaryGen H * flipSecondYOp) *
          (flipPairOp_cg true true * flipSecondYOp)
        = (flipPairOp_cg true true * (flipSecondYOp * flipSecondYOp)) * unitaryGen H *
            (flipSecondYOp * (flipSecondYOp * flipPairOp_cg true true)) := by
              conv_lhs =>
                arg 2
                rw [hflipTT_comm]
              simp only [mul_assoc]
      _ = flipPairOp_cg true true * unitaryGen H * flipPairOp_cg true true := by
              rw [flipSecondYOp_mul_self_cg, mul_one, ← mul_assoc flipSecondYOp flipSecondYOp,
                flipSecondYOp_mul_self_cg, one_mul]
      _ = unitaryGen (-Hᵀ) := hflipTT_conj
  · simp only [signedPairGen, Bool.bne_true, Bool.false_eq_true, ↓reduceIte]
    exact hflipTT_conj
  · simp only [signedPairGen, Bool.bne_true, ite_true]
    calc flipPairOp_cg true true * (flipSecondYOp * unitaryGen H * flipSecondYOp) *
          flipPairOp_cg true true
        = (flipPairOp_cg true true * flipSecondYOp) * unitaryGen H *
            (flipSecondYOp * flipPairOp_cg true true) := by simp only [mul_assoc]
      _ = (flipSecondYOp * flipPairOp_cg true true) * unitaryGen H *
            (flipPairOp_cg true true * flipSecondYOp) := by rw [hflipTT_comm]
      _ = flipSecondYOp * (flipPairOp_cg true true * unitaryGen H *
            flipPairOp_cg true true) * flipSecondYOp := by simp only [mul_assoc]
      _ = flipSecondYOp * unitaryGen (-Hᵀ) * flipSecondYOp := by rw [hflipTT_conj]

private noncomputable def swapPairOp_cg : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w p => w (p.2, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem liftPair_swap_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Table (Fin 3) →L[ℝ] Table (Fin 3)) :
    liftPair j i A = liftPair i j (swapPairOp_cg * A * swapPairOp_cg) := by
  ext w α
  change A (slicePair j i α w) (α j, α i) =
    A (swapPairOp_cg (slicePair i j α w)) (α j, α i)
  refine congrArg (fun u => A u (α j, α i)) (funext fun ⟨a, b⟩ => ?_)
  change w (Function.update (Function.update α j a) i b) =
    w (Function.update (Function.update α i b) j a)
  rw [Function.update_comm hij.symm]

private theorem swapPairOp_conj_unitaryGen_cg (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapPairOp_cg * unitaryGen H * swapPairOp_cg =
      unitaryGen (H.submatrix Prod.swap Prod.swap) := by
  have hkron_sw : ∀ a b : Option (Fin 3),
      (pauli b ⊗ₖ pauli a).submatrix Prod.swap Prod.swap = pauli a ⊗ₖ pauli b := fun a b => by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
  have htm_sw : ∀ w : Table (Fin 3),
      tableMatrix (swapPairOp_cg w) = (tableMatrix w).submatrix Prod.swap Prod.swap := by
    intro w
    ext p q
    simp only [tableMatrix, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    congr 1
    let sw : (Option (Fin 3) × Option (Fin 3)) ≃ (Option (Fin 3) × Option (Fin 3)) :=
      Equiv.prodComm _ _
    refine (Fintype.sum_equiv sw _ _ fun r => ?_).symm
    rcases r with ⟨a, b⟩
    simp [sw, swapPairOp_cg, Matrix.kroneckerMap_apply, mul_comm]
  have hmt_sw : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      swapPairOp_cg (matrixTable M) = matrixTable (M.submatrix Prod.swap Prod.swap) := by
    intro M
    funext ⟨a, b⟩
    change ((pauli b ⊗ₖ pauli a) * M).trace.re =
      ((pauli a ⊗ₖ pauli b) * M.submatrix Prod.swap Prod.swap).trace.re
    congr 1
    rw [← hkron_sw a b]
    have hmul : (pauli b ⊗ₖ pauli a).submatrix Prod.swap Prod.swap *
        M.submatrix Prod.swap Prod.swap =
        ((pauli b ⊗ₖ pauli a) * M).submatrix Prod.swap Prod.swap := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact (Equiv.prodComm (Fin 2) (Fin 2)).sum_comp fun r =>
        (pauli b ⊗ₖ pauli a) p.swap r * M r q.swap
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact ((Equiv.prodComm (Fin 2) (Fin 2)).sum_comp fun r =>
      ((pauli b ⊗ₖ pauli a) * M) r r).symm
  have hsub_mul : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      A.submatrix Prod.swap Prod.swap * B.submatrix Prod.swap Prod.swap =
        (A * B).submatrix Prod.swap Prod.swap := fun A B => by
    ext p q
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact (Equiv.prodComm (Fin 2) (Fin 2)).sum_comp fun r => A p.swap r * B r q.swap
  ext w p
  change swapPairOp_cg (matrixTable (Complex.I •
    (H * tableMatrix (swapPairOp_cg w) - tableMatrix (swapPairOp_cg w) * H))) p =
    matrixTable (Complex.I • (H.submatrix Prod.swap Prod.swap * tableMatrix w -
      tableMatrix w * H.submatrix Prod.swap Prod.swap)) p
  rw [htm_sw, hmt_sw]
  have hmat : (Complex.I • (H * (tableMatrix w).submatrix Prod.swap Prod.swap -
      (tableMatrix w).submatrix Prod.swap Prod.swap * H)).submatrix Prod.swap Prod.swap =
      Complex.I • (H.submatrix Prod.swap Prod.swap * tableMatrix w -
        tableMatrix w * H.submatrix Prod.swap Prod.swap) := by
    have hsw_inv : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (M.submatrix Prod.swap Prod.swap).submatrix Prod.swap Prod.swap = M := fun M => by
      ext ⟨a, b⟩ ⟨c, d⟩; rfl
    have hsm : ∀ (c : ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        (c • M).submatrix Prod.swap Prod.swap = c • M.submatrix Prod.swap Prod.swap :=
      fun _ _ => rfl
    have hsb : ∀ (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        (A - B).submatrix Prod.swap Prod.swap =
          A.submatrix Prod.swap Prod.swap - B.submatrix Prod.swap Prod.swap := fun _ _ => rfl
    rw [hsm, hsb, ← hsub_mul, ← hsub_mul, hsw_inv]
  rw [hmat]

theorem hasSignedPairGen_symm {n : ℕ} {K : Set (NTable n)} {i j : Fin n} {s : Bool}
    (h : HasSignedPairGen K i j s) : HasSignedPairGen K j i s := by
  refine ⟨h.1.symm, fun H hH => ?_⟩
  rw [liftPair_swap_cg h.1]
  let Hsw : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := H.submatrix Prod.swap Prod.swap
  have hHsw : Hsw.IsHermitian := by
    ext p q
    change star (H q.swap p.swap) = H p.swap q.swap
    simpa [conjTranspose_apply] using congrFun (congrFun hH.eq p.swap) q.swap
  cases s
  · simp only [signedPairGen, Bool.false_eq_true, ↓reduceIte]
    rw [swapPairOp_conj_unitaryGen_cg H]
    exact h.2 Hsw hHsw
  · simp only [signedPairGen, ↓reduceIte]
    have hsw_flip : swapPairOp_cg * flipSecondYOp * swapPairOp_cg =
        flipPairOp_cg true true * flipSecondYOp := by
      ext w ⟨a, b⟩
      change (if a = some (1 : Fin 3) then -w (a, b) else w (a, b)) =
        flipPairOp_cg true true (flipSecondYOp w) (a, b)
      simp only [flipPairOp_cg, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, true_and]
      split_ifs <;> ring
    have hsw_sq : swapPairOp_cg * swapPairOp_cg = 1 := by ext w ⟨a, b⟩; rfl
    have hcomm : flipPairOp_cg true true * flipSecondYOp =
        flipSecondYOp * flipPairOp_cg true true := by
      ext w p
      change flipPairOp_cg true true (flipSecondYOp w) p =
        flipSecondYOp (flipPairOp_cg true true w) p
      simp only [flipPairOp_cg, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, true_and]
      split_ifs <;> ring
    have heq : swapPairOp_cg * (flipSecondYOp * unitaryGen H * flipSecondYOp) * swapPairOp_cg =
        flipSecondYOp * unitaryGen (-Hswᵀ) * flipSecondYOp := by
      have hstep1 :
          (swapPairOp_cg * flipSecondYOp * swapPairOp_cg) *
            (swapPairOp_cg * unitaryGen H * swapPairOp_cg) *
            (swapPairOp_cg * flipSecondYOp * swapPairOp_cg) =
          swapPairOp_cg * (flipSecondYOp * unitaryGen H * flipSecondYOp) * swapPairOp_cg := by
        calc (swapPairOp_cg * flipSecondYOp * swapPairOp_cg) *
              (swapPairOp_cg * unitaryGen H * swapPairOp_cg) *
              (swapPairOp_cg * flipSecondYOp * swapPairOp_cg)
            = swapPairOp_cg * flipSecondYOp * (swapPairOp_cg * swapPairOp_cg) * unitaryGen H *
                (swapPairOp_cg * swapPairOp_cg) * flipSecondYOp * swapPairOp_cg := by
              simp only [mul_assoc]
          _ = swapPairOp_cg * (flipSecondYOp * unitaryGen H * flipSecondYOp) * swapPairOp_cg := by
              rw [hsw_sq, mul_one, mul_one]; simp only [mul_assoc]
      calc swapPairOp_cg * (flipSecondYOp * unitaryGen H * flipSecondYOp) * swapPairOp_cg
          = (swapPairOp_cg * flipSecondYOp * swapPairOp_cg) *
              (swapPairOp_cg * unitaryGen H * swapPairOp_cg) *
              (swapPairOp_cg * flipSecondYOp * swapPairOp_cg) := hstep1.symm
        _ = (flipPairOp_cg true true * flipSecondYOp) * unitaryGen Hsw *
              (flipPairOp_cg true true * flipSecondYOp) := by
            rw [hsw_flip, swapPairOp_conj_unitaryGen_cg]
        _ = (flipSecondYOp * flipPairOp_cg true true) * unitaryGen Hsw *
              (flipPairOp_cg true true * flipSecondYOp) := by
            conv_lhs => arg 1; arg 1; rw [hcomm]
        _ = flipSecondYOp * (flipPairOp_cg true true * unitaryGen Hsw *
              flipPairOp_cg true true) * flipSecondYOp := by simp only [mul_assoc]
        _ = flipSecondYOp * unitaryGen (-Hswᵀ) * flipSecondYOp := by
            rw [flipPairOp_conj_unitaryGen_cg]
    rw [heq]
    have hHswT : (-Hswᵀ).IsHermitian := by
      ext p q
      simpa [conjTranspose_apply, transpose_apply] using
        congrArg (fun z => -z) (congrFun (congrFun hHsw.eq q) p)
    exact h.2 (-Hswᵀ) hHswT

private noncomputable def marginalPair_cg {n : ℕ} (i j : Fin n) :
    NTable n →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w p => w (Function.update (Function.update (fun _ => none) i p.1) j p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem marginalPair_liftPair_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Table (Fin 3) →L[ℝ] Table (Fin 3)) (w : NTable n) :
    marginalPair_cg i j (liftPair i j A w) = A (marginalPair_cg i j w) := by
  funext ⟨a, b⟩
  let α : Fin n → Option (Fin 3) := Function.update (Function.update (fun _ => none) i a) j b
  have hαi : α i = a := by simp [α, hij]
  have hαj : α j = b := by simp [α]
  change A (slicePair i j α w) (α i, α j) = A (marginalPair_cg i j w) (a, b)
  rw [hαi, hαj]
  refine congrArg (fun u => A u (a, b)) (funext fun ⟨p, q⟩ => ?_)
  change w (Function.update (Function.update α i p) j q) =
    w (Function.update (Function.update (fun _ => none) i p) j q)
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [α, hki, hkj]

private theorem marginalPair_exp_liftPair_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Table (Fin 3) →L[ℝ] Table (Fin 3)) (t : ℝ) (w : NTable n) :
    marginalPair_cg i j (exp (t • liftPair i j A) w) =
      exp (t • A) (marginalPair_cg i j w) := by
  have hpow : ∀ k : ℕ,
      marginalPair_cg i j (((t • liftPair i j A) ^ k) w) =
        ((t • A) ^ k) (marginalPair_cg i j w) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change marginalPair_cg i j (t • liftPair i j A (((t • liftPair i j A) ^ k) w)) =
        t • A (((t • A) ^ k) (marginalPair_cg i j w))
      rw [map_smul, marginalPair_liftPair_cg hij, ih]
  have hs1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • liftPair i j A)).mapL
    (ContinuousLinearMap.apply ℝ (NTable n) w)).mapL (marginalPair_cg i j)
  have hs2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
    (ContinuousLinearMap.apply ℝ (Table (Fin 3)) (marginalPair_cg i j w))
  have hterm : (fun k : ℕ => marginalPair_cg i j (((k.factorial : ℝ)⁻¹ •
      ((t • liftPair i j A) ^ k)) w)) =
      fun k : ℕ => ((k.factorial : ℝ)⁻¹ • ((t • A) ^ k)) (marginalPair_cg i j w) := by
    funext k
    change marginalPair_cg i j ((k.factorial : ℝ)⁻¹ • ((t • liftPair i j A) ^ k) w) =
      (k.factorial : ℝ)⁻¹ • ((t • A) ^ k) (marginalPair_cg i j w)
    rw [map_smul, hpow k]
  have hs1' : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • ((t • A) ^ k)) (marginalPair_cg i j w))
      (marginalPair_cg i j (exp (t • liftPair i j A) w)) := by
    rw [← hterm]
    exact hs1
  exact hs1'.unique hs2

private theorem keeps_marginalPair_cg {n : ℕ} {K : Set (NTable n)} {i j : Fin n} (hij : i ≠ j)
    {A : Table (Fin 3) →L[ℝ] Table (Fin 3)} (hA : Keeps K (liftPair i j A)) :
    Keeps (closure (marginalPair_cg i j '' K)) A := by
  intro t
  have hmaps : Set.MapsTo (fun z => exp (t • A) z) (marginalPair_cg i j '' K)
      (closure (marginalPair_cg i j '' K)) := by
    rintro _ ⟨w, hw, rfl⟩
    change exp (t • A) (marginalPair_cg i j w) ∈ closure (marginalPair_cg i j '' K)
    rw [← marginalPair_exp_liftPair_cg hij]
    exact subset_closure ⟨exp (t • liftPair i j A) w, hA t w hw, rfl⟩
  intro w hw
  have hcl := hmaps.closure (exp (t • A)).continuous hw
  rwa [closure_closure] at hcl

private theorem chanceTables_marginalPair_cg {n : ℕ} {K : Set (NTable n)}
    (hK : NChanceTables n K) {i j : Fin n} (hij : i ≠ j) :
    ChanceTables (closure (marginalPair_cg i j '' K)) := by
  let M := marginalPair_cg i j
  have hM_ev : ∀ (ξ η : Row (Fin 3)) (w : NTable n),
      ev ξ η (M w) = evN (fun l : Fin n => if l = i then ξ else if l = j then η else one) w := by
    intro ξ η w
    rw [ev_apply, evN_apply_cg]
    let f : Option (Fin 3) × Option (Fin 3) → (Fin n → Option (Fin 3)) :=
      fun p => Function.update (Function.update (fun _ => none) i p.1) j p.2
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∏ l ∈ (Finset.univ.erase i).erase j,
            (if l = i then ξ else if l = j then η else one) (f (a, b) l) = 1 :=
          Finset.prod_eq_one fun l hl => by
            have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
            have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
            simp [f, hli, hlj, one]
        rw [hrest, mul_one]
        simp [f, hij, hij.symm]
      · intro p _ q _ hpq
        have hi' := congrFun hpq i
        have hj' := congrFun hpq j
        simp only [f, Function.update_of_ne hij, Function.update_self] at hi' hj'
        exact Prod.ext hi' hj'
    · intro β _ hβ
      have hex : ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ β l ≠ none := by
        by_contra hall
        push Not at hall
        apply hβ
        refine Finset.mem_image.2 ⟨(β i, β j), Finset.mem_univ _, funext fun l => ?_⟩
        by_cases hlj : l = j
        · subst hlj; simp [f]
        · by_cases hli : l = i
          · subst hli; simp [f, hij]
          · simp [f, hli, hlj, hall l hli hlj]
      obtain ⟨l, hli, hlj, hlβ⟩ := hex
      have hzero : ∏ m : Fin n,
          (if m = i then ξ else if m = j then η else one) (β m) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
        simp only [hli, hlj, ite_false, one]
        rcases hβl : β l with _ | a
        · exact absurd hβl hlβ
        · rfl
      rw [hzero, zero_mul]
  refine ⟨isClosed_closure, ?_, ?_, ?_⟩
  · intro x y hx hy
    let x' : Fin n → E 3 := fun l => if l = i then x else if l = j then y else 0
    have hx' : ∀ l, ‖x' l‖ ≤ 1 := fun l => by
      dsimp only [x']; split_ifs <;> simp [hx, hy]
    refine subset_closure ⟨tensN (fun l => one + hat (x' l)), hK.product_mem x' hx', ?_⟩
    funext ⟨a, b⟩
    simp only [marginalPair_cg, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, tensN, tens_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∏ l ∈ (Finset.univ.erase i).erase j,
        ((one + hat (x' l) : Row (Fin 3))
          (Function.update (Function.update (fun _ => none) i a) j b l)) = 1 :=
      Finset.prod_eq_one fun l hl => by
        have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
        have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
        simp [hli, hlj, one, hat]
    rw [hrest, mul_one]
    simp [x', hij, hij.symm]
  · intro w hw
    have hcl : IsClosed {z : Table (Fin 3) | ev one one z = 1} :=
      isClosed_eq (ev one one).continuous continuous_const
    refine closure_minimal ?_ hcl hw
    rintro _ ⟨v, hv, rfl⟩
    change ev one one (M v) = 1
    rw [hM_ev]
    have heq : (fun l : Fin n => if l = i then (one : Row (Fin 3))
        else if l = j then one else one) = fun _ => one := by
      funext l; split_ifs <;> rfl
    rw [heq]
    exact hK.total v hv
  · intro w hw u v hu hv
    have hcl : IsClosed {z : Table (Fin 3) | 0 ≤ ev (one + hat u) (one + hat v) z} :=
      isClosed_le continuous_const (ev (one + hat u) (one + hat v)).continuous
    refine closure_minimal ?_ hcl hw
    rintro _ ⟨z, hz, rfl⟩
    change 0 ≤ ev (one + hat u) (one + hat v) (M z)
    rw [hM_ev]
    let u0 : Fin n → E 3 := fun l => if l = i then u else if l = j then v else axis 0
    have hpos : ∀ (s : Finset (Fin n)) (f : Fin n → E 3), (∀ l, ‖f l‖ = 1) →
        0 ≤ evN (fun l : Fin n => if l ∈ s then one else one + hat (f l)) z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro f hf
        simpa using hK.chance z hz f hf
      | @insert m s hm ih =>
        intro f hf
        have h1 := ih f hf
        have h2 := ih (Function.update f m (-f m)) (fun l => by
          by_cases hlm : l = m
          · subst hlm; simp [hf l]
          · simp [hlm, hf l])
        have havg : 2 * evN (fun l => if l ∈ insert m s then one else one + hat (f l)) z =
            evN (fun l => if l ∈ s then one else one + hat (f l)) z +
            evN (fun l => if l ∈ s then one else one + hat (Function.update f m (-f m) l)) z := by
          simp only [evN_apply_cg, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← add_mul, ← mul_assoc]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
          have hr1 : ∏ l ∈ Finset.univ.erase m,
              (if l ∈ insert m s then one else one + hat (f l)) (α l) =
              ∏ l ∈ Finset.univ.erase m, (if l ∈ s then one else one + hat (f l)) (α l) :=
            Finset.prod_congr rfl fun l hl => by
              simp [Finset.mem_insert, (Finset.mem_erase.1 hl).1]
          have hr2 : ∏ l ∈ Finset.univ.erase m,
              (if l ∈ s then one else one + hat (Function.update f m (-f m) l)) (α l) =
              ∏ l ∈ Finset.univ.erase m, (if l ∈ s then one else one + hat (f l)) (α l) :=
            Finset.prod_congr rfl fun l hl => by
              simp [(Finset.mem_erase.1 hl).1]
          rw [hr1, hr2, ← add_mul, ← mul_assoc]
          congr 1
          simp only [Finset.mem_insert_self, ite_true, hm, ite_false, Function.update_self,
            Pi.add_apply, map_neg, Pi.neg_apply]
          ring
        linarith
    have hrest := hpos ((Finset.univ.erase i).erase j) u0 (fun l => by
      dsimp only [u0]; split_ifs <;> simp [hu, hv])
    have hmatch : (fun l : Fin n => if l ∈ (Finset.univ.erase i).erase j then one
        else one + hat (u0 l)) =
        fun l : Fin n => if l = i then one + hat u else if l = j then one + hat v else one := by
      funext l
      by_cases hli : l = i
      · subst hli; simp [u0]
      · by_cases hlj : l = j
        · subst hlj; simp [u0, hli]
        · simp [hli, hlj]
    rwa [← hmatch]

private theorem chanceTables_flipSecondY_cg {S : Set (Table (Fin 3))} (hS : ChanceTables S) :
    ChanceTables (flipSecondY '' S) := by
  have hinv : ∀ w : Table (Fin 3), flipSecondY (flipSecondY w) = w := fun w => by
    funext p; simp only [flipSecondY]; split_ifs <;> simp
  have himg : flipSecondY '' S = flipSecondYOp ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change flipSecondY (flipSecondY z) ∈ S
      rwa [hinv]
    · intro hw
      exact ⟨flipSecondY w, hw, hinv w⟩
  have hnorm : ∀ y : E 3, ‖reflectYVec y‖ = ‖y‖ := fun y => by
    have hsq : ‖reflectYVec y‖ ^ 2 = ‖y‖ ^ 2 := by simp [norm_sq_three, reflectYVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hev : ∀ (ξ : Row (Fin 3)) (y : E 3) (w : Table (Fin 3)),
      ev ξ (one + hat y) (flipSecondY w) = ev ξ (one + hat (reflectYVec y)) w := fun ξ y w => by
    simp only [ev_apply, flipSecondY]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    rcases b with _ | k
    · simp [one, hat]
    · fin_cases k <;> simp [one, hat, reflectYVec]
  refine ⟨himg ▸ hS.closed.preimage flipSecondYOp.continuous, ?_, ?_, ?_⟩
  · intro x y hx hy
    refine ⟨tens (one + hat x) (one + hat (reflectYVec y)),
      hS.product_mem x (reflectYVec y) hx (by rwa [hnorm]), ?_⟩
    funext ⟨a, b⟩
    simp only [flipSecondY, tens_apply]
    rcases b with _ | k
    · simp [one, hat]
    · fin_cases k <;> simp [one, hat, reflectYVec]
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : ev one one (flipSecondY w) = ev one one w := by
      simp only [ev_apply, flipSecondY]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      rcases b with _ | k <;> simp [one]
    rw [h1]
    exact hS.total w hw
  · rintro _ ⟨w, hw, rfl⟩ u v hu hv
    rw [hev]
    exact hS.chance w hw u (reflectYVec v) hu (by rwa [hnorm])

theorem hasSignedPairGen_unique {n : ℕ} {K : Set (NTable n)} (hK : NChanceTables n K)
    {i j : Fin n} {s₁ s₂ : Bool}
    (h1 : HasSignedPairGen K i j s₁) (h2 : HasSignedPairGen K i j s₂) :
    s₁ = s₂ := by
  by_contra hne
  have hFT : HasSignedPairGen K i j false ∧ HasSignedPairGen K i j true := by
    cases s₁ <;> cases s₂
    · exact absurd rfl hne
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
    · exact absurd rfl hne
  let S : Set (Table (Fin 3)) := closure (marginalPair_cg i j '' K)
  have hS : ChanceTables S := chanceTables_marginalPair_cg hK h1.1
  have hSF : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps S (unitaryGen H) := fun H hH =>
    keeps_marginalPair_cg h1.1 (by simpa [signedPairGen] using hFT.1.2 H hH)
  have hST : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps S (flipSecondYOp * unitaryGen H * flipSecondYOp) := fun H hH =>
    keeps_marginalPair_cg h1.1 (by simpa [signedPairGen] using hFT.2.2 H hH)
  have hSub : S ⊆ twoQubitTables := subset_twoQubitTables_of_keeps_unitaryGen hS hSF
  have hS' : ChanceTables (flipSecondY '' S) := chanceTables_flipSecondY_cg hS
  have hS'U : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps (flipSecondY '' S) (unitaryGen H) := by
    intro H hH t
    let _ : NormedAlgebra ℚ (Table (Fin 3) →L[ℝ] Table (Fin 3)) :=
      NormedAlgebra.restrictScalars ℚ ℝ _
    let u : (Table (Fin 3) →L[ℝ] Table (Fin 3))ˣ :=
      ⟨flipSecondYOp, flipSecondYOp, flipSecondYOp_mul_self_cg, flipSecondYOp_mul_self_cg⟩
    rintro _ ⟨w, hw, rfl⟩
    have hconj : flipSecondYOp * (flipSecondYOp * unitaryGen H * flipSecondYOp) * flipSecondYOp =
        unitaryGen H := by
      calc flipSecondYOp * (flipSecondYOp * unitaryGen H * flipSecondYOp) * flipSecondYOp
          = (flipSecondYOp * flipSecondYOp) * unitaryGen H * (flipSecondYOp * flipSecondYOp) := by
              simp only [mul_assoc]
        _ = unitaryGen H := by rw [flipSecondYOp_mul_self_cg, one_mul, mul_one]
    have e : t • unitaryGen H =
        u * (t • (flipSecondYOp * unitaryGen H * flipSecondYOp)) * ↑u⁻¹ := by
      conv_lhs => rw [← hconj]
      simp [u, mul_assoc]
    rw [e, exp_units_conj]
    refine ⟨exp (t • (flipSecondYOp * unitaryGen H * flipSecondYOp)) w, hST H hH t w hw, ?_⟩
    symm
    change flipSecondY (exp (t • (flipSecondYOp * unitaryGen H * flipSecondYOp))
      (flipSecondY (flipSecondY w))) = _
    have hinv : flipSecondY (flipSecondY w) = w := by
      funext p; simp only [flipSecondY]; split_ifs <;> simp
    rw [hinv]
  let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  let ψ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then c else if p = (1, 0) then -c else 0
  have hc2 : star c * c = ((1 / 2 : ℝ) : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ψ, Pi.star_apply,
      Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_self, ite_true,
      ite_false, star_neg, neg_mul, mul_neg, neg_neg, hc2]
    norm_num
  have hmem' := pureState_table_mem_of_keeps_unitaryGen hS' hS'U ψ hψ
  rcases hmem' with ⟨w, hwS, hw_eq⟩
  have hw_pt : w = matrixTable (partialTransposeRight
      (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
    have hinv : ∀ z : Table (Fin 3), flipSecondY (flipSecondY z) = z := fun z => by
      funext p; simp only [flipSecondY]; split_ifs <;> simp
    rw [matrixTable_partialTransposeRight, ← hw_eq, hinv]
  have hw2 : w ∈ twoQubitTables := hSub hwS
  rw [hw_pt, mem_twoQubitTables_iff] at hw2
  have hH_pt : (partialTransposeRight
      (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).IsHermitian := by
    have hH0 := (pureState ψ hψ).property.1.1
    ext ⟨a, b⟩ ⟨d, e⟩
    simpa [conjTranspose_apply, partialTransposeRight] using
      congrFun (congrFun hH0.eq (a, e)) (d, b)
  rw [tableMatrix_matrixTable hH_pt] at hw2
  let φ : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hnn := (posSemidef_iff_dotProduct_mulVec.1 hw2.1).2 φ
  have hval : star φ ⬝ᵥ partialTransposeRight
      (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *ᵥ φ = (-1 : ℂ) := by
    have hc2' : c * star c = ((1 / 2 : ℝ) : ℂ) := by rw [mul_comm, hc2]
    simp only [dotProduct, mulVec, partialTransposeRight, pureState, vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, φ, ψ, Pi.star_apply, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_false, and_self, ite_true, ite_false, star_zero, star_one,
      zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, star_neg, neg_mul, mul_neg, hc2']
    norm_num
  rw [hval] at hnn
  have hre := (Complex.nonneg_iff.1 hnn).1
  norm_num at hre

private noncomputable def embedPairMatrix_cg {n : ℕ} (i j : Fin n)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => if ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k then H (x i, x j) (y i, y j) else 0

private theorem liftPair_unitaryGen_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    liftPair i j (unitaryGen H) = nUnitaryGen (embedPairMatrix_cg i j H) := by
  have hbasis : ∀ β : Fin n → Option (Fin 3),
      liftPair i j (unitaryGen H) (Pi.single β (1 : ℝ)) =
        nUnitaryGen (embedPairMatrix_cg i j H) (Pi.single β (1 : ℝ)) := by
    intro β
    funext α
    have htm : nTableMatrix (Pi.single β (1 : ℝ)) =
        ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) • pauliProd β := by
      simp only [nTableMatrix]
      congr 1
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγβ; simp [hγβ]
      · intro h; exact absurd (Finset.mem_univ β) h
    have hslice : slicePair i j α (Pi.single β (1 : ℝ)) =
        if ∀ k, k ≠ i → k ≠ j → α k = β k then Pi.single (β i, β j) (1 : ℝ) else 0 := by
      funext ⟨a, b⟩
      simp only [slicePair]
      by_cases hrest : ∀ k, k ≠ i → k ≠ j → α k = β k
      · rw [ite_eq_left hrest]
        simp only [Pi.single_apply]
        have hiff : Function.update (Function.update α i a) j b = β ↔ (a, b) = (β i, β j) := by
          constructor
          · intro h
            have hi' := congrFun h i
            have hj' := congrFun h j
            simp only [Function.update_of_ne hij, Function.update_self] at hi' hj'
            exact Prod.ext hi' hj'
          · intro h
            have ha : a = β i := congrArg Prod.fst h
            have hb : b = β j := congrArg Prod.snd h
            funext k
            by_cases hkj : k = j
            · subst hkj; simp [hb]
            · by_cases hki : k = i
              · subst hki; simp [hij, ha]
              · simp [hki, hkj, hrest k hki hkj]
        by_cases hab : (a, b) = (β i, β j)
        · rw [ite_eq_left (hiff.2 hab), ite_eq_left hab]
        · rw [ite_eq_right (fun h => hab (hiff.1 h)), ite_eq_right hab]
      · rw [ite_eq_right hrest, Pi.zero_apply, Pi.single_apply, ite_eq_right]
        intro h
        apply hrest
        intro k hki hkj
        simpa [hki, hkj] using congrFun h k
    have hcomm_mat : ∀ (x z : Fin n → Fin 2),
        (embedPairMatrix_cg i j H * pauliProd β - pauliProd β * embedPairMatrix_cg i j H) x z =
          ((H * (pauli (β i) ⊗ₖ pauli (β j)) - (pauli (β i) ⊗ₖ pauli (β j)) * H)
            (x i, x j) (z i, z j)) *
          ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
      intro x z
      let f1 : Fin 2 × Fin 2 → (Fin n → Fin 2) :=
        fun p => Function.update (Function.update x i p.1) j p.2
      let f2 : Fin 2 × Fin 2 → (Fin n → Fin 2) :=
        fun p => Function.update (Function.update z i p.1) j p.2
      have hmul1 : (embedPairMatrix_cg i j H * pauliProd β) x z =
          (H * (pauli (β i) ⊗ₖ pauli (β j))) (x i, x j) (z i, z j) *
            ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
        simp only [Matrix.mul_apply, embedPairMatrix_cg, pauliProd]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image f1) (Finset.subset_univ _)]
        · rw [Finset.sum_image]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            have h1 : ∀ k, k ≠ i → k ≠ j → x k = f1 p k := fun k hki hkj => by
              simp [f1, hki, hkj]
            rw [ite_eq_left h1]
            have hf1 : (f1 p i, f1 p j) = p := by simp [f1, hij]
            rw [hf1]
            have hprod : ∏ k : Fin n, pauli (β k) (f1 p k) (z k) =
                (pauli (β i) p.1 (z i) * pauli (β j) p.2 (z j)) *
                  ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase (Finset.univ.erase i) _
                  (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
              have hi1 : f1 p i = p.1 := by simp [f1, hij]
              have hj1 : f1 p j = p.2 := by simp [f1]
              rw [hi1, hj1, ← mul_assoc]
              congr 1
              refine Finset.prod_congr rfl fun k hk => ?_
              have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
              have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
              rw [← h1 k hki hkj]
            rw [hprod, Matrix.kroneckerMap_apply]
            ring
          · intro p _ q _ hpq
            have hi' := congrFun hpq i
            have hj' := congrFun hpq j
            simp only [f1, Function.update_of_ne hij, Function.update_self] at hi' hj'
            exact Prod.ext hi' hj'
        · intro y _ hy
          by_cases hxy : ∀ k, k ≠ i → k ≠ j → x k = y k
          · exfalso; apply hy
            refine Finset.mem_image.2 ⟨(y i, y j), Finset.mem_univ _, funext fun k => ?_⟩
            by_cases hkj : k = j
            · subst hkj; simp [f1]
            · by_cases hki : k = i
              · subst hki; simp [f1, hij]
              · simp [f1, hki, hkj, hxy k hki hkj]
          · rw [ite_eq_right hxy, zero_mul]
      have hmul2 : (pauliProd β * embedPairMatrix_cg i j H) x z =
          ((pauli (β i) ⊗ₖ pauli (β j)) * H) (x i, x j) (z i, z j) *
            ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
        simp only [Matrix.mul_apply, embedPairMatrix_cg, pauliProd]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image f2) (Finset.subset_univ _)]
        · rw [Finset.sum_image]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            have h2 : ∀ k, k ≠ i → k ≠ j → f2 p k = z k := fun k hki hkj => by
              simp [f2, hki, hkj]
            rw [ite_eq_left h2]
            have hf2 : (f2 p i, f2 p j) = p := by simp [f2, hij]
            rw [hf2]
            have hprod : ∏ k : Fin n, pauli (β k) (x k) (f2 p k) =
                (pauli (β i) (x i) p.1 * pauli (β j) (x j) p.2) *
                  ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase (Finset.univ.erase i) _
                  (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
              have hi2 : f2 p i = p.1 := by simp [f2, hij]
              have hj2 : f2 p j = p.2 := by simp [f2]
              rw [hi2, hj2, ← mul_assoc]
              congr 1
              refine Finset.prod_congr rfl fun k hk => ?_
              have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
              have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
              rw [h2 k hki hkj]
            rw [hprod, Matrix.kroneckerMap_apply]
            ring
          · intro p _ q _ hpq
            have hi' := congrFun hpq i
            have hj' := congrFun hpq j
            simp only [f2, Function.update_of_ne hij, Function.update_self] at hi' hj'
            exact Prod.ext hi' hj'
        · intro y _ hy
          by_cases hyz : ∀ k, k ≠ i → k ≠ j → y k = z k
          · exfalso; apply hy
            refine Finset.mem_image.2 ⟨(y i, y j), Finset.mem_univ _, funext fun k => ?_⟩
            by_cases hkj : k = j
            · subst hkj; simp [f2]
            · by_cases hki : k = i
              · subst hki; simp [f2, hij]
              · simp [f2, hki, hkj, hyz k hki hkj]
          · rw [ite_eq_right hyz, mul_zero]
      simp only [Matrix.sub_apply, hmul1, hmul2]
      ring
    let D := H * (pauli (β i) ⊗ₖ pauli (β j)) - (pauli (β i) ⊗ₖ pauli (β j)) * H
    have htr : (pauliProd α * (embedPairMatrix_cg i j H * pauliProd β -
        pauliProd β * embedPairMatrix_cg i j H)).trace =
        ((pauli (α i) ⊗ₖ pauli (α j)) * D).trace *
          ∏ k ∈ (Finset.univ.erase i).erase j, (pauli (α k) * pauli (β k)).trace := by
      let rest := {k : Fin n // k ≠ i ∧ k ≠ j}
      let split : (Fin n → Fin 2) ≃ (Fin 2 × Fin 2) × (rest → Fin 2) :=
        { toFun := fun x => ((x i, x j), fun k => x k.val)
          invFun := fun p k => if hki : k = i then p.1.1 else if hkj : k = j then p.1.2
            else p.2 ⟨k, hki, hkj⟩
          left_inv := fun x => funext fun k => by
            dsimp only
            split_ifs with h1 h2
            · exact h1 ▸ rfl
            · exact h2 ▸ rfl
            · rfl
          right_inv := fun p => Prod.ext (Prod.ext (by simp) (by simp [Ne.symm hij]))
            (funext fun k => by simp [k.property.1, k.property.2]) }
      change ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
          pauliProd α x y * (embedPairMatrix_cg i j H * pauliProd β -
            pauliProd β * embedPairMatrix_cg i j H) y x =
        (∑ p1 : Fin 2 × Fin 2, ∑ q1 : Fin 2 × Fin 2,
          (pauli (α i) ⊗ₖ pauli (α j)) p1 q1 * D q1 p1) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (pauli (α k) * pauli (β k)).trace
      rw [← split.symm.sum_comp]
      have hinner : ∀ p : (Fin 2 × Fin 2) × (rest → Fin 2),
          ∑ y : Fin n → Fin 2, pauliProd α (split.symm p) y *
            (embedPairMatrix_cg i j H * pauliProd β - pauliProd β * embedPairMatrix_cg i j H) y
              (split.symm p) =
          ∑ q : (Fin 2 × Fin 2) × (rest → Fin 2),
            ((pauli (α i) ⊗ₖ pauli (α j)) p.1 q.1 * D q.1 p.1) *
              ∏ k : rest,
                pauli (α k.val) (p.2 k) (q.2 k) * pauli (β k.val) (q.2 k) (p.2 k) := by
        intro p
        rw [← split.symm.sum_comp]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hcomm_mat]
        have hpa : pauliProd α (split.symm p) (split.symm q) =
            (pauli (α i) ⊗ₖ pauli (α j)) p.1 q.1 *
              ∏ k : rest, pauli (α k.val) (p.2 k) (q.2 k) := by
          simp only [pauliProd, Matrix.kroneckerMap_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _
              (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          have hi1 : split.symm p i = p.1.1 := by simp [split]
          have hi2 : split.symm q i = q.1.1 := by simp [split]
          have hj1 : split.symm p j = p.1.2 := by simp [split, Ne.symm hij]
          have hj2 : split.symm q j = q.1.2 := by simp [split, Ne.symm hij]
          rw [hi1, hi2, hj1, hj2, ← mul_assoc]
          congr 1
          rw [Finset.prod_subtype ((Finset.univ.erase i).erase j) (p := fun k => k ≠ i ∧ k ≠ j)
            (fun k => by simp [Finset.mem_erase, and_comm])]
          refine Finset.prod_congr rfl fun k _ => by simp [split, k.property.1, k.property.2]
        have hpb : ∏ k ∈ (Finset.univ.erase i).erase j,
              pauli (β k) (split.symm q k) (split.symm p k) =
            ∏ k : rest, pauli (β k.val) (q.2 k) (p.2 k) := by
          rw [Finset.prod_subtype ((Finset.univ.erase i).erase j) (p := fun k => k ≠ i ∧ k ≠ j)
            (fun k => by simp [Finset.mem_erase, and_comm])]
          refine Finset.prod_congr rfl fun k _ => by simp [split, k.property.1, k.property.2]
        have hqi : split.symm q i = q.1.1 := by simp [split]
        have hqj : split.symm q j = q.1.2 := by simp [split, Ne.symm hij]
        have hpi : split.symm p i = p.1.1 := by simp [split]
        have hpj : split.symm p j = p.1.2 := by simp [split, Ne.symm hij]
        rw [hpa, hpb, hqi, hqj, hpi, hpj, Finset.prod_mul_distrib]
        dsimp only [D]
        ring
      simp_rw [hinner]
      rw [Fintype.sum_prod_type]
      have hfactor : ∀ (p1 : Fin 2 × Fin 2) (p2 : rest → Fin 2),
          (∑ q : (Fin 2 × Fin 2) × (rest → Fin 2),
            ((pauli (α i) ⊗ₖ pauli (α j)) p1 q.1 * D q.1 p1) *
              ∏ k : rest, pauli (α k.val) (p2 k) (q.2 k) * pauli (β k.val) (q.2 k) (p2 k)) =
          (∑ q1 : Fin 2 × Fin 2, (pauli (α i) ⊗ₖ pauli (α j)) p1 q1 * D q1 p1) *
            ∏ k : rest, (pauli (α k.val) * pauli (β k.val)) (p2 k) (p2 k) := by
        intro p1 p2
        rw [Fintype.sum_prod_type]
        have h1 : ∀ q1 : Fin 2 × Fin 2,
            (∑ q2 : rest → Fin 2,
              ((pauli (α i) ⊗ₖ pauli (α j)) p1 q1 * D q1 p1) *
                ∏ k : rest, pauli (α k.val) (p2 k) (q2 k) * pauli (β k.val) (q2 k) (p2 k)) =
            ((pauli (α i) ⊗ₖ pauli (α j)) p1 q1 * D q1 p1) *
              ∑ q2 : rest → Fin 2,
                ∏ k : rest, pauli (α k.val) (p2 k) (q2 k) * pauli (β k.val) (q2 k) (p2 k) :=
          fun q1 => (Finset.mul_sum _ _ _).symm
        simp_rw [h1]
        rw [← Finset.sum_mul]
        congr 1
        rw [← Fintype.prod_sum (fun (k : rest) (b : Fin 2) =>
          pauli (α k.val) (p2 k) b * pauli (β k.val) b (p2 k))]
        refine Finset.prod_congr rfl fun k _ => by simp [Matrix.mul_apply]
      have houter : ∀ p1 : Fin 2 × Fin 2,
          (∑ p2 : rest → Fin 2, ∑ q : (Fin 2 × Fin 2) × (rest → Fin 2),
            ((pauli (α i) ⊗ₖ pauli (α j)) p1 q.1 * D q.1 p1) *
              ∏ k : rest, pauli (α k.val) (p2 k) (q.2 k) * pauli (β k.val) (q.2 k) (p2 k)) =
          (∑ q1 : Fin 2 × Fin 2, (pauli (α i) ⊗ₖ pauli (α j)) p1 q1 * D q1 p1) *
            ∑ p2 : rest → Fin 2,
              ∏ k : rest, (pauli (α k.val) * pauli (β k.val)) (p2 k) (p2 k) := by
        intro p1
        simp_rw [hfactor p1]
        rw [← Finset.mul_sum]
      simp_rw [houter]
      rw [← Finset.sum_mul]
      congr 1
      rw [← Fintype.prod_sum (fun (k : rest) (a : Fin 2) =>
        (pauli (α k.val) * pauli (β k.val)) a a)]
      rw [Finset.prod_subtype ((Finset.univ.erase i).erase j) (p := fun k => k ≠ i ∧ k ≠ j)
        (fun k => by simp [Finset.mem_erase, and_comm])]
      refine Finset.prod_congr rfl fun _ _ => rfl
    change unitaryGen H (slicePair i j α (Pi.single β 1)) (α i, α j) =
      nMatrixTable (Complex.I • (embedPairMatrix_cg i j H * nTableMatrix (Pi.single β 1) -
        nTableMatrix (Pi.single β 1) * embedPairMatrix_cg i j H)) α
    rw [hslice, htm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      smul_comm Complex.I ((1 / (2 ^ n : ℝ) : ℝ) : ℂ), nMatrixTable_smul_real_cg]
    simp only [Pi.smul_apply, smul_eq_mul, nMatrixTable, Matrix.mul_smul, trace_smul, htr]
    by_cases hrest : ∀ k, k ≠ i → k ≠ j → α k = β k
    · rw [ite_eq_left hrest]
      have hcard : ((Finset.univ.erase i).erase j).card + 2 = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hn2 : 2 ≤ n := by
          have hlt := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
          rw [Fintype.card_fin] at hlt
          omega
        omega
      have hprod_tr : ∏ k ∈ (Finset.univ.erase i).erase j, (pauli (α k) * pauli (β k)).trace =
          ((2 ^ ((Finset.univ.erase i).erase j).card : ℝ) : ℂ) := by
        have hterm : ∀ k ∈ (Finset.univ.erase i).erase j,
            (pauli (α k) * pauli (β k)).trace = (2 : ℂ) := fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          rw [hrest k hki hkj, pauli_mul_tr_cg, ite_eq_left rfl]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const]
        push_cast
        rfl
      rw [hprod_tr]
      have hpow : (2 ^ n : ℝ) = 4 * (2 ^ ((Finset.univ.erase i).erase j).card : ℝ) := by
        have h1 : (2 ^ n : ℝ) = 2 ^ (((Finset.univ.erase i).erase j).card + 2) :=
          congrArg (fun m => (2 : ℝ) ^ m) hcard.symm
        rw [h1, pow_add]
        norm_num
        ring
      have htm2 : tableMatrix (Pi.single (β i, β j) (1 : ℝ)) =
          ((1 / 4 : ℝ) : ℂ) • (pauli (β i) ⊗ₖ pauli (β j)) := by
        simp only [tableMatrix]
        congr 1
        rw [Finset.sum_eq_single (β i, β j)]
        · simp
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      change matrixTable (Complex.I • (H * tableMatrix (Pi.single (β i, β j) 1) -
        tableMatrix (Pi.single (β i, β j) 1) * H)) (α i, α j) = _
      rw [htm2, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
        smul_comm Complex.I ((1 / 4 : ℝ) : ℂ)]
      simp only [matrixTable, Matrix.mul_smul, trace_smul, smul_eq_mul]
      have hre_mul : (Complex.I * (((pauli (α i) ⊗ₖ pauli (α j)) * D).trace *
          ((2 ^ ((Finset.univ.erase i).erase j).card : ℝ) : ℂ))).re =
          (Complex.I * ((pauli (α i) ⊗ₖ pauli (α j)) * D).trace).re *
            (2 ^ ((Finset.univ.erase i).erase j).card : ℝ) := by
        rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre_mul]
      have hre_lhs :
          (((1 / 4 : ℝ) : ℂ) * (Complex.I * ((pauli (α i) ⊗ₖ pauli (α j)) * D).trace)).re =
          (1 / 4 : ℝ) * (Complex.I * ((pauli (α i) ⊗ₖ pauli (α j)) * D).trace).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (((1 / 4 : ℝ) : ℂ) * (Complex.I * ((pauli (α i) ⊗ₖ pauli (α j)) * D).trace)).re = _
      rw [hre_lhs, hpow]
      have hpos : (2 ^ ((Finset.univ.erase i).erase j).card : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [ite_eq_right hrest, map_zero, Pi.zero_apply]
      have hex : ∃ k ∈ (Finset.univ.erase i).erase j, α k ≠ β k := by
        by_contra hall
        push Not at hall
        apply hrest
        intro k hki hkj
        exact hall k (Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩⟩)
      obtain ⟨k, hk, hne⟩ := hex
      have hzero : ∏ m ∈ (Finset.univ.erase i).erase j, (pauli (α m) * pauli (β m)).trace = 0 :=
        Finset.prod_eq_zero hk (by rw [pauli_mul_tr_cg, ite_eq_right hne])
      rw [hzero, mul_zero, mul_zero, Complex.zero_re, mul_zero]
  ext w α
  have hw : w = ∑ β : Fin n → Option (Fin 3), w β • Pi.single β (1 : ℝ) := by
    funext γ
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun β _ => by rw [hbasis β]

private theorem pauliProd_eq_embedPairMatrix_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (α : Fin n → Option (Fin 3)) (hrest : ∀ k : Fin n, k ≠ i → k ≠ j → α k = none) :
    pauliProd α = embedPairMatrix_cg i j (pauli (α i) ⊗ₖ pauli (α j)) := by
  ext x y
  simp only [pauliProd, embedPairMatrix_cg, Matrix.kroneckerMap_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  by_cases hxy : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
  · rw [ite_eq_left hxy]
    have h1 : ∏ k ∈ (Finset.univ.erase i).erase j, pauli (α k) (x k) (y k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        rw [hrest k hki hkj, hxy k hki hkj]
        simp [pauli]
    rw [h1, mul_one]
  · rw [ite_eq_right hxy]
    have hex : ∃ k ∈ (Finset.univ.erase i).erase j, x k ≠ y k := by
      by_contra hall
      push Not at hall
      apply hxy
      intro k hki hkj
      exact hall k (Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩⟩)
    obtain ⟨k, hk, hne⟩ := hex
    have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
    have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    have h0 : ∏ m ∈ (Finset.univ.erase i).erase j, pauli (α m) (x m) (y m) = 0 :=
      Finset.prod_eq_zero hk (by rw [hrest k hki hkj]; simp [pauli, hne])
    rw [h0, mul_zero, mul_zero]

private theorem embedPairMatrix_add_cg {n : ℕ} (i j : Fin n)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedPairMatrix_cg i j (A + B) = embedPairMatrix_cg i j A + embedPairMatrix_cg i j B := by
  ext x y
  simp only [embedPairMatrix_cg, Matrix.add_apply]
  split_ifs <;> simp

private theorem embedPairMatrix_smul_cg {n : ℕ} (i j : Fin n) (c : ℂ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedPairMatrix_cg i j (c • A) = c • embedPairMatrix_cg i j A := by
  ext x y
  simp only [embedPairMatrix_cg, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem embedPairMatrix_zero_cg {n : ℕ} (i j : Fin n) :
    embedPairMatrix_cg i j 0 = 0 := by
  ext x y
  simp [embedPairMatrix_cg]

theorem hasSignedPairGen_trans {n : ℕ} {K : Set (NTable n)} (hKcl : IsClosed K)
    {i j k : Fin n} {sij sjk : Bool}
    (hij : HasSignedPairGen K i j sij) (hjk : HasSignedPairGen K j k sjk) (hik : i ≠ k) :
    HasSignedPairGen K i k (xor sij sjk) := by
  let ε : Fin n → Bool := fun l => if l = i then sij else if l = k then sjk else false
  have hεi : ε i = sij := by simp [ε]
  have hεj : ε j = false := by simp [ε, hij.1.symm, hjk.1]
  have hεk : ε k = sjk := by simp [ε, hik.symm]
  let K' : Set (NTable n) := flipYAt ε '' K
  have hK'cl : IsClosed K' := isClosed_flipYAt_image_cg hKcl ε
  have hK'ij : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K' (liftPair i j (unitaryGen H)) := by
    intro H hH
    let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := if ε i then -Hᵀ else H
    have hH₀ : H₀.IsHermitian := by
      cases h : ε i
      · simp [H₀, h, hH]
      · simp only [H₀, h, ite_true]
        ext p q
        simpa [conjTranspose_apply, transpose_apply] using
          congrArg (fun z => -z) (congrFun (congrFun hH.eq q) p)
    have hk := keeps_flipYAt_image_cg ε (hij.2 H₀ hH₀)
    rw [flipYAt_conj_liftPair_signedPairGen_cg hij.1] at hk
    have hxor : xor (xor sij (ε i)) (ε j) = false := by rw [hεi, hεj]; cases sij <;> rfl
    have hback : (if ε i then -H₀ᵀ else H₀) = H := by cases h : ε i <;> simp [H₀, h]
    simpa [hxor, hback, signedPairGen] using hk
  have hK'jk : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K' (liftPair j k (unitaryGen H)) := by
    intro H hH
    have hk := keeps_flipYAt_image_cg ε (hjk.2 H hH)
    rw [flipYAt_conj_liftPair_signedPairGen_cg hjk.1] at hk
    have hxor : xor (xor sjk (ε j)) (ε k) = false := by rw [hεj, hεk]; cases sjk <;> rfl
    have hback : (if ε j then -Hᵀ else H) = H := by simp [hεj]
    simpa [hxor, hback, signedPairGen] using hk
  have hpauli_ij : ∀ (a b : Option (Fin 3)),
      Keeps K' (nUnitaryGen (pauliProd
        (Function.update (Function.update (fun _ => none) i a) j b))) := fun a b => by
    have heq := pauliProd_eq_embedPairMatrix_cg hij.1
      (Function.update (Function.update (fun _ => none) i a) j b)
      (fun l hli hlj => by simp [hli, hlj])
    simp only [Function.update_of_ne hij.1, Function.update_self] at heq
    rw [heq, ← liftPair_unitaryGen_cg hij.1]
    refine hK'ij (pauli a ⊗ₖ pauli b) ?_
    rw [IsHermitian, conjTranspose_kronecker, (pauli_herm_cg a).eq, (pauli_herm_cg b).eq]
  have hpauli_jk : ∀ (b c : Option (Fin 3)),
      Keeps K' (nUnitaryGen (pauliProd
        (Function.update (Function.update (fun _ => none) j b) k c))) := fun b c => by
    have heq := pauliProd_eq_embedPairMatrix_cg hjk.1
      (Function.update (Function.update (fun _ => none) j b) k c)
      (fun l hlj hlk => by simp [hlj, hlk])
    simp only [Function.update_of_ne hjk.1, Function.update_self] at heq
    rw [heq, ← liftPair_unitaryGen_cg hjk.1]
    refine hK'jk (pauli b ⊗ₖ pauli c) ?_
    rw [IsHermitian, conjTranspose_kronecker, (pauli_herm_cg b).eq, (pauli_herm_cg c).eq]
  have hpauli_ik : ∀ (a c : Option (Fin 3)),
      Keeps K' (nUnitaryGen (embedPairMatrix_cg i k (pauli a ⊗ₖ pauli c))) := by
    intro a c
    have hemb : embedPairMatrix_cg i k (pauli a ⊗ₖ pauli c) =
        pauliProd (Function.update (Function.update (fun _ => none) i a) k c) := by
      have h := pauliProd_eq_embedPairMatrix_cg hik
        (Function.update (Function.update (fun _ => none) i a) k c)
        (fun l hli hlk => by simp [hli, hlk])
      simpa [Function.update_of_ne hik, Function.update_self] using h.symm
    rw [hemb]
    rcases a with _ | a' <;> rcases c with _ | c'
    · have h1 : pauliProd (Function.update (Function.update (fun _ : Fin n =>
          (none : Option (Fin 3))) i none) k none) = 1 := by
        ext x y
        simp only [pauliProd, Matrix.one_apply]
        have hnone : ∀ l : Fin n, Function.update (Function.update (fun _ : Fin n =>
            (none : Option (Fin 3))) i none) k none l = none := fun l => by
          by_cases h1 : l = k
          · subst h1; simp
          · by_cases h2 : l = i
            · subst h2; simp [h1]
            · simp [h1]
        simp_rw [hnone]
        by_cases hxy : x = y
        · subst hxy; simp [pauli]
        · rw [ite_eq_right hxy]
          have hex : ∃ l : Fin n, x l ≠ y l := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          obtain ⟨l, hl⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [pauli, hl])
      rw [h1, nUnitaryGen_one_cg]
      exact fun t w hw => by simpa [smul_zero, exp_zero] using hw
    · have heq : Function.update (Function.update (fun _ : Fin n => (none : Option (Fin 3)))
          i none) k (some c') =
          Function.update (Function.update (fun _ : Fin n => (none : Option (Fin 3)))
            j none) k (some c') := by
        funext l
        by_cases hlk : l = k
        · subst hlk; simp
        · by_cases hli : l = i
          · subst hli; simp [hlk]
          · by_cases hlj : l = j
            · subst hlj; simp [hlk]
            · simp [hlk]
      rw [heq]
      exact hpauli_jk none (some c')
    · have heq : Function.update (Function.update (fun _ : Fin n => (none : Option (Fin 3)))
          i (some a')) k none =
          Function.update (Function.update (fun _ : Fin n => (none : Option (Fin 3)))
            i (some a')) j none := by
        funext l
        by_cases hlj : l = j
        · subst hlj; simp [hij.1.symm, hjk.1]
        · by_cases hlk : l = k
          · subst hlk; simp [hik.symm, hlj]
          · by_cases hli : l = i
            · subst hli; simp [hlk, hlj]
            · simp [hlk, hlj, hli]
      rw [heq]
      exact hpauli_ij (some a') none
    · obtain ⟨p, q, hpq⟩ := pauli_comm_cyclic_cg a'
      let α₁ : Fin n → Option (Fin 3) :=
        Function.update (Function.update (fun _ => none) i (some p)) j (some 0)
      let β₁ : Fin n → Option (Fin 3) :=
        Function.update (Function.update (fun _ => none) j (some 1)) k (some c')
      let γ : Fin n → Option (Fin 3) :=
        Function.update (Function.update (Function.update (fun _ => none) i (some p))
          j (some 2)) k (some c')
      let δ : Fin n → Option (Fin 3) :=
        Function.update (Function.update (fun _ => none) i (some q)) j (some 2)
      have hcomm1 : Complex.I • (pauliProd α₁ * pauliProd β₁ - pauliProd β₁ * pauliProd α₁) =
          (-2 : ℂ) • pauliProd γ := by
        have hxy_comm : Complex.I • (pauli (some 0) * pauli (some 1) -
            pauli (some 1) * pauli (some 0)) = (-2 : ℂ) • pauli (some 2) := by
          ext a b
          fin_cases a <;> fin_cases b <;> (apply Complex.ext <;> simp [pauli] <;> norm_num)
        ext x z
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, pauliProd_mul_cg]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hα₁j : α₁ j = some 0 := by simp [α₁]
        have hβ₁j : β₁ j = some 1 := by simp [β₁, hjk.1]
        have hr1 : ∏ l ∈ Finset.univ.erase j, (pauli (α₁ l) * pauli (β₁ l)) (x l) (z l) =
            ∏ l ∈ Finset.univ.erase j, pauli (γ l) (x l) (z l) :=
          Finset.prod_congr rfl fun l hl => by
            have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
            by_cases hli : l = i
            · subst hli; simp [α₁, β₁, γ, hij.1, hik, show pauli none = 1 from rfl]
            · by_cases hlk : l = k
              · subst hlk; simp [α₁, β₁, γ, hlj, hik.symm, show pauli none = 1 from rfl]
              · simp [α₁, β₁, γ, hli, hlj, hlk, show pauli none = 1 from rfl]
        have hr2 : ∏ l ∈ Finset.univ.erase j, (pauli (β₁ l) * pauli (α₁ l)) (x l) (z l) =
            ∏ l ∈ Finset.univ.erase j, pauli (γ l) (x l) (z l) :=
          Finset.prod_congr rfl fun l hl => by
            have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
            by_cases hli : l = i
            · subst hli; simp [α₁, β₁, γ, hij.1, hik, show pauli none = 1 from rfl]
            · by_cases hlk : l = k
              · subst hlk; simp [α₁, β₁, γ, hlj, hik.symm, show pauli none = 1 from rfl]
              · simp [α₁, β₁, γ, hli, hlj, hlk, show pauli none = 1 from rfl]
        rw [hα₁j, hβ₁j, hr1, hr2, ← sub_mul, ← mul_assoc]
        have hcj := congrFun (congrFun hxy_comm (x j)) (z j)
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hcj
        rw [hcj, pauliProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hγj : γ j = some 2 := by simp [γ, hjk.1]
        rw [hγj]
        ring
      have hKγ : Keeps K' (nUnitaryGen (pauliProd γ)) := by
        have hc := (hpauli_ij (some p) (some 0)).commutator hK'cl (hpauli_jk (some 1) (some c'))
        rw [nUnitaryGen_comm_cg (pauliProd_isHermitian_cg α₁) (pauliProd_isHermitian_cg β₁),
          hcomm1, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, nUnitaryGen_smul_real_cg] at hc
        have hres := hc.smul (-1 / 2 : ℝ)
        rwa [smul_smul, show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, one_smul] at hres
      have hcomm2 : Complex.I • (pauliProd γ * pauliProd δ - pauliProd δ * pauliProd γ) =
          (-2 : ℂ) • pauliProd (Function.update (Function.update (fun _ => none) i (some a'))
            k (some c')) := by
        have hz2 : pauli (some 2) * pauli (some 2) = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
        ext x z
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, pauliProd_mul_cg]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hγi : γ i = some p := by simp [γ, hij.1, hik]
        have hδi : δ i = some q := by simp [δ, hij.1]
        have hr1 : ∏ l ∈ Finset.univ.erase i, (pauli (γ l) * pauli (δ l)) (x l) (z l) =
            ∏ l ∈ Finset.univ.erase i, pauli (Function.update (Function.update
              (fun _ => none) i (some a')) k (some c') l) (x l) (z l) :=
          Finset.prod_congr rfl fun l hl => by
            have hli : l ≠ i := (Finset.mem_erase.1 hl).1
            by_cases hlj : l = j
            · subst hlj
              simp [γ, δ, hij.1.symm, hjk.1, hz2, show pauli none = 1 from rfl]
            · by_cases hlk : l = k
              · subst hlk
                simp [γ, δ, hlj, hik.symm, show pauli none = 1 from rfl]
              · simp [γ, δ, hli, hlj, hlk, show pauli none = 1 from rfl]
        have hr2 : ∏ l ∈ Finset.univ.erase i, (pauli (δ l) * pauli (γ l)) (x l) (z l) =
            ∏ l ∈ Finset.univ.erase i, pauli (Function.update (Function.update
              (fun _ => none) i (some a')) k (some c') l) (x l) (z l) :=
          Finset.prod_congr rfl fun l hl => by
            have hli : l ≠ i := (Finset.mem_erase.1 hl).1
            by_cases hlj : l = j
            · subst hlj
              simp [γ, δ, hij.1.symm, hjk.1, hz2, show pauli none = 1 from rfl]
            · by_cases hlk : l = k
              · subst hlk
                simp [γ, δ, hlj, hik.symm, show pauli none = 1 from rfl]
              · simp [γ, δ, hli, hlj, hlk, show pauli none = 1 from rfl]
        rw [hγi, hδi, hr1, hr2, ← sub_mul, ← mul_assoc]
        have hci := congrFun (congrFun hpq (x i)) (z i)
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hci
        rw [hci, pauliProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi_t : Function.update (Function.update (fun _ : Fin n => (none : Option (Fin 3)))
            i (some a')) k (some c') i = some a' := by simp [hik]
        rw [hi_t]
        ring
      have hc2 := hKγ.commutator hK'cl (hpauli_ij (some q) (some 2))
      rw [nUnitaryGen_comm_cg (pauliProd_isHermitian_cg γ) (pauliProd_isHermitian_cg δ),
        hcomm2, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, nUnitaryGen_smul_real_cg] at hc2
      have hres := hc2.smul (-1 / 2 : ℝ)
      rwa [smul_smul, show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, one_smul] at hres
  have hK'ik : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K' (liftPair i k (unitaryGen H)) := by
    intro H hH
    rw [liftPair_unitaryGen_cg hik]
    have hHeq : H = ∑ p : Option (Fin 3) × Option (Fin 3),
        (((1 / 4 : ℝ) * matrixTable H p : ℝ) : ℂ) • (pauli p.1 ⊗ₖ pauli p.2) := by
      conv_lhs => rw [← tableMatrix_matrixTable hH]
      simp only [tableMatrix, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    have hsum : ∀ (s : Finset (Option (Fin 3) × Option (Fin 3)))
        (c : Option (Fin 3) × Option (Fin 3) → ℝ),
        Keeps K' (nUnitaryGen (embedPairMatrix_cg i k
          (∑ p ∈ s, (c p : ℂ) • (pauli p.1 ⊗ₖ pauli p.2)))) := by
      intro s c
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, embedPairMatrix_zero_cg, nUnitaryGen_zero_cg]
        exact fun t w hw => by simpa [smul_zero, exp_zero] using hw
      | @insert p s hp ih =>
        rw [Finset.sum_insert hp, embedPairMatrix_add_cg, embedPairMatrix_smul_cg,
          nUnitaryGen_add_cg, nUnitaryGen_smul_real_cg]
        exact ((hpauli_ik p.1 p.2).smul (c p)).add hK'cl ih
    rw [hHeq]
    exact hsum Finset.univ (fun p => (1 / 4 : ℝ) * matrixTable H p)
  refine ⟨hik, fun H hH => ?_⟩
  let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := if ε i then -Hᵀ else H
  have hH₀ : H₀.IsHermitian := by
    cases h : ε i
    · simp [H₀, h, hH]
    · simp only [H₀, h, ite_true]
      ext p q
      simpa [conjTranspose_apply, transpose_apply] using
        congrArg (fun z => -z) (congrFun (congrFun hH.eq q) p)
  have hk := keeps_flipYAt_image_cg ε (hK'ik H₀ hH₀)
  rw [flipYAt_image_involutive_cg] at hk
  have hconj := flipYAt_conj_liftPair_signedPairGen_cg hik ε false H₀
  simp only [signedPairGen, Bool.false_eq_true, ↓reduceIte] at hconj
  rw [hconj] at hk
  have hxor : xor (xor false (ε i)) (ε k) = xor sij sjk := by
    rw [hεi, hεk]; cases sij <;> cases sjk <;> rfl
  have hback : (if ε i then -H₀ᵀ else H₀) = H := by cases h : ε i <;> simp [H₀, h]
  rw [hxor, hback] at hk
  exact hk

theorem hasSignedPairGen_walk {n m : ℕ} {K : Set (NTable n)} (hK : NChanceTables n K)
    (v : Fin (m + 1) → Fin n) (s : Fin m → Bool)
    (hsteps : ∀ r : Fin m, HasSignedPairGen K (v r.castSucc) (v r.succ) (s r)) :
    (v 0 = v (Fin.last m) → boolXorFin s = false) ∧
      (v 0 ≠ v (Fin.last m) → HasSignedPairGen K (v 0) (v (Fin.last m)) (boolXorFin s)) := by
  induction m with
  | zero =>
    refine ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | succ m ih =>
    have ih' := ih (fun r => v r.castSucc) (fun r => s r.castSucc) fun r => hsteps r.castSucc
    have hlast : HasSignedPairGen K (v (Fin.last m).castSucc) (v (Fin.last (m + 1)))
        (s (Fin.last m)) := by
      simpa using hsteps (Fin.last m)
    have h0 : v (Fin.castSucc (0 : Fin (m + 1))) = v 0 := rfl
    rw [h0] at ih'
    by_cases hik : v 0 = v (Fin.last m).castSucc
    · have hprev : boolXorFin (fun r : Fin m => s r.castSucc) = false := ih'.1 hik
      have hxor : boolXorFin s = s (Fin.last m) := by
        change xor (boolXorFin (fun r : Fin m => s r.castSucc)) (s (Fin.last m)) = s (Fin.last m)
        rw [hprev, Bool.false_xor]
      rw [hxor]
      have hne : v 0 ≠ v (Fin.last (m + 1)) := hik ▸ hlast.1
      exact ⟨fun h => absurd h hne, fun _ => hik ▸ hlast⟩
    · have hprev : HasSignedPairGen K (v 0) (v (Fin.last m).castSucc)
          (boolXorFin (fun r : Fin m => s r.castSucc)) := ih'.2 hik
      refine ⟨fun heq => ?_, fun hne => ?_⟩
      · have hsym : HasSignedPairGen K (v 0) (v (Fin.last m).castSucc) (s (Fin.last m)) :=
          heq ▸ hasSignedPairGen_symm hlast
        have hseq := hasSignedPairGen_unique hK hprev hsym
        change xor (boolXorFin (fun r : Fin m => s r.castSucc)) (s (Fin.last m)) = false
        rw [hseq, Bool.xor_self]
      · exact hasSignedPairGen_trans hK.closed hprev hlast hne

theorem no_odd_transposed_cycle {n m : ℕ} {K : Set (NTable n)} (hK : NChanceTables n K)
    (v : Fin (m + 1) → Fin n) (s : Fin m → Bool)
    (hclosed : v 0 = v (Fin.last m))
    (hsteps : ∀ r : Fin m, HasSignedPairGen K (v r.castSucc) (v r.succ) (s r)) :
    boolXorFin s = false :=
  (hasSignedPairGen_walk hK v s hsteps).1 hclosed

theorem exists_sign_relabel_of_connected_signed_graph {n : ℕ} {K : Set (NTable n)}
    (hK : NChanceTables n K) {E : Fin n → Fin n → Prop}
    (hConn : UndirectedConnected E)
    (hEdges : ∀ i j : Fin n, E i j → ∃ s : Bool, HasSignedPairGen K i j s) :
    ∃ ε : Fin n → Bool,
      (∀ i j : Fin n, i ≠ j →
        ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
          Keeps (flipYAt ε '' K) (liftPair i j (unitaryGen H))) ∧
      (∀ i j : Fin n, ∀ s : Bool, HasSignedPairGen K i j s → s = xor (ε i) (ε j)) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨fun _ => false, fun i j hij => absurd (Subsingleton.elim i j) hij,
        fun i j _ h => absurd (Subsingleton.elim i j) h.1⟩
    · have hn2 : 2 ≤ n := by omega
      have hAll : ∀ i j : Fin n, i ≠ j → ∃ s : Bool, HasSignedPairGen K i j s := by
        intro i j hij
        have hstep : ∀ {a b : Fin n},
            Relation.ReflTransGen (fun u v => E u v ∨ E v u) a b →
            a ≠ b → ∃ s : Bool, HasSignedPairGen K a b s := by
          intro a b hwalk
          induction hwalk with
          | refl => intro h; exact absurd rfl h
          | @tail k m _ hkm ih =>
            intro ham
            have hkm_gen : ∃ s₂ : Bool, HasSignedPairGen K k m s₂ := by
              rcases hkm with h1 | h2
              · exact hEdges k m h1
              · obtain ⟨s₂, hs₂⟩ := hEdges m k h2
                exact ⟨s₂, hasSignedPairGen_symm hs₂⟩
            obtain ⟨s₂, hs₂⟩ := hkm_gen
            by_cases hak : a = k
            · subst hak; exact ⟨s₂, hs₂⟩
            · obtain ⟨s₁, hs₁⟩ := ih hak
              exact ⟨xor s₁ s₂, hasSignedPairGen_trans hK.closed hs₁ hs₂ ham⟩
        exact hstep (hConn i j) hij
      let i₀ : Fin n := ⟨0, by omega⟩
      let ε : Fin n → Bool := fun k => if h : k = i₀ then false else (hAll i₀ k (Ne.symm h)).choose
      have hε0 : ε i₀ = false := by simp [ε]
      have hε_spec : ∀ (k : Fin n) (hk : k ≠ i₀), HasSignedPairGen K i₀ k (ε k) := by
        intro k hk
        simpa [ε, hk] using (hAll i₀ k (Ne.symm hk)).choose_spec
      have hsign : ∀ i j : Fin n, ∀ s : Bool, HasSignedPairGen K i j s → s = xor (ε i) (ε j) := by
        intro i j s hs
        by_cases hi0 : i = i₀
        · subst hi0
          have hj0 : j ≠ i₀ := hs.1.symm
          rw [hε0, Bool.false_xor]
          exact hasSignedPairGen_unique hK hs (hε_spec j hj0)
        · by_cases hj0 : j = i₀
          · subst hj0
            rw [hε0, Bool.xor_false]
            exact hasSignedPairGen_unique hK (hasSignedPairGen_symm hs) (hε_spec i hi0)
          · have htrans := hasSignedPairGen_trans hK.closed (hε_spec i hi0) hs (Ne.symm hj0)
            have heq := hasSignedPairGen_unique hK htrans (hε_spec j hj0)
            cases h1 : ε i <;> cases h2 : ε j <;> cases s <;> simp_all
      refine ⟨ε, ?_, hsign⟩
      intro i j hij H hH
      obtain ⟨s, hs⟩ := hAll i j hij
      have hs_eq : s = xor (ε i) (ε j) := hsign i j s hs
      let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := if ε i then -Hᵀ else H
      have hH₀ : H₀.IsHermitian := by
        cases h : ε i
        · simp [H₀, h, hH]
        · simp only [H₀, h, ite_true]
          ext p q
          simpa [conjTranspose_apply, transpose_apply] using
            congrArg (fun z => -z) (congrFun (congrFun hH.eq q) p)
      have hk := keeps_flipYAt_image_cg ε (hs.2 H₀ hH₀)
      rw [flipYAt_conj_liftPair_signedPairGen_cg hij] at hk
      have hxor : xor (xor s (ε i)) (ε j) = false := by
        rw [hs_eq]; cases ε i <;> cases ε j <;> rfl
      have hback : (if ε i then -H₀ᵀ else H₀) = H := by cases h : ε i <;> simp [H₀, h]
      simpa [hxor, hback, signedPairGen] using hk

end SignedPairGraphAlgebra

section ConnectedGraphClassification

private theorem choice_row_sum_cg (o o' : Option (Fin 3)) :
    ∑ b : Bool, choiceCoeff o b * rowOf (choiceQ o b) o' = if o' = o then 1 else 0 := by
  have hall : rowOf (Question.always (ball 3)) = one := rowOf_eq ReadByParts.always_row
  have hax : ∀ k : Fin 3, rowOf (axisQuestion k) = (1 / 2 : ℝ) • (one + hat (axis k)) := fun k =>
    rowOf_eq fun ω => by
      rw [← ReadByParts.facing_row (axis k) (by simp)]
      simp [axisQuestion, ReadByParts.facing, inner_axis]
  rcases o with _ | k
  · simp only [Fintype.sum_bool, choiceCoeff, choiceQ, hall]
    rcases o' with _ | m <;> simp [one]
  · simp only [Fintype.sum_bool, choiceCoeff, choiceQ, hall, hax, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    rcases o' with _ | m
    · simp [one, hat]
    · by_cases hmk : m = k
      · subst hmk; simp [one, hat, axis]
      · simp [one, hat, axis, hmk]

private theorem choice_stateRow_sum_cg (o : Option (Fin 3)) (ω : (ball 3).states) :
    ∑ b : Bool, choiceCoeff o b * (choiceQ o b).yes ω = stateRow ω o := by
  simp_rw [rowOf_spec, dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ o' : Option (Fin 3),
      ∑ b : Bool, choiceCoeff o b * (rowOf (choiceQ o b) o' * stateRow ω o') =
        (if o' = o then 1 else 0) * stateRow ω o' := fun o' => by
    simp_rw [← mul_assoc, ← Finset.sum_mul, choice_row_sum_cg]
  simp_rw [hterm]
  rw [Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'; simp [ho']
  · intro ho; exact absurd (Finset.mem_univ o) ho

private theorem table_prod_cg {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ωs : Fin n → (ball 3).states) :
    R.table (R.prod ωs) = tensN (fun i => stateRow (ωs i)) := by
  funext α
  simp only [ReadByNParts.table, R.joint_prod, tensN]
  have h1 : ∀ b : Fin n → Bool,
      (∏ i : Fin n, choiceCoeff (α i) (b i)) *
        (∏ i : Fin n, (choiceQ (α i) (b i)).yes (ωs i)) =
      ∏ i : Fin n, choiceCoeff (α i) (b i) * (choiceQ (α i) (b i)).yes (ωs i) :=
    fun b => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => choiceCoeff (α i) b * (choiceQ (α i) b).yes (ωs i))]
  exact Finset.prod_congr rfl fun i _ => choice_stateRow_sum_cg (α i) (ωs i)

private theorem table_mix_cg {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ρ₁ ρ₂ : P.states)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    R.table (P.mix ρ₁ ρ₂ a b ha hb hab) = a • R.table ρ₁ + b • R.table ρ₂ := by
  funext α
  simp only [ReadByNParts.table, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Question.yes_mix,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

private theorem joint_eq_cg {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ρ : P.states)
    (qs : Fin n → Question (ball 3)) (ξ : Fin n → Row (Fin 3))
    (hξ : ∀ i ω, (qs i).yes ω = dot (ξ i) (stateRow ω)) :
    (R.joint qs).yes ρ = evN ξ (R.table ρ) := by
  have hpref : ∀ (m : ℕ) (hm : m ≤ n),
      (R.joint qs).yes ρ =
        ∑ α : Fin m → Option (Fin 3), ∑ b : Fin m → Bool,
          (∏ i : Fin m, ξ ⟨i.val, by omega⟩ (α i) * choiceCoeff (α i) (b i)) *
          (R.joint (fun j : Fin n =>
            if hj : j.val < m then choiceQ (α ⟨j.val, hj⟩) (b ⟨j.val, hj⟩) else qs j)).yes ρ := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.sum_eq_single Fin.elim0, Finset.sum_eq_single Fin.elim0]
      · simp
      · intro b _ hb; exact absurd (Subsingleton.elim b Fin.elim0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro α _ hα; exact absurd (Subsingleton.elim α Fin.elim0) hα
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      intro hm
      rw [ih (by omega)]
      let im : Fin n := ⟨m, hm⟩
      let snocO : (Fin m → Option (Fin 3)) → Option (Fin 3) → Fin (m + 1) → Option (Fin 3) :=
        fun α o => @Fin.snoc m (fun _ => Option (Fin 3)) α o
      let snocB : (Fin m → Bool) → Bool → Fin (m + 1) → Bool :=
        fun b c => @Fin.snoc m (fun _ => Bool) b c
      have hstep : ∀ (α : Fin m → Option (Fin 3)) (b : Fin m → Bool),
          (∏ i : Fin m, ξ ⟨i.val, by omega⟩ (α i) * choiceCoeff (α i) (b i)) *
            (R.joint (fun j : Fin n =>
              if hj : j.val < m then choiceQ (α ⟨j.val, hj⟩) (b ⟨j.val, hj⟩) else qs j)).yes ρ =
          ∑ o : Option (Fin 3), ∑ c : Bool,
            (∏ i : Fin (m + 1), ξ ⟨i.val, by omega⟩ (snocO α o i) *
              choiceCoeff (snocO α o i) (snocB b c i)) *
            (R.joint (fun j : Fin n =>
              if hj : j.val < m + 1 then
                choiceQ (snocO α o ⟨j.val, hj⟩) (snocB b c ⟨j.val, hj⟩)
              else qs j)).yes ρ := by
        intro α b
        let qs' : Fin n → Question (ball 3) := fun j =>
          if hj : j.val < m then choiceQ (α ⟨j.val, hj⟩) (b ⟨j.val, hj⟩) else qs j
        obtain ⟨k, ω, hk⟩ := R.part_given ρ im qs'
        have hqs'm : Function.update qs' im (qs im) = qs' := by
          funext j
          by_cases hj : j = im
          · subst hj; simp [qs', im]
          · simp [hj]
        have hval : (R.joint qs').yes ρ =
            ∑ o : Option (Fin 3), ∑ c : Bool,
              (ξ im o * choiceCoeff o c) *
                (R.joint (Function.update qs' im (choiceQ o c))).yes ρ := by
          calc (R.joint qs').yes ρ
              = (R.joint (Function.update qs' im (qs im))).yes ρ := by rw [hqs'm]
            _ = k * (qs im).yes ω := hk (qs im)
            _ = k * ∑ o : Option (Fin 3), ξ im o * stateRow ω o := by rw [hξ im ω, dot]
            _ = ∑ o : Option (Fin 3), k * (ξ im o * stateRow ω o) := Finset.mul_sum _ _ _
            _ = ∑ o : Option (Fin 3), ∑ c : Bool,
                  (ξ im o * choiceCoeff o c) * (k * (choiceQ o c).yes ω) := by
                  refine Finset.sum_congr rfl fun o _ => ?_
                  rw [← choice_stateRow_sum_cg o ω, Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun c _ => by ring
            _ = ∑ o : Option (Fin 3), ∑ c : Bool,
                  (ξ im o * choiceCoeff o c) *
                    (R.joint (Function.update qs' im (choiceQ o c))).yes ρ := by
                  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun c _ => ?_
                  rw [hk (choiceQ o c)]
        change (∏ i : Fin m, ξ ⟨i.val, by omega⟩ (α i) * choiceCoeff (α i) (b i)) *
          (R.joint qs').yes ρ = _
        rw [hval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fin.prod_univ_castSucc]
        have hsnoc_cast : ∀ i : Fin m,
            ξ ⟨i.castSucc.val, by omega⟩ (snocO α o i.castSucc) *
              choiceCoeff (snocO α o i.castSucc) (snocB b c i.castSucc) =
            ξ ⟨i.val, by omega⟩ (α i) * choiceCoeff (α i) (b i) := fun i => by
          simp [snocO, snocB, Fin.snoc_castSucc]
        have hsnoc_last :
            ξ ⟨(Fin.last m).val, by omega⟩ (snocO α o (Fin.last m)) *
              choiceCoeff (snocO α o (Fin.last m)) (snocB b c (Fin.last m)) =
            ξ im o * choiceCoeff o c := by
          simp [snocO, snocB, Fin.snoc_last, im]
        have hq_eq : (fun j : Fin n =>
            if hj : j.val < m + 1 then
              choiceQ (snocO α o ⟨j.val, hj⟩) (snocB b c ⟨j.val, hj⟩)
            else qs j) = Function.update qs' im (choiceQ o c) := by
          funext j
          by_cases hjm : j.val < m
          · have hne : j ≠ im := fun h => by have := congrArg Fin.val h; simp [im] at this; omega
            have hlt : j.val < m + 1 := by omega
            have h1 : snocO α o ⟨j.val, hlt⟩ = α ⟨j.val, hjm⟩ := by
              rw [show (⟨j.val, hlt⟩ : Fin (m + 1)) = (⟨j.val, hjm⟩ : Fin m).castSucc from rfl]
              simp only [snocO, Fin.snoc_castSucc]
            have h2 : snocB b c ⟨j.val, hlt⟩ = b ⟨j.val, hjm⟩ := by
              rw [show (⟨j.val, hlt⟩ : Fin (m + 1)) = (⟨j.val, hjm⟩ : Fin m).castSucc from rfl]
              simp only [snocB, Fin.snoc_castSucc]
            rw [Function.update_of_ne hne]
            simp only [hlt, dite_true, qs', hjm, h1, h2]
          · by_cases hje : j.val = m
            · have heq : j = im := Fin.ext hje
              subst heq
              have hlt : im.val < m + 1 := by simp [im]
              have h1 : snocO α o ⟨im.val, hlt⟩ = o := by
                change snocO α o (Fin.last m) = o
                simp [snocO]
              have h2 : snocB b c ⟨im.val, hlt⟩ = c := by
                change snocB b c (Fin.last m) = c
                simp [snocB]
              simp only [hlt, dite_true, Function.update_self, h1, h2]
            · have hne : j ≠ im := fun h => hje (congrArg Fin.val h)
              have hgt : ¬j.val < m + 1 := by omega
              simp [hgt, hne, qs', hjm]
        simp_rw [hsnoc_cast]
        rw [hsnoc_last, hq_eq]
        ring
      simp_rw [hstep]
      let eα : (Fin m → Option (Fin 3)) × Option (Fin 3) ≃ (Fin (m + 1) → Option (Fin 3)) :=
        { toFun := fun p => snocO p.1 p.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last m))
          left_inv := fun ⟨α, o⟩ => Prod.ext (funext fun i => by simp [snocO]) (by simp [snocO])
          right_inv := fun f => funext fun i => Fin.lastCases (by simp [snocO, Fin.snoc_last])
            (fun j => by simp [snocO, Fin.snoc_castSucc]) i }
      let eb : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => snocB p.1 p.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last m))
          left_inv := fun ⟨b, c⟩ => Prod.ext (funext fun i => by simp [snocB]) (by simp [snocB])
          right_inv := fun f => funext fun i => Fin.lastCases (by simp [snocB, Fin.snoc_last])
            (fun j => by simp [snocB, Fin.snoc_castSucc]) i }
      calc ∑ α : Fin m → Option (Fin 3), ∑ b : Fin m → Bool,
            ∑ o : Option (Fin 3), ∑ c : Bool,
              (∏ i : Fin (m + 1), ξ ⟨i.val, by omega⟩ (snocO α o i) *
                choiceCoeff (snocO α o i) (snocB b c i)) *
              (R.joint (fun j : Fin n =>
                if hj : j.val < m + 1 then
                  choiceQ (snocO α o ⟨j.val, hj⟩) (snocB b c ⟨j.val, hj⟩)
                else qs j)).yes ρ
          = ∑ α : Fin m → Option (Fin 3), ∑ o : Option (Fin 3),
              ∑ b : Fin m → Bool, ∑ c : Bool,
                (∏ i : Fin (m + 1), ξ ⟨i.val, by omega⟩ (snocO α o i) *
                  choiceCoeff (snocO α o i) (snocB b c i)) *
                (R.joint (fun j : Fin n =>
                  if hj : j.val < m + 1 then
                    choiceQ (snocO α o ⟨j.val, hj⟩) (snocB b c ⟨j.val, hj⟩)
                  else qs j)).yes ρ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p : (Fin m → Option (Fin 3)) × Option (Fin 3),
              ∑ q : (Fin m → Bool) × Bool,
                (∏ i : Fin (m + 1), ξ ⟨i.val, by omega⟩ (eα p i) *
                  choiceCoeff (eα p i) (eb q i)) *
                (R.joint (fun j : Fin n =>
                  if hj : j.val < m + 1 then
                    choiceQ (eα p ⟨j.val, hj⟩) (eb q ⟨j.val, hj⟩)
                  else qs j)).yes ρ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun o _ => ?_
            rw [Fintype.sum_prod_type]
            rfl
        _ = ∑ α : Fin (m + 1) → Option (Fin 3), ∑ b : Fin (m + 1) → Bool,
              (∏ i : Fin (m + 1), ξ ⟨i.val, by omega⟩ (α i) * choiceCoeff (α i) (b i)) *
              (R.joint (fun j : Fin n =>
                if hj : j.val < m + 1 then choiceQ (α ⟨j.val, hj⟩) (b ⟨j.val, hj⟩)
                else qs j)).yes ρ := by
            refine Fintype.sum_equiv eα _ _ fun p => ?_
            exact Fintype.sum_equiv eb _ _ fun _ => rfl
  have hfull := hpref n le_rfl
  rw [hfull, evN_apply_cg]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ReadByNParts.table, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hq : (fun j : Fin n =>
      if hj : j.val < n then choiceQ (α ⟨j.val, hj⟩) (b ⟨j.val, hj⟩) else qs j) =
      fun j => choiceQ (α j) (b j) := funext fun j => by simp [j.isLt]
  rw [hq, Finset.prod_mul_distrib, mul_assoc]

private theorem table_injective_cg {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {ρ ρ' : P.states}
    (h : R.table ρ = R.table ρ') : ρ = ρ' :=
  R.parts_suffice ρ ρ' fun qs => by
    rw [joint_eq_cg R ρ qs (fun i => rowOf (qs i)) (fun i ω => rowOf_spec (qs i) ω),
      joint_eq_cg R ρ' qs (fun i => rowOf (qs i)) (fun i ω => rowOf_spec (qs i) ω), h]

private theorem nChanceTables_of_read_cg {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) :
    NChanceTables n (closure (Set.range R.table)) where
  closed := isClosed_closure
  product_mem x hx := subset_closure
    ⟨R.prod fun i => ⟨x i, mem_closedBall_zero_iff.2 (hx i)⟩, table_prod_cg R _⟩
  total w hw := by
    have hc : IsClosed {z : NTable n | evN (fun _ => one) z = 1} :=
      isClosed_eq (evN (fun _ => one)).continuous continuous_const
    refine closure_minimal (fun _ hmem => ?_) hc hw
    rcases hmem with ⟨ρ, rfl⟩
    change evN (fun _ => one) (R.table ρ) = 1
    rw [← joint_eq_cg R ρ (fun _ => Question.always (ball 3)) (fun _ => one)
      (fun _ => ReadByParts.always_row)]
    exact R.joint_always ρ
  chance w hw v hv := by
    have hc : IsClosed {z : NTable n | 0 ≤ evN (fun i => one + hat (v i)) z} :=
      isClosed_le continuous_const (evN (fun i => one + hat (v i))).continuous
    refine closure_minimal (fun _ hmem => ?_) hc hw
    rcases hmem with ⟨ρ, rfl⟩
    have hq := (R.joint (fun i => ReadByParts.facing (v i) (hv i))).nonneg ρ
    have hrow : ∀ i ω, (ReadByParts.facing (v i) (hv i)).yes ω =
        dot ((1 / 2 : ℝ) • (one + hat (v i))) (stateRow ω) :=
      fun i => ReadByParts.facing_row (v i) (hv i)
    rw [joint_eq_cg R ρ _ _ hrow] at hq
    have hscale : evN (fun i => (1 / 2 : ℝ) • (one + hat (v i))) (R.table ρ) =
        (1 / 2 : ℝ) ^ n * evN (fun i => one + hat (v i)) (R.table ρ) := by
      simp only [evN_apply_cg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hp : ∏ i : Fin n, (((1 / 2 : ℝ) • (one + hat (v i)) : Row (Fin 3)) (α i)) =
          (1 / 2 : ℝ) ^ n * ∏ i : Fin n, ((one + hat (v i) : Row (Fin 3)) (α i)) := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      rw [hp, mul_assoc]
    rw [hscale] at hq
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    change 0 ≤ evN (fun i => one + hat (v i)) (R.table ρ)
    nlinarith

private theorem nMatrixTable_tensor_bloch_cg {n : ℕ} (ν : Fin n → (ball 3).states) :
    nMatrixTable (fun x y => ∏ i : Fin n, bloch (ν i) (x i) (y i)) =
      tensN (fun i => stateRow (ν i)) := by
  funext α
  let M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun x y => ∏ i : Fin n, bloch (ν i) (x i) (y i)
  change (pauliProd α * M).trace.re = ∏ i : Fin n, stateRow (ν i) (α i)
  have htr : (pauliProd α * M).trace = ∏ i : Fin n, (pauli (α i) * bloch (ν i)).trace := by
    change ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
        (∏ i : Fin n, pauli (α i) (x i) (y i)) * (∏ i : Fin n, bloch (ν i) (y i) (x i)) =
      ∏ i : Fin n, ∑ a : Fin 2, (pauli (α i) * bloch (ν i)) a a
    have h1 : ∀ x : Fin n → Fin 2,
        (∑ y : Fin n → Fin 2, (∏ i : Fin n, pauli (α i) (x i) (y i)) *
          (∏ i : Fin n, bloch (ν i) (y i) (x i))) =
        ∏ i : Fin n, (pauli (α i) * bloch (ν i)) (x i) (x i) := fun x => by
      have hm : ∀ y : Fin n → Fin 2,
          (∏ i : Fin n, pauli (α i) (x i) (y i)) * (∏ i : Fin n, bloch (ν i) (y i) (x i)) =
          ∏ i : Fin n, pauli (α i) (x i) (y i) * bloch (ν i) (y i) (x i) :=
        fun y => (Finset.prod_mul_distrib).symm
      simp_rw [hm]
      rw [← Fintype.prod_sum (fun i a => pauli (α i) (x i) a * bloch (ν i) a (x i))]
      rfl
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun i a => (pauli (α i) * bloch (ν i)) a a)]
  have h1tr : ∀ (i : Fin n) (o : Option (Fin 3)),
      (pauli o * bloch (ν i)).trace = (stateRow (ν i) o : ℂ) := fun i o => by
    rcases o with _ | a
    · simp only [pauli, Matrix.one_mul, stateRow, one, hat, Pi.add_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Option.elim, add_zero, Complex.ofReal_one]
      exact (bloch_mem (ball_norm_le (ν i))).2
    · fin_cases a <;>
        (simp only [pauli, bloch, stateRow, one, hat, Pi.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Option.elim, zero_add, Matrix.trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two]
         apply Complex.ext <;> simp <;> ring)
  rw [htr]
  simp_rw [h1tr, ← Complex.ofReal_prod, Complex.ofReal_re]

theorem closure_ntable_eq_relabeled_nQubitTables_of_connected
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hConn : InteractionGraphConnected R) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n := by
  by_cases hn0 : n = 0
  · subst hn0
    exact closure_ntable_eq_relabeled_nQubitTables R hTurns (fun i => i.elim0)
  · by_cases hn1 : n = 1
    · subst hn1
      exact closure_ntable_eq_relabeled_nQubitTables R hTurns
        (fun i j hij => absurd (Subsingleton.elim i j) hij)
    · have hn2 : 2 ≤ n := by omega
      let K : Set (NTable n) := closure (Set.range R.table)
      have hK : NChanceTables n K := nChanceTables_of_read_cg R
      have hKconv : Convex ℝ K := by
        have hcr : Convex ℝ (Set.range R.table) := by
          rintro _ ⟨ρ₁, rfl⟩ _ ⟨ρ₂, rfl⟩ a b ha hb hab
          exact ⟨P.mix ρ₁ ρ₂ a b ha hb hab, table_mix_cg R ρ₁ ρ₂ a b ha hb hab⟩
        exact hcr.closure
      have hEdges : ∀ i j : Fin n, InteractingEdge R i j →
          ∃ s : Bool, HasSignedPairGen K i j s := by
        rintro i j ⟨hij, hint⟩
        obtain ⟨s, hs⟩ := exists_pair_signedGen_of_interacts R hij (hTurns i) (hTurns j) hint
        exact ⟨s, hij, hs⟩
      obtain ⟨ε, hPair_K', -⟩ := exists_sign_relabel_of_connected_signed_graph hK hConn hEdges
      refine ⟨ε, ?_⟩
      let K' : Set (NTable n) := flipYAt ε '' K
      have hK'_eq : closure (Set.range (relabelY ε R).table) = K' := by
        have hrange_eq : Set.range (relabelY ε R).table = flipYAt ε '' Set.range R.table := by
          ext w
          simp only [Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨ρ, rfl⟩; exact ⟨R.table ρ, ⟨ρ, rfl⟩, (relabelY_table ε R ρ).symm⟩
          · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩; exact ⟨ρ, relabelY_table ε R ρ⟩
        have hK'_cl : IsClosed K' := isClosed_flipYAt_image_cg isClosed_closure ε
        rw [hrange_eq]
        refine Set.Subset.antisymm
          (closure_minimal (Set.image_mono subset_closure) hK'_cl) ?_
        rintro _ ⟨w, hw, rfl⟩
        have hmaps : Set.MapsTo (flipYAtCLM_cg ε) (Set.range R.table)
            (flipYAt ε '' Set.range R.table) := fun z hz => ⟨z, hz, rfl⟩
        exact hmaps.closure (flipYAtCLM_cg ε).continuous hw
      rw [hK'_eq]
      have hK'_cl : IsClosed K' := hK'_eq ▸ isClosed_closure
      have hK'_nc : NChanceTables n K' := nChanceTables_flipYAt_cg hK ε
      have hK'_conv : Convex ℝ K' := hKconv.linear_image (flipYAtCLM_cg ε).toLinearMap
      have hSingle_K' : ∀ i : Fin n, ∀ a : Fin 3,
          Keeps K' (nUnitaryGen (pauliProd (Function.update (fun _ => none) i (some a)))) := by
        intro i a
        let j : Fin n := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hij : i ≠ j := by
          dsimp only [j]
          split_ifs with h
          · rw [h]; intro heq; have := congrArg Fin.val heq; simp at this
          · exact h
        have hpauli_eq : pauliProd (Function.update (fun _ => none) i (some a)) =
            embedPairMatrix_cg i j (pauli (some a) ⊗ₖ pauli none) := by
          have h := pauliProd_eq_embedPairMatrix_cg hij
            (Function.update (fun _ => none) i (some a))
            (fun k hki _ => Function.update_of_ne hki _ _)
          simpa [hij.symm] using h
        rw [hpauli_eq, ← liftPair_unitaryGen_cg hij]
        refine hPair_K' i j hij (pauli (some a) ⊗ₖ pauli none) ?_
        rw [IsHermitian, conjTranspose_kronecker, (pauli_herm_cg _).eq, (pauli_herm_cg _).eq]
      exact eq_nQubitTables_of_keeps_nUnitaryGen hK'_nc hK'_conv
        (keeps_nUnitaryGen_of_pairs hK'_cl hPair_K' hSingle_K')

theorem closure_ntable_eq_relabeled_nQubitTables_of_edge_graph
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (E : Fin n → Fin n → Prop)
    (hConn : UndirectedConnected E)
    (hEdges : ∀ i j : Fin n, E i j → i ≠ j ∧ R.PairInteracts i j) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n :=
  closure_ntable_eq_relabeled_nQubitTables_of_connected R hTurns
    (interactionGraphConnected_of_edge_graph R E hConn hEdges)

theorem closure_ntable_eq_relabeled_nQubitTables_of_path
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts (n + 1) (ball 3) P)
    (hTurns : ∀ i : Fin (n + 1), R.TurnsPart i)
    (hPath : ∀ k : Fin n, R.PairInteracts k.castSucc k.succ) :
    ∃ ε : Fin (n + 1) → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables (n + 1) :=
  closure_ntable_eq_relabeled_nQubitTables_of_connected R hTurns
    (interactionGraphConnected_of_path R hPath)

private theorem isClosed_relabeled_range_cg {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ε : Fin n → Bool)
    (hcl : IsClosed (Set.range R.table)) :
    IsClosed (Set.range (relabelY ε R).table) := by
  have heq : Set.range (relabelY ε R).table = flipYAtCLM_cg ε ⁻¹' Set.range R.table := by
    ext w
    constructor
    · rintro ⟨ρ, rfl⟩
      refine ⟨ρ, ?_⟩
      change R.table ρ = flipYAt ε ((relabelY ε R).table ρ)
      rw [relabelY_table, flipYAt_involutive_cg]
    · rintro ⟨ρ, hρ⟩
      refine ⟨ρ, ?_⟩
      rw [relabelY_table, hρ]
      exact flipYAt_involutive_cg ε w
  rw [heq]
  exact hcl.preimage (flipYAtCLM_cg ε).continuous

private noncomputable def sameStatesOfRelabeledRange_cg {n : ℕ} {U : Type*} [AddCommGroup U]
    [Module ℝ U] {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ε : Fin n → Bool)
    (hrange : Set.range (relabelY ε R).table = nQubitTables n) :
    SameStates P (quantum (Fin n → Fin 2)) :=
  let hmem : ∀ ρ : P.states, nTableMatrix ((relabelY ε R).table ρ) ∈
      (quantum (Fin n → Fin 2)).states := fun ρ => by
    have hw : (relabelY ε R).table ρ ∈ nQubitTables n := hrange ▸ ⟨ρ, rfl⟩
    rcases hw with ⟨M, hM, hMeq⟩
    rw [← hMeq, nTableMatrix_nMatrixTable hM.1.1]
    exact hM
  let hsurj : ∀ σ : (quantum (Fin n → Fin 2)).states,
      ∃ ρ : P.states, (relabelY ε R).table ρ = nMatrixTable σ.val := fun σ => by
    change nMatrixTable σ.val ∈ Set.range (relabelY ε R).table
    rw [hrange]
    exact ⟨σ.val, σ.property, rfl⟩
  { toFun := fun ρ => ⟨nTableMatrix ((relabelY ε R).table ρ), hmem ρ⟩
    invFun := fun σ => (hsurj σ).choose
    left_inv := fun ρ => table_injective_cg (relabelY ε R) (by
      have hc := (hsurj ⟨nTableMatrix ((relabelY ε R).table ρ), hmem ρ⟩).choose_spec
      simpa [nMatrixTable_nTableMatrix] using hc)
    right_inv := fun σ => Subtype.ext (by
      have hc := (hsurj σ).choose_spec
      simpa [hc] using nTableMatrix_nMatrixTable σ.property.1.1)
    map_mix := fun ρ₁ ρ₂ a b ha hb hab => Subtype.ext (by
      change nTableMatrix ((relabelY ε R).table (P.mix ρ₁ ρ₂ a b ha hb hab)) =
        a • nTableMatrix ((relabelY ε R).table ρ₁) + b • nTableMatrix ((relabelY ε R).table ρ₂)
      rw [table_mix_cg (relabelY ε R), nTableMatrix_add_cg, nTableMatrix_smul_cg,
        nTableMatrix_smul_cg]
      rfl) }

theorem range_ntable_and_sameStates_of_connected_isClosed
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hConn : InteractionGraphConnected R)
    (hcl : IsClosed (Set.range R.table)) :
    (∃ ε : Fin n → Bool, Set.range (relabelY ε R).table = nQubitTables n) ∧
      Nonempty (SameStates P (quantum (Fin n → Fin 2))) := by
  obtain ⟨ε, hcl_eq⟩ := closure_ntable_eq_relabeled_nQubitTables_of_connected R hTurns hConn
  rw [(isClosed_relabeled_range_cg R ε hcl).closure_eq] at hcl_eq
  exact ⟨⟨ε, hcl_eq⟩, ⟨sameStatesOfRelabeledRange_cg R ε hcl_eq⟩⟩

theorem many_qubits_mState_equiv_of_connected_isClosed
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hConn : InteractionGraphConnected R)
    (hcl : IsClosed (Set.range R.table)) :
    ∃ (ε : Fin n → Bool) (φ : P.states ≃ MState (Fin n → Fin 2))
      (ψ : Question P ≃ QuantumEffect (Fin n → Fin 2)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ (P.mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question P) (ρ : P.states), q.yes ρ = (φ ρ).exp_val (ψ q).val) ∧
      (∀ (ωs : Fin n → (ball 3).states) (x y : Fin n → Fin 2),
        (φ (R.prod ωs)).m x y =
          ∏ i : Fin n,
            (mStateEquivQuantumStates.symm
              (ballIsQubit.toEquiv (if ε i then reflectY.toEquiv (ωs i) else ωs i))).m
                (x i) (y i)) := by
  obtain ⟨ε, hcl_eq⟩ := closure_ntable_eq_relabeled_nQubitTables_of_connected R hTurns hConn
  rw [(isClosed_relabeled_range_cg R ε hcl).closure_eq] at hcl_eq
  let e : SameStates P (quantum (Fin n → Fin 2)) := sameStatesOfRelabeledRange_cg R ε hcl_eq
  let φ : P.states ≃ MState (Fin n → Fin 2) :=
    e.toEquiv.trans (mStateEquivQuantumStatesOf (Fin n → Fin 2)).symm
  have heff_iff : ∀ E : HermitianMat (Fin n → Fin 2) ℂ, (0 ≤ E ∧ E ≤ 1) ↔ IsEffect E.mat :=
    fun E => by
      rw [HermitianMat.zero_le_iff, HermitianMat.le_iff, HermitianMat.mat_one]
      rfl
  let ψ : Question P ≃ QuantumEffect (Fin n → Fin 2) :=
    { toFun := fun q =>
        let qQ : Question (quantum (Fin n → Fin 2)) := e.symm.pull q
        ⟨⟨qQ.effect, qQ.effect_isEffect.1.1⟩,
          (heff_iff ⟨qQ.effect, qQ.effect_isEffect.1.1⟩).2 qQ.effect_isEffect⟩
      invFun := fun E =>
        e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property))
      left_inv := fun q => by
        ext ρ
        change (effectQuestion (e.symm.pull q).effect
          (e.symm.pull q).effect_isEffect).yes (e.toEquiv ρ) = q.yes ρ
        have hspec := (question_exists_effect (e.symm.pull q)).choose_spec.choose_spec
        have h1 := congrFun (congrArg Question.yes hspec) (e.toEquiv ρ)
        exact h1.trans (congrArg q.yes (e.toEquiv.symm_apply_apply ρ))
      right_inv := fun E => by
        apply Subtype.ext
        apply HermitianMat.ext
        have hpull : e.symm.pull
            (e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property))) =
            effectQuestion E.val.mat ((heff_iff E.val).1 E.property) := by
          ext ρ
          exact congrArg (effectQuestion E.val.mat _).yes (e.toEquiv.apply_symm_apply ρ)
        change (e.symm.pull
          (e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property)))).effect = E.val.mat
        rw [hpull]
        exact effect_effectQuestion ((heff_iff E.val).1 E.property) }
  refine ⟨ε, φ, ψ, ?_, ?_, ?_⟩
  · intro ρ σ a b ha hb hab
    apply (mStateEquivQuantumStatesOf (Fin n → Fin 2)).injective
    rw [mStateEquivQuantumStatesOf_mix]
    simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact e.map_mix ρ σ a b ha hb hab
  · intro q ρ
    have h1 := (e.symm.pull q).yes_eq_trace (e.toEquiv ρ)
    have h2 : (e.symm.pull q).yes (e.toEquiv ρ) = q.yes ρ :=
      congrArg q.yes (e.toEquiv.symm_apply_apply ρ)
    rw [h2] at h1
    have hφm : (φ ρ).m = (e.toEquiv ρ).val :=
      congrArg Subtype.val
        ((mStateEquivQuantumStatesOf (Fin n → Fin 2)).apply_symm_apply (e.toEquiv ρ))
    rw [h1]
    change ((ψ q).val.mat * (e.toEquiv ρ).val).trace.re = ((φ ρ).m * (ψ q).val.mat).trace.re
    rw [hφm, Matrix.trace_mul_comm]
  · intro ωs x y
    have hφm : (φ (R.prod ωs)).m = nTableMatrix ((relabelY ε R).table (R.prod ωs)) :=
      congrArg Subtype.val
        ((mStateEquivQuantumStatesOf (Fin n → Fin 2)).apply_symm_apply (e.toEquiv (R.prod ωs)))
    rw [hφm]
    let ν : Fin n → (ball 3).states := fun i =>
      if ε i then reflectY.toEquiv (ωs i) else ωs i
    have htab_prod : (relabelY ε R).table (R.prod ωs) = tensN (fun i => stateRow (ν i)) := by
      rw [relabelY_table, table_prod_cg]
      funext α
      simp only [flipYAt, tensN]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [ν]
      cases hε : ε i
      · simp
      · simp only [↓reduceIte, true_and]
        rcases α i with _ | a
        · simp [stateRow, one, hat]
        · fin_cases a <;> simp [stateRow, one, hat, reflectY, reflectYVec]
    have hmat_herm : Matrix.IsHermitian
        (fun x y : Fin n → Fin 2 => ∏ i : Fin n, bloch (ν i) (x i) (y i)) := by
      ext a b
      change star (∏ i : Fin n, bloch (ν i) (b i) (a i)) = ∏ i : Fin n, bloch (ν i) (a i) (b i)
      rw [star_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hb := (bloch_mem (ball_norm_le (ν i))).1.1
      simpa [conjTranspose_apply] using congrFun (congrFun hb.eq (a i)) (b i)
    rw [htab_prod, ← nMatrixTable_tensor_bloch_cg ν, nTableMatrix_nMatrixTable hmat_herm]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmi : (mStateEquivQuantumStates.symm (ballIsQubit.toEquiv (ν i))).m = bloch (ν i) :=
      congrArg Subtype.val (mStateEquivQuantumStates.apply_symm_apply (ballIsQubit.toEquiv (ν i)))
    rw [hmi]

end ConnectedGraphClassification

section PermutationSymmetryComparison

theorem pairInteracts_all_of_partPermutationSymmetry_and_one
    {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {P : StateSpace U} (R : ReadByNParts n S P)
    (hSymm : PartPermutationSymmetry R)
    (hOne : ∃ i j : Fin n, i ≠ j ∧ R.PairInteracts i j) :
    ∀ a b : Fin n, a ≠ b → R.PairInteracts a b := by
  obtain ⟨i, j, hij, Φ, t, ωs, honly, hcorr⟩ := hOne
  intro a b hab
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i a
  have hσ₁i : σ₁ i = a := Equiv.swap_apply_left i a
  have hσ₁j_ne : σ₁ j ≠ a := fun h => hij (σ₁.injective (hσ₁i.trans h.symm))
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ j) b
  let σ : Equiv.Perm (Fin n) := σ₂ * σ₁
  have hσi : σ i = a := by
    change σ₂ (σ₁ i) = a
    rw [hσ₁i]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁j_ne.symm hab
  have hσj : σ j = b := by
    change σ₂ (σ₁ j) = b
    exact Equiv.swap_apply_left (σ₁ j) b
  obtain ⟨e, he⟩ := hSymm σ
  have he_prod : ∀ νs : Fin n → S.states, e.toEquiv (R.prod νs) = R.prod (νs ∘ σ.symm) := by
    intro νs
    refine R.parts_suffice _ _ fun qs => ?_
    rw [he qs (R.prod νs), R.joint_prod, R.joint_prod]
    exact Fintype.prod_equiv σ _ _ fun k => by simp
  have he_symm_prod : ∀ νs : Fin n → S.states,
      e.toEquiv.symm (R.prod νs) = R.prod (νs ∘ σ) := fun νs => by
    apply e.toEquiv.injective
    rw [Equiv.apply_symm_apply, he_prod]
    congr 1
    funext k
    simp [Function.comp_def]
  let Φ' : Motion P := e.move Φ
  have hmoves : R.MovesOnlyPair a b Φ' := by
    intro s νs qs
    change (R.joint qs).yes (e.toEquiv (Φ.flow s (e.toEquiv.symm (R.prod νs)))) = _
    rw [he_symm_prod νs, he qs, honly s (νs ∘ σ) (qs ∘ σ)]
    congr 1
    · have hmask : (fun k : Fin n => if k = i ∨ k = j then (qs ∘ σ) k else Question.always S) =
          (fun m : Fin n => if m = a ∨ m = b then qs m else Question.always S) ∘ σ := by
        funext k
        simp only [Function.comp_apply]
        have hiff : (k = i ∨ k = j) ↔ (σ k = a ∨ σ k = b) := by
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl hσi
            · exact Or.inr hσj
          · rintro (h | h)
            · exact Or.inl (σ.injective (h.trans hσi.symm))
            · exact Or.inr (σ.injective (h.trans hσj.symm))
        by_cases h1 : k = i ∨ k = j
        · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.2 h))]
      rw [hmask, ← he]
      change (R.joint _).yes (e.toEquiv (Φ.flow s (R.prod (νs ∘ σ)))) =
        (R.joint _).yes (e.toEquiv (Φ.flow s (e.toEquiv.symm (R.prod νs))))
      rw [he_symm_prod νs]
    · refine Finset.prod_bij (fun k _ => σ k)
        (fun k hk => by
          have hne := (Finset.mem_filter.1 hk).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro h; exact hne.1 (σ.injective (h.trans hσi.symm))
          · intro h; exact hne.2 (σ.injective (h.trans hσj.symm)))
        (fun _ _ _ _ h => σ.injective h)
        (fun m hm => by
          have hne := (Finset.mem_filter.1 hm).2
          refine ⟨σ.symm m, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, σ.apply_symm_apply m⟩
          · intro h; apply hne.1; rw [← hσi, ← h, σ.apply_symm_apply]
          · intro h; apply hne.2; rw [← hσj, ← h, σ.apply_symm_apply])
        (fun _ _ => rfl)
  refine ⟨Φ', t, ωs ∘ σ.symm, hmoves, fun hunc => hcorr fun q r => ?_⟩
  have hpj : ∀ q' r' : Question S,
      (R.pairJoint a b q' r').yes (Φ'.flow t (R.prod (ωs ∘ σ.symm))) =
        (R.pairJoint i j q' r').yes (Φ.flow t (R.prod ωs)) := by
    intro q' r'
    change (R.joint (fun m => if m = a then q' else if m = b then r' else Question.always S)).yes
        (e.toEquiv (Φ.flow t (e.toEquiv.symm (R.prod (ωs ∘ σ.symm))))) = _
    have hback : (ωs ∘ σ.symm) ∘ σ = ωs := funext fun k => by simp [Function.comp_def]
    rw [he_symm_prod, hback, he]
    refine congrArg (fun f => (R.joint f).yes (Φ.flow t (R.prod ωs))) (funext fun k => ?_)
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp [hσi]
    · by_cases hkj : k = j
      · subst hkj; simp [hσj, hij.symm, hab.symm]
      · have h1 : σ k ≠ a := fun h => hki (σ.injective (h.trans hσi.symm))
        have h2 : σ k ≠ b := fun h => hkj (σ.injective (h.trans hσj.symm))
        simp [hki, hkj, h1, h2]
  have hq := hunc q r
  rwa [hpj q r, hpj q (Question.always S), hpj (Question.always S) r] at hq

theorem closure_ntable_eq_relabeled_nQubitTables_of_permutation_and_one
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hSymm : PartPermutationSymmetry R)
    (hOne : ∃ i j : Fin n, i ≠ j ∧ R.PairInteracts i j) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n :=
  closure_ntable_eq_relabeled_nQubitTables R hTurns
    (pairInteracts_all_of_partPermutationSymmetry_and_one R hSymm hOne)

end PermutationSymmetryComparison

section WitnessesAndDisconnectedCounterexample

def splitMatrix {n : ℕ} (cut : Fin n → Bool)
    (M₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (M₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => M₀ (fun i => x i.val) (fun i => y i.val) *
    M₁ (fun i => x i.val) (fun i => y i.val)

private def finCutSplitEquiv {n : ℕ} (cut : Fin n → Bool) :
    (Fin n → Fin 2) ≃
      ({i : Fin n // cut i = false} → Fin 2) × ({i : Fin n // cut i = true} → Fin 2) where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun p i := if h : cut i = false then p.1 ⟨i, h⟩
    else p.2 ⟨i, by cases hc : cut i <;> simp_all⟩
  left_inv x := funext fun i => by
    dsimp only
    split_ifs <;> rfl
  right_inv p := Prod.ext
    (funext fun i => by simp [i.property])
    (funext fun i => by
      have hne : ¬cut i.val = false := by rw [i.property]; decide
      simp [hne])

private theorem splitMatrix_eq_submatrix {n : ℕ} (cut : Fin n → Bool)
    (M₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (M₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    splitMatrix cut M₀ M₁ =
      (M₀ ⊗ₖ M₁).submatrix (finCutSplitEquiv cut) (finCutSplitEquiv cut) := by
  ext x y
  rfl

private theorem splitMatrix_mem_quantum {n : ℕ} (cut : Fin n → Bool)
    {M₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ}
    {M₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ}
    (h₀ : M₀ ∈ (quantum ({i : Fin n // cut i = false} → Fin 2)).states)
    (h₁ : M₁ ∈ (quantum ({i : Fin n // cut i = true} → Fin 2)).states) :
    splitMatrix cut M₀ M₁ ∈ (quantum (Fin n → Fin 2)).states := by
  rw [splitMatrix_eq_submatrix]
  refine ⟨(h₀.1.kronecker h₁.1).submatrix (finCutSplitEquiv cut), ?_⟩
  have htr : ((M₀ ⊗ₖ M₁).submatrix (finCutSplitEquiv cut) (finCutSplitEquiv cut)).trace =
      (M₀ ⊗ₖ M₁).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (finCutSplitEquiv cut).sum_comp fun p => (M₀ ⊗ₖ M₁) p p
  rw [htr, Matrix.trace_kronecker, h₀.2, h₁.2, mul_one]

private theorem isClosed_quantum_states_n_cg (n : ℕ) :
    IsClosed (quantum (Fin n → Fin 2)).states := by
  have heq : (quantum (Fin n → Fin 2)).states =
      ({ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | ρᴴ = ρ} ∩
        ⋂ x : (Fin n → Fin 2) → ℂ, {ρ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re}) ∩
      {ρ | ρ.trace = 1} := by
    ext ρ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, quantum]
    constructor
    · rintro ⟨hpsd, htr⟩
      have hH := hpsd.1
      refine ⟨⟨hH.eq, fun x =>
        (Complex.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hpsd).2 x)).1⟩, htr⟩
    · rintro ⟨⟨hH, hpos⟩, htr⟩
      refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => ?_⟩, htr⟩
      exact Complex.nonneg_iff.2 ⟨hpos x, (IsHermitian.im_star_dotProduct_mulVec_self hH x).symm⟩
  rw [heq]
  refine ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const (Complex.continuous_re.comp ?_))).inter
    (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const)
  have h1 : Continuous fun ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ => star x ⬝ᵥ ρ *ᵥ x := by
    simp only [dotProduct, mulVec]
    refine continuous_finsetSum _ fun a _ =>
      continuous_const.mul (continuous_finsetSum _ fun b _ => ?_)
    have hab : Continuous fun ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ => ρ a b :=
      (continuous_apply b).comp (continuous_apply a)
    exact hab.mul continuous_const
  exact h1

noncomputable def cutSeparableQuantum {n : ℕ} (cut : Fin n → Bool) :
    StateSpace (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) where
  states := closure (convexHull ℝ {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
    ∃ (M₀ : (quantum ({i : Fin n // cut i = false} → Fin 2)).states)
      (M₁ : (quantum ({i : Fin n // cut i = true} → Fin 2)).states),
      splitMatrix cut M₀.val M₁.val = M})
  convex := (convex_convexHull ℝ _).closure
  nonempty := by
    obtain ⟨M₀, hM₀⟩ := (quantum ({i : Fin n // cut i = false} → Fin 2)).nonempty
    obtain ⟨M₁, hM₁⟩ := (quantum ({i : Fin n // cut i = true} → Fin 2)).nonempty
    exact ⟨splitMatrix cut M₀ M₁,
      subset_closure (subset_convexHull ℝ _ ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, rfl⟩)⟩

private theorem cutSeparableQuantum_subset_quantum {n : ℕ} (cut : Fin n → Bool) :
    (cutSeparableQuantum cut).states ⊆ (quantum (Fin n → Fin 2)).states := by
  refine closure_minimal (convexHull_min ?_ (quantum (Fin n → Fin 2)).convex)
    (isClosed_quantum_states_n_cg n)
  rintro M ⟨M₀, M₁, rfl⟩
  exact splitMatrix_mem_quantum cut M₀.property M₁.property

private def subprodMat {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun x y => ∏ i : ι, A i (x i) (y i)

private theorem posSemidef_subprod_fin {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ i : ι, (A i).PosSemidef) :
    (subprodMat A).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset ι),
      (subprodMat (fun i : {i : ι // i ∈ s} => A i.val)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : subprodMat (fun i : {i : ι // i ∈ (∅ : Finset ι)} => A i.val) = 1 := by
        ext x y
        simp [subprodMat, Matrix.one_apply, Subsingleton.elim x y]
      rw [h1]
      exact Matrix.PosSemidef.one
    | @insert a s ha ih =>
      let e : ({i : ι // i ∈ insert a s} → Fin 2) ≃ Fin 2 × ({i : ι // i ∈ s} → Fin 2) :=
        { toFun := fun x => (x ⟨a, Finset.mem_insert_self a s⟩,
            fun i => x ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
          invFun := fun p i =>
            if h : i.val = a then p.1
            else p.2 ⟨i.val, (Finset.mem_insert.1 i.property).resolve_left h⟩
          left_inv := fun x => funext fun i => by
            dsimp only
            split_ifs with h
            · have hi : i = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext h
              rw [hi]
            · rfl
          right_inv := fun p => Prod.ext (by simp) (funext fun i => by
            have hne : i.val ≠ a := fun h => ha (h ▸ i.property)
            simp [hne]) }
      have heq : subprodMat (fun i : {i : ι // i ∈ insert a s} => A i.val) =
          ((A a) ⊗ₖ subprodMat (fun i : {i : ι // i ∈ s} => A i.val)).submatrix e e := by
        ext x y
        simp only [subprodMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
          Equiv.coe_fn_mk]
        have ha_mem :
            (⟨a, Finset.mem_insert_self a s⟩ : {i : ι // i ∈ insert a s}) ∈ Finset.univ :=
          Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ ha_mem]
        congr 1
        refine (Finset.prod_bij
          (fun (i : {i : ι // i ∈ s}) _ =>
            (⟨i.val, Finset.mem_insert_of_mem i.property⟩ : {i : ι // i ∈ insert a s}))
          (fun i _ => Finset.mem_erase.2
            ⟨fun h => ha (by rw [← Subtype.mk.inj h]; exact i.property), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun j hj => by
            have hne : j.val ≠ a := fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h)
            exact ⟨⟨j.val, (Finset.mem_insert.1 j.property).resolve_left hne⟩,
              Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ => rfl)).symm
      rw [heq]
      exact ((hA a).kronecker ih).submatrix e
  let e : (ι → Fin 2) ≃ ({i : ι // i ∈ (Finset.univ : Finset ι)} → Fin 2) :=
    { toFun := fun x i => x i.val
      invFun := fun x i => x ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : subprodMat A =
      (subprodMat (fun i : {i : ι // i ∈ (Finset.univ : Finset ι)} => A i.val)).submatrix e e := by
    ext x y
    simp only [subprodMat, Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
    exact Finset.prod_subtype Finset.univ (fun _ => Iff.rfl) (fun i => A i (x i) (y i))
  rw [heq]
  exact (hgen Finset.univ).submatrix e

private theorem trace_subprod_fin {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (subprodMat A).trace = ∏ i : ι, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, subprodMat]
  exact (Fintype.prod_sum fun i (a : Fin 2) => A i a a).symm

private theorem prod_bloch_mem_cutSeparable {n : ℕ} (cut : Fin n → Bool)
    (ωs : Fin n → (ball 3).states) :
    tensorMatrix (fun i => bloch (ωs i)) ∈ (cutSeparableQuantum cut).states := by
  let M₀ := subprodMat (fun i : {i : Fin n // cut i = false} => bloch (ωs i.val))
  let M₁ := subprodMat (fun i : {i : Fin n // cut i = true} => bloch (ωs i.val))
  have hM₀ : M₀ ∈ (quantum ({i : Fin n // cut i = false} → Fin 2)).states := by
    refine ⟨posSemidef_subprod_fin _ fun i => (bloch_mem (ball_norm_le (ωs i.val))).1, ?_⟩
    rw [trace_subprod_fin]
    exact Finset.prod_eq_one fun i _ => (bloch_mem (ball_norm_le (ωs i.val))).2
  have hM₁ : M₁ ∈ (quantum ({i : Fin n // cut i = true} → Fin 2)).states := by
    refine ⟨posSemidef_subprod_fin _ fun i => (bloch_mem (ball_norm_le (ωs i.val))).1, ?_⟩
    rw [trace_subprod_fin]
    exact Finset.prod_eq_one fun i _ => (bloch_mem (ball_norm_le (ωs i.val))).2
  have hsplit : splitMatrix cut M₀ M₁ = tensorMatrix (fun i => bloch (ωs i)) := by
    ext x y
    simp only [splitMatrix, M₀, M₁, subprodMat, tensorMatrix]
    have h0 : ∏ i : {i : Fin n // cut i = false}, bloch (ωs i.val) (x i.val) (y i.val) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => cut i = false), bloch (ωs i) (x i) (y i) :=
      (Finset.prod_subtype (Finset.univ.filter fun i : Fin n => cut i = false)
        (fun i => by simp) (fun i => bloch (ωs i) (x i) (y i))).symm
    have h1 : ∏ i : {i : Fin n // cut i = true}, bloch (ωs i.val) (x i.val) (y i.val) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬cut i = false), bloch (ωs i) (x i) (y i) :=
      (Finset.prod_subtype (Finset.univ.filter fun i : Fin n => ¬cut i = false)
        (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases cut i <;> simp)
        (fun i => bloch (ωs i) (x i) (y i))).symm
    rw [h0, h1, Finset.prod_filter_mul_prod_filter_not]
  exact subset_closure (subset_convexHull ℝ _ ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, hsplit⟩)

noncomputable def cutSeparableSystem {n : ℕ} (cut : Fin n → Bool) :
    ReadByNParts n (ball 3) (cutSeparableQuantum cut) where
  joint qs :=
    { yes := fun ρ => ((nQubitSystem n).joint qs).yes
        ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩
      nonneg := fun ρ => ((nQubitSystem n).joint qs).nonneg _
      le_one := fun ρ => ((nQubitSystem n).joint qs).le_one _
      yes_mix := fun ρ σ a b ha hb hab =>
        ((nQubitSystem n).joint qs).yes_mix
          ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩
          ⟨σ.val, cutSeparableQuantum_subset_quantum cut σ.property⟩ a b ha hb hab }
  prod ωs := ⟨tensorMatrix (fun i => bloch (ωs i)), prod_bloch_mem_cutSeparable cut ωs⟩
  joint_prod qs ωs := (nQubitSystem n).joint_prod qs ωs
  joint_always ρ :=
    (nQubitSystem n).joint_always ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩
  part_given ρ i qs :=
    (nQubitSystem n).part_given ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩ i qs
  parts_suffice ρ ρ' h := by
    have heq : (⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩ :
        (quantum (Fin n → Fin 2)).states) =
        ⟨ρ'.val, cutSeparableQuantum_subset_quantum cut ρ'.property⟩ :=
      (nQubitSystem n).parts_suffice _ _ h
    exact Subtype.ext (Subtype.mk.inj heq)

theorem nQubitSystem_path_witness (n : ℕ) :
    (∀ i : Fin (n + 1), (nQubitSystem (n + 1)).TurnsPart i) ∧
      (∀ k : Fin n, (nQubitSystem (n + 1)).PairInteracts k.castSucc k.succ) ∧
      InteractionGraphConnected (nQubitSystem (n + 1)) ∧
      PartPermutationSymmetry (nQubitSystem (n + 1)) ∧
      IsClosed (Set.range (nQubitSystem (n + 1)).table) ∧
      Set.range (nQubitSystem (n + 1)).table = nQubitTables (n + 1) := by
  have hw := nQubitSystem_witness (n + 1)
  have hpath : ∀ k : Fin n, (nQubitSystem (n + 1)).PairInteracts k.castSucc k.succ := fun k =>
    hw.2.1 k.castSucc k.succ (fun h => by have := congrArg Fin.val h; simp at this)
  have hsymm : PartPermutationSymmetry (nQubitSystem (n + 1)) := by
    intro σ
    let eIdx : (Fin (n + 1) → Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
      { toFun := fun x => x ∘ σ.symm
        invFun := fun x => x ∘ σ
        left_inv := fun x => funext fun i => by simp
        right_inv := fun x => funext fun i => by simp }
    have hperm_mem : ∀ (τ : Equiv.Perm (Fin (n + 1)))
        (ρ : (quantum (Fin (n + 1) → Fin 2)).states),
        ρ.val.submatrix (· ∘ τ) (· ∘ τ) ∈ (quantum (Fin (n + 1) → Fin 2)).states := by
      intro τ ρ
      let eτ : (Fin (n + 1) → Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
        { toFun := fun x => x ∘ τ
          invFun := fun x => x ∘ τ.symm
          left_inv := fun x => funext fun i => by simp
          right_inv := fun x => funext fun i => by simp }
      refine ⟨ρ.property.1.submatrix eτ, ?_⟩
      change (ρ.val.submatrix eτ eτ).trace = 1
      have htr : (ρ.val.submatrix eτ eτ).trace = ρ.val.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact eτ.sum_comp fun x => ρ.val x x
      rw [htr]
      exact ρ.property.2
    let e : SameStates (quantum (Fin (n + 1) → Fin 2)) (quantum (Fin (n + 1) → Fin 2)) :=
      { toFun := fun ρ => ⟨ρ.val.submatrix (· ∘ σ) (· ∘ σ), hperm_mem σ ρ⟩
        invFun := fun ρ => ⟨ρ.val.submatrix (· ∘ σ.symm) (· ∘ σ.symm), hperm_mem σ.symm ρ⟩
        left_inv := fun ρ => Subtype.ext (by ext x y; simp [Function.comp_def])
        right_inv := fun ρ => Subtype.ext (by ext x y; simp [Function.comp_def])
        map_mix := fun ρ₁ ρ₂ a b ha hb hab => Subtype.ext (by ext x y; rfl) }
    refine ⟨e, fun qs ρ => ?_⟩
    simp only [nQubitSystem, effectQuestion]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorMatrix]
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmat : ((e.toEquiv ρ : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ))
        (eIdx y) (eIdx x) = ρ.val y x := by
      change ρ.val (y ∘ σ.symm ∘ σ) (x ∘ σ.symm ∘ σ) = ρ.val y x
      have hy : y ∘ σ.symm ∘ σ = y := funext fun i => by simp
      have hx : x ∘ σ.symm ∘ σ = x := funext fun i => by simp
      rw [hy, hx]
    rw [hmat]
    congr 1
    exact (Fintype.prod_equiv σ _ _ fun k => by simp [eIdx, Function.comp_def]).symm
  exact ⟨hw.1, hpath, interactionGraphConnected_of_path (nQubitSystem (n + 1)) hpath,
    hsymm, hw.2.2.1, hw.2.2.2⟩

private theorem effect_axisQuestion_cg (k : Fin 3) :
    (ballIsQubit.symm.pull (axisQuestion k)).effect = bloch (axis k) := by
  have hmem : bloch (axis k) ∈ (quantum (Fin 2)).states := bloch_mem (by simp)
  have hE : IsEffect (bloch (axis k)) := isEffect_of_state ⟨bloch (axis k), hmem⟩
  rw [← effect_effectQuestion hE]
  congr 1
  ext σ
  simp only [SameStates.pull, axisQuestion, effectQuestion, ballIsQubit, SameStates.symm]
  change (1 + (direction (σ : Matrix (Fin 2) (Fin 2) ℂ)) k) / 2 =
    (bloch (axis k) * (σ : Matrix (Fin 2) (Fin 2) ℂ)).trace.re
  conv_rhs => rw [← bloch_direction σ.property]
  fin_cases k
  · simp [bloch, trace_fin_two]; ring
  · simp [bloch, trace_fin_two]; ring
  · simp [bloch, trace_fin_two]

private theorem effect_always_ball_cg :
    (ballIsQubit.symm.pull (Question.always (ball 3))).effect = 1 := by
  have h : ballIsQubit.symm.pull (Question.always (ball 3)) =
      Question.always (quantum (Fin 2)) := Question.ext (funext fun _ => rfl)
  rw [h, effect_always]

private theorem choice_effect_sum_cg (o : Option (Fin 3)) :
    ∑ b : Bool, (choiceCoeff o b : ℂ) • (ballIsQubit.symm.pull (choiceQ o b)).effect = pauli o := by
  rcases o with _ | k
  · simp [choiceCoeff, choiceQ, effect_always_ball_cg, pauli]
  · simp only [Fintype.sum_bool, choiceCoeff, choiceQ, effect_always_ball_cg,
      effect_axisQuestion_cg]
    fin_cases k <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        (apply Complex.ext <;> simp [bloch, pauli, axis] <;> norm_num))

private theorem nQubitSystem_table_eq_cg (n : ℕ) (ρ : (quantum (Fin n → Fin 2)).states) :
    (nQubitSystem n).table ρ =
      nMatrixTable (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  funext α
  have hpauli : pauliProd α = ∑ b : Fin n → Bool,
      (∏ i : Fin n, (choiceCoeff (α i) (b i) : ℂ)) •
        tensorMatrix (fun i => (ballIsQubit.symm.pull (choiceQ (α i) (b i))).effect) := by
    ext x y
    simp only [pauliProd, Matrix.sum_apply, Matrix.smul_apply, tensorMatrix, smul_eq_mul]
    have h1 : ∀ i : Fin n, pauli (α i) (x i) (y i) =
        ∑ b : Bool, (choiceCoeff (α i) b : ℂ) *
          (ballIsQubit.symm.pull (choiceQ (α i) b)).effect (x i) (y i) := fun i => by
      have hc := congrFun (congrFun (choice_effect_sum_cg (α i)) (x i)) (y i)
      simpa [Matrix.sum_apply, Matrix.smul_apply] using hc.symm
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.prod_mul_distrib]
  simp only [ReadByNParts.table, nMatrixTable, nQubitSystem, effectQuestion]
  rw [hpauli, Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_prod, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem cutSeparableSystem_table_eq_cg {n : ℕ} (cut : Fin n → Bool)
    (ρ : (cutSeparableQuantum cut).states) :
    (cutSeparableSystem cut).table ρ = nMatrixTable ρ.val :=
  nQubitSystem_table_eq_cg n ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩

private theorem partialTransposeAt_isHermitian_cg {n : ℕ} (ε : Fin n → Bool)
    {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hM : M.IsHermitian) :
    (partialTransposeAt ε M).IsHermitian := by
  ext x y
  change star (M (fun i => if ε i then x i else y i) (fun i => if ε i then y i else x i)) =
    M (fun i => if ε i then y i else x i) (fun i => if ε i then x i else y i)
  have h := congrFun (congrFun hM.eq (fun i => if ε i then y i else x i))
    (fun i => if ε i then x i else y i)
  simpa [conjTranspose_apply] using h

private theorem dotProduct_single_add_single_cg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a b : ι) :
    star (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ)) ⬝ᵥ
      M *ᵥ (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ)) =
      M a a + M a b + M b a + M b b := by
  simp only [dotProduct, mulVec, Pi.star_apply, Pi.add_apply, Pi.single_apply,
    star_add, star_ite, star_one, star_zero, mul_add, add_mul, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

private theorem nMatrixTable_submatrix_perm_cg {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (α : Fin n → Option (Fin 3)) :
    nMatrixTable M (α ∘ σ) = nMatrixTable (M.submatrix (· ∘ σ) (· ∘ σ)) α := by
  simp only [nMatrixTable]
  refine congrArg Complex.re ?_
  let eIdx : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun x => x ∘ σ
      invFun := fun x => x ∘ σ.symm
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply, pauliProd]
  rw [← eIdx.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← eIdx.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpauli_eq : (∏ i : Fin n, pauli ((α ∘ σ) i) ((eIdx x) i) ((eIdx y) i)) =
      ∏ i : Fin n, pauli (α i) (x i) (y i) :=
    Fintype.prod_equiv σ _ _ fun i => by simp [eIdx]
  rw [hpauli_eq]
  rfl

theorem relabeledThreeQubitSystem_connected_without_partPermutationSymmetry :
    (∀ i : Fin 3, relabeledThreeQubitSystem.TurnsPart i) ∧
      (∀ k : Fin 2, relabeledThreeQubitSystem.PairInteracts k.castSucc k.succ) ∧
      InteractionGraphConnected relabeledThreeQubitSystem ∧
      IsClosed (Set.range relabeledThreeQubitSystem.table) ∧
      ¬PartPermutationSymmetry relabeledThreeQubitSystem := by
  have hw := relabeledThreeQubit_witness
  have hpath : ∀ k : Fin 2, relabeledThreeQubitSystem.PairInteracts k.castSucc k.succ := fun k =>
    hw.2.1 k.castSucc k.succ (fun h => by have := congrArg Fin.val h; simp at this)
  have hnotSymm : ¬PartPermutationSymmetry relabeledThreeQubitSystem := by
    intro hSymm
    let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) (1 : Fin 3)
    obtain ⟨e, he⟩ := hSymm σ
    have htab_e : ∀ (ρ : (quantum (Fin 3 → Fin 2)).states) (α : Fin 3 → Option (Fin 3)),
        relabeledThreeQubitSystem.table (e.toEquiv ρ) α =
          relabeledThreeQubitSystem.table ρ (α ∘ σ) := by
      intro ρ α
      simp only [ReadByNParts.table, he]
      let eb : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
        { toFun := fun b => b ∘ σ
          invFun := fun b => b ∘ σ.symm
          left_inv := fun b => funext fun i => by simp
          right_inv := fun b => funext fun i => by simp }
      refine Fintype.sum_equiv eb _ _ fun b => ?_
      have hprod : ∏ i : Fin 3, choiceCoeff (α i) (b i) =
          ∏ i : Fin 3, choiceCoeff ((α ∘ σ) i) ((eb b) i) :=
        (Fintype.prod_equiv σ _ _ fun i => by simp [eb, Function.comp_def]).symm
      rw [hprod]
      rfl
    let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    have hc2 : c * star c = ((1 / 2 : ℝ) : ℂ) := by
      simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num
    let a01 : Fin 3 → Fin 2 := ![0, 0, 1]
    let a10 : Fin 3 → Fin 2 := ![1, 0, 0]
    have ha_ne : a01 ≠ a10 := fun h => by have := congrFun h 0; simp [a01, a10] at this
    let ψ : (Fin 3 → Fin 2) → ℂ := fun x => if x = a01 then c else if x = a10 then -c else 0
    let ρMat : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := Matrix.vecMulVec ψ (star ψ)
    have hρ : ρMat ∈ (quantum (Fin 3 → Fin 2)).states := by
      refine ⟨Matrix.PosSemidef.outer_self_conj ψ, ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, ρMat, Matrix.vecMulVec_apply, Pi.star_apply]
      have hterm : ∀ x : Fin 3 → Fin 2, ψ x * star (ψ x) =
          (if x = a01 then ((1 / 2 : ℝ) : ℂ) else 0) +
            (if x = a10 then ((1 / 2 : ℝ) : ℂ) else 0) := fun x => by
        by_cases h1 : x = a01
        · subst h1; simp only [ψ, ha_ne, ite_true, ite_false, add_zero]; exact hc2
        · by_cases h2 : x = a10
          · subst h2
            simp only [ψ, h1, ite_true, ite_false, zero_add, star_neg, mul_neg, neg_mul, neg_neg]
            exact hc2
          · simp [ψ, h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      push_cast
      norm_num
    let ε : Fin 3 → Bool := ![false, true, false]
    have hρ_fix : flipYAt ε (nMatrixTable ρMat) = nMatrixTable ρMat := by
      funext α
      simp only [flipYAt]
      by_cases h1 : α 1 = some (1 : Fin 3)
      · have hzero : nMatrixTable ρMat α = 0 := by
          simp only [nMatrixTable, ρMat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Matrix.vecMulVec_apply, Pi.star_apply]
          have hsum0 : (∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
              pauliProd α x y * (ψ y * star (ψ x))) = 0 := by
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
            by_cases hx : x 1 = 0 ∧ y 1 = 0
            · have hp : pauliProd α x y = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3))
                  (by rw [h1, hx.1, hx.2]; simp [pauli])
              rw [hp, zero_mul]
            · have hxy0 : ψ y * star (ψ x) = 0 := by
                by_cases hy0 : y = a01 ∨ y = a10
                · have hy1 : y 1 = 0 := by rcases hy0 with rfl | rfl <;> rfl
                  have hx1 : x 1 ≠ 0 := fun h => hx ⟨h, hy1⟩
                  have hxa : x ≠ a01 := fun h => hx1 (by rw [h]; rfl)
                  have hxb : x ≠ a10 := fun h => hx1 (by rw [h]; rfl)
                  simp [ψ, hxa, hxb]
                · push Not at hy0
                  simp [ψ, hy0.1, hy0.2]
              rw [hxy0, mul_zero]
          rw [hsum0, Complex.zero_re]
        rw [hzero, mul_zero]
      · have hprod1 : (∏ i : Fin 3,
            if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 := by
          rw [Fin.prod_univ_three]
          simp [ε, h1]
        rw [hprod1, one_mul]
    let ρSw : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := ρMat.submatrix (· ∘ σ) (· ∘ σ)
    have hρSw_herm : ρSw.IsHermitian := by
      ext x y
      change star (ρMat (y ∘ σ) (x ∘ σ)) = ρMat (x ∘ σ) (y ∘ σ)
      simpa [conjTranspose_apply] using congrFun (congrFun hρ.1.1.eq (x ∘ σ)) (y ∘ σ)
    have htab_sw : (fun α => nMatrixTable ρMat (α ∘ σ)) = nMatrixTable ρSw :=
      funext fun α => nMatrixTable_submatrix_perm_cg σ ρMat α
    let σState : (quantum (Fin 3 → Fin 2)).states := e.toEquiv ⟨ρMat, hρ⟩
    have hσ_eq : nMatrixTable σState.val = nMatrixTable (partialTransposeAt ε ρSw) := by
      have h1 : relabeledThreeQubitSystem.table σState =
          fun α => relabeledThreeQubitSystem.table ⟨ρMat, hρ⟩ (α ∘ σ) :=
        funext fun α => htab_e ⟨ρMat, hρ⟩ α
      have h2 : relabeledThreeQubitSystem.table ⟨ρMat, hρ⟩ = nMatrixTable ρMat := by
        rw [relabeledThreeQubitSystem, relabelY_table, nQubitSystem_table_eq_cg, hρ_fix]
      have h3 : relabeledThreeQubitSystem.table σState = flipYAt ε (nMatrixTable σState.val) := by
        rw [relabeledThreeQubitSystem, relabelY_table, nQubitSystem_table_eq_cg]
      rw [h3, h2, htab_sw] at h1
      have h4 := congrArg (flipYAt ε) h1
      rw [flipYAt_involutive_cg, ← nMatrixTable_partialTransposeAt] at h4
      exact h4
    have hmat_eq : partialTransposeAt ε ρSw = σState.val := by
      have h := congrArg nTableMatrix hσ_eq
      rw [nTableMatrix_nMatrixTable σState.property.1.1,
        nTableMatrix_nMatrixTable (partialTransposeAt_isHermitian_cg ε hρSw_herm)] at h
      exact h.symm
    have hpsd : (partialTransposeAt ε ρSw).PosSemidef := hmat_eq ▸ σState.property.1
    let e00 : Fin 3 → Fin 2 := ![0, 0, 0]
    let e11 : Fin 3 → Fin 2 := ![0, 1, 1]
    let φ : (Fin 3 → Fin 2) → ℂ := Pi.single e00 1 + Pi.single e11 1
    have hnn := (posSemidef_iff_dotProduct_mulVec.1 hpsd).2 φ
    have hval : star φ ⬝ᵥ partialTransposeAt ε ρSw *ᵥ φ = -1 := by
      rw [dotProduct_single_add_single_cg]
      have h1 : (fun i : Fin 3 => if ε i then e00 i else e00 i) ∘ σ = e00 := by
        funext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 3 => if ε i then e11 i else e00 i) ∘ σ = a10 := by
        funext i; fin_cases i <;> rfl
      have h3 : (fun i : Fin 3 => if ε i then e00 i else e11 i) ∘ σ = a01 := by
        funext i; fin_cases i <;> rfl
      have h4 : (fun i : Fin 3 => if ε i then e11 i else e11 i) ∘ σ = ![1, 0, 1] := by
        funext i; fin_cases i <;> rfl
      have he00_1 : e00 ≠ a01 := fun h => by have := congrFun h 2; simp [e00, a01] at this
      have he00_2 : e00 ≠ a10 := fun h => by have := congrFun h 0; simp [e00, a10] at this
      have h101_1 : (![1, 0, 1] : Fin 3 → Fin 2) ≠ a01 := fun h => by
        have := congrFun h 0; simp [a01] at this
      have h101_2 : (![1, 0, 1] : Fin 3 → Fin 2) ≠ a10 := fun h => by
        have := congrFun h 2; simp [a10] at this
      simp only [partialTransposeAt, ρSw, Matrix.submatrix_apply, h1, h2, h3, h4, ρMat,
        Matrix.vecMulVec_apply, Pi.star_apply, ψ, he00_1, he00_2, h101_1, h101_2, ha_ne,
        ha_ne.symm, ite_true, ite_false, star_neg, mul_neg, neg_mul, hc2]
      push_cast
      norm_num
    rw [hval] at hnn
    have hre := (Complex.nonneg_iff.1 hnn).1
    norm_num at hre
  exact ⟨hw.1, hpath, interactionGraphConnected_of_path relabeledThreeQubitSystem hpath,
    hw.2.2.1, hnotSymm⟩

private theorem splitMatrix_mul_cg {n : ℕ} (cut : Fin n → Bool)
    (A₀ B₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (A₁ B₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    splitMatrix cut A₀ A₁ * splitMatrix cut B₀ B₁ = splitMatrix cut (A₀ * B₀) (A₁ * B₁) := by
  rw [splitMatrix_eq_submatrix, splitMatrix_eq_submatrix, splitMatrix_eq_submatrix]
  have hsub : (A₀ ⊗ₖ A₁).submatrix (finCutSplitEquiv cut) (finCutSplitEquiv cut) *
      (B₀ ⊗ₖ B₁).submatrix (finCutSplitEquiv cut) (finCutSplitEquiv cut) =
      ((A₀ ⊗ₖ A₁) * (B₀ ⊗ₖ B₁)).submatrix (finCutSplitEquiv cut) (finCutSplitEquiv cut) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact (finCutSplitEquiv cut).sum_comp fun p =>
      (A₀ ⊗ₖ A₁) (finCutSplitEquiv cut x) p * (B₀ ⊗ₖ B₁) p (finCutSplitEquiv cut y)
  rw [hsub, ← mul_kronecker_mul]

private theorem splitMatrix_conjTranspose_cg {n : ℕ} (cut : Fin n → Bool)
    (A₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (A₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    (splitMatrix cut A₀ A₁)ᴴ = splitMatrix cut A₀ᴴ A₁ᴴ := by
  ext x y
  simp only [conjTranspose_apply, splitMatrix, star_mul']

private theorem splitMatrix_trace_cg {n : ℕ} (cut : Fin n → Bool)
    (A₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (A₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    (splitMatrix cut A₀ A₁).trace = A₀.trace * A₁.trace := by
  rw [splitMatrix_eq_submatrix, ← Matrix.trace_kronecker]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (finCutSplitEquiv cut).sum_comp fun p => (A₀ ⊗ₖ A₁) p p

private theorem splitMatrix_one_cg {n : ℕ} (cut : Fin n → Bool) :
    splitMatrix cut 1 1 = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  rw [splitMatrix_eq_submatrix, one_kronecker_one]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.one_apply, (finCutSplitEquiv cut).injective.eq_iff]

private theorem splitMatrix_add_left_cg {n : ℕ} (cut : Fin n → Bool)
    (A₀ B₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (A₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    splitMatrix cut (A₀ + B₀) A₁ = splitMatrix cut A₀ A₁ + splitMatrix cut B₀ A₁ := by
  ext x y; simp [splitMatrix, add_mul]

private theorem splitMatrix_add_right_cg {n : ℕ} (cut : Fin n → Bool)
    (A₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (A₁ B₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    splitMatrix cut A₀ (A₁ + B₁) = splitMatrix cut A₀ A₁ + splitMatrix cut A₀ B₁ := by
  ext x y; simp [splitMatrix, mul_add]

private theorem splitMatrix_smul_left_cg {n : ℕ} (cut : Fin n → Bool) (c : ℂ)
    (A₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (A₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    splitMatrix cut (c • A₀) A₁ = c • splitMatrix cut A₀ A₁ := by
  ext x y; simp [splitMatrix, mul_assoc]

private theorem splitMatrix_smul_right_cg {n : ℕ} (cut : Fin n → Bool) (c : ℂ)
    (A₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (A₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    splitMatrix cut A₀ (c • A₁) = c • splitMatrix cut A₀ A₁ := by
  ext x y; simp [splitMatrix]; ring

private theorem splitMatrix_involution_left_cg {n : ℕ} (cut : Fin n → Bool)
    {H₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ}
    (hH₀ : IsInvolution H₀) : IsInvolution (splitMatrix cut H₀ 1) where
  hermitian := by rw [splitMatrix_conjTranspose_cg, hH₀.hermitian, conjTranspose_one]
  square := by rw [splitMatrix_mul_cg, hH₀.square, Matrix.mul_one, splitMatrix_one_cg]

private theorem splitMatrix_involution_right_cg {n : ℕ} (cut : Fin n → Bool)
    {H₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ}
    (hH₁ : IsInvolution H₁) : IsInvolution (splitMatrix cut 1 H₁) where
  hermitian := by rw [splitMatrix_conjTranspose_cg, hH₁.hermitian, conjTranspose_one]
  square := by rw [splitMatrix_mul_cg, hH₁.square, Matrix.mul_one, splitMatrix_one_cg]

private theorem phase_splitMatrix_left_cg {n : ℕ} (cut : Fin n → Bool)
    (H₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ) (t : ℝ) :
    phase (splitMatrix cut H₀ 1) t = splitMatrix cut (phase H₀ t) 1 := by
  simp only [phase, splitMatrix_add_left_cg, splitMatrix_smul_left_cg, splitMatrix_one_cg]

private theorem phase_splitMatrix_right_cg {n : ℕ} (cut : Fin n → Bool)
    (H₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) (t : ℝ) :
    phase (splitMatrix cut 1 H₁) t = splitMatrix cut 1 (phase H₁ t) := by
  simp only [phase, splitMatrix_add_right_cg, splitMatrix_smul_right_cg, splitMatrix_one_cg]

private theorem mapsTo_cutSeparable_conj_cg {n : ℕ} (cut : Fin n → Bool)
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hExt : ∀ (M₀ : (quantum ({i : Fin n // cut i = false} → Fin 2)).states)
      (M₁ : (quantum ({i : Fin n // cut i = true} → Fin 2)).states),
      U * splitMatrix cut M₀.val M₁.val * Uᴴ ∈ (cutSeparableQuantum cut).states) :
    Set.MapsTo (fun M => U * M * Uᴴ) (cutSeparableQuantum cut).states
      (cutSeparableQuantum cut).states := by
  let L : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℝ]
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    { toFun := fun M => U * M * Uᴴ
      map_add' := fun M₁ M₂ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by
        change U * ((c : ℂ) • M) * Uᴴ = (c : ℂ) • (U * M * Uᴴ)
        simp }
  have hcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hconv : Set.MapsTo L (convexHull ℝ {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
      ∃ (M₀ : (quantum ({i : Fin n // cut i = false} → Fin 2)).states)
        (M₁ : (quantum ({i : Fin n // cut i = true} → Fin 2)).states),
        splitMatrix cut M₀.val M₁.val = M}) (cutSeparableQuantum cut).states := by
    intro M hM
    exact convexHull_min
      (by rintro _ ⟨M₀, M₁, rfl⟩; exact hExt M₀ M₁)
      ((cutSeparableQuantum cut).convex.linear_preimage L) hM
  intro M hM
  have hcl := hconv.closure hcont hM
  have hcl_set : IsClosed (cutSeparableQuantum cut).states := isClosed_closure
  rwa [hcl_set.closure_eq] at hcl

private noncomputable def restrictPhaseMotion_cg {n : ℕ} (cut : Fin n → Bool)
    {H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hH : IsInvolution H)
    (hmaps : ∀ t : ℝ, Set.MapsTo (fun M => phase H t * M * (phase H t)ᴴ)
      (cutSeparableQuantum cut).states (cutSeparableQuantum cut).states) :
    Motion (cutSeparableQuantum cut) where
  flow t ρ := ⟨phase H t * ρ.val * (phase H t)ᴴ, hmaps t ρ.property⟩
  flow_zero ρ := Subtype.ext (by
    have h := congrArg (fun s : (quantum (Fin n → Fin 2)).states => s.val)
      ((phaseMotion hH).flow_zero ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩)
    exact h)
  flow_add s t ρ := Subtype.ext (by
    have h := congrArg (fun s : (quantum (Fin n → Fin 2)).states => s.val)
      ((phaseMotion hH).flow_add s t ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩)
    exact h)
  flow_mix t ρ σ a b ha hb hab := Subtype.ext (by
    have h := congrArg (fun s : (quantum (Fin n → Fin 2)).states => s.val)
      ((phaseMotion hH).flow_mix t
        ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩
        ⟨σ.val, cutSeparableQuantum_subset_quantum cut σ.property⟩ a b ha hb hab)
    exact h)
  continuous_yes q ρ := by
    obtain ⟨A, hA⟩ := q.exists_affineMap
    have hfun : (fun t : ℝ => q.yes ⟨phase H t * ρ.val * (phase H t)ᴴ, hmaps t ρ.property⟩) =
        fun t : ℝ => A (phase H t * ρ.val * (phase H t)ᴴ) :=
      funext fun t => hA ⟨phase H t * ρ.val * (phase H t)ᴴ, hmaps t ρ.property⟩
    rw [hfun]
    have hAcont : Continuous A := by
      have hlin : Continuous (fun M => A.linear M + A 0) :=
        (LinearMap.continuous_of_finiteDimensional A.linear).add continuous_const
      refine hlin.congr fun M => ?_
      have h := A.map_vadd (0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) M
      simpa using h.symm
    have hph : Continuous fun t : ℝ => phase H t :=
      ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const).add
        (((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const).smul
          continuous_const)
    have hmul : Continuous fun t : ℝ => phase H t * ρ.val * (phase H t)ᴴ :=
      (hph.mul continuous_const).mul hph.matrix_conjTranspose
    exact hAcont.comp hmul

private def singleSubMat_cg {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  subprodMat (Function.update (fun _ : ι => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A)

private theorem subprodMat_mul_cg {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    subprodMat A * subprodMat B = subprodMat (fun k => A k * B k) := by
  ext x z
  simp only [Matrix.mul_apply, subprodMat]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

private theorem subprodMat_conjTranspose_cg {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (subprodMat A)ᴴ = subprodMat (fun k => (A k)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply, subprodMat, star_prod]

private theorem subprodMat_one_cg {ι : Type} [Fintype ι] :
    subprodMat (fun _ : ι => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [subprodMat, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ i : ι, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem singleSubMat_involution_cg {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : IsInvolution H) :
    IsInvolution (singleSubMat_cg i H) where
  hermitian := by
    rw [singleSubMat_cg, subprodMat_conjTranspose_cg]
    refine congrArg subprodMat (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk; simp [hH.hermitian]
    · simp [hk]
  square := by
    rw [singleSubMat_cg, subprodMat_mul_cg, ← subprodMat_one_cg]
    refine congrArg subprodMat (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk; simp [hH.square]
    · simp [hk]

private theorem tensorMatrix_eq_split_single_cg {n : ℕ} (cut : Fin n → Bool) (i : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A) =
      if h : cut i = false then splitMatrix cut (singleSubMat_cg ⟨i, h⟩ A) 1
      else splitMatrix cut 1 (singleSubMat_cg ⟨i, by cases hc : cut i <;> simp_all⟩ A) := by
  split_ifs with h
  · ext x y
    simp only [tensorMatrix, splitMatrix, singleSubMat_cg, subprodMat, Matrix.one_apply]
    have h0 : ∏ k : {k : Fin n // cut k = false},
        Function.update (fun _ : {k : Fin n // cut k = false} => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ⟨i, h⟩ A k (x k.val) (y k.val) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => cut k = false),
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A k (x k) (y k) := by
      rw [Finset.prod_subtype (Finset.univ.filter fun k : Fin n => cut k = false)
        (p := fun k : Fin n => cut k = false) (fun k => by simp)]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hki : k.val = i
      · have hk' : k = ⟨i, h⟩ := Subtype.ext hki
        subst hk'; simp
      · have hk' : k ≠ ⟨i, h⟩ := fun heq => hki (congrArg Subtype.val heq)
        simp [hki, hk']
    have h1 : (if (fun k : {k : Fin n // cut k = true} => x k.val) =
          fun k : {k : Fin n // cut k = true} => y k.val then (1 : ℂ) else 0) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬cut k = false),
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A k (x k) (y k) := by
      by_cases hxy : (fun k : {k : Fin n // cut k = true} => x k.val) =
          fun k : {k : Fin n // cut k = true} => y k.val
      · rw [ite_eq_left hxy]
        symm
        refine Finset.prod_eq_one fun k hk => ?_
        have hkt : cut k = true := by
          have := (Finset.mem_filter.1 hk).2; cases hc : cut k <;> simp_all
        have hki : k ≠ i := fun heq => by rw [heq, h] at hkt; cases hkt
        have hxk : x k = y k := congrFun hxy ⟨k, hkt⟩
        simp [hki, hxk]
      · rw [ite_eq_right hxy]
        have hex : ∃ k : {k : Fin n // cut k = true}, x k.val ≠ y k.val := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨k, hxk⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_filter.2
          ⟨Finset.mem_univ k.val, by rw [k.property]; decide⟩) ?_
        have hki : k.val ≠ i := fun heq => by have := k.property; rw [heq, h] at this; cases this
        simp [hki, hxk]
    rw [h0, h1, Finset.prod_filter_mul_prod_filter_not]
  · have ht : cut i = true := by cases hc : cut i <;> simp_all
    ext x y
    simp only [tensorMatrix, splitMatrix, singleSubMat_cg, subprodMat, Matrix.one_apply]
    have h0 : (if (fun k : {k : Fin n // cut k = false} => x k.val) =
          fun k : {k : Fin n // cut k = false} => y k.val then (1 : ℂ) else 0) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => cut k = false),
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A k (x k) (y k) := by
      by_cases hxy : (fun k : {k : Fin n // cut k = false} => x k.val) =
          fun k : {k : Fin n // cut k = false} => y k.val
      · rw [ite_eq_left hxy]
        symm
        refine Finset.prod_eq_one fun k hk => ?_
        have hkf : cut k = false := (Finset.mem_filter.1 hk).2
        have hki : k ≠ i := fun heq => by rw [heq, ht] at hkf; cases hkf
        have hxk : x k = y k := congrFun hxy ⟨k, hkf⟩
        simp [hki, hxk]
      · rw [ite_eq_right hxy]
        have hex : ∃ k : {k : Fin n // cut k = false}, x k.val ≠ y k.val := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨k, hxk⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ k.val, k.property⟩) ?_
        have hki : k.val ≠ i := fun heq => by have := k.property; rw [heq, ht] at this; cases this
        simp [hki, hxk]
    have h1 : ∏ k : {k : Fin n // cut k = true},
        Function.update (fun _ : {k : Fin n // cut k = true} => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ⟨i, ht⟩ A k (x k.val) (y k.val) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬cut k = false),
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A k (x k) (y k) := by
      rw [Finset.prod_subtype (Finset.univ.filter fun k : Fin n => ¬cut k = false)
        (p := fun k : Fin n => cut k = true)
        (fun k => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases cut k <;> simp)]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hki : k.val = i
      · have hk' : k = ⟨i, ht⟩ := Subtype.ext hki
        subst hk'; simp
      · have hk' : k ≠ ⟨i, ht⟩ := fun heq => hki (congrArg Subtype.val heq)
        simp [hki, hk']
    rw [h0, h1, Finset.prod_filter_mul_prod_filter_not]

private def embedPairSub_cg {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun x y => if ∀ k : ι, k ≠ i → k ≠ j → x k = y k then H (x i, x j) (y i, y j) else 0

private theorem embedPairSub_involution_cg {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hH : IsInvolution H) : IsInvolution (embedPairSub_cg i j H) := by
  let rest := {k : ι // k ≠ i ∧ k ≠ j}
  let e : (ι → Fin 2) ≃ (Fin 2 × Fin 2) × (rest → Fin 2) :=
    { toFun := fun x => ((x i, x j), fun k => x k.val)
      invFun := fun p k => if h1 : k = i then p.1.1 else if h2 : k = j then p.1.2
        else p.2 ⟨k, h1, h2⟩
      left_inv := fun x => funext fun k => by
        dsimp only; split_ifs with h1 h2
        · exact h1 ▸ rfl
        · exact h2 ▸ rfl
        · rfl
      right_inv := fun p => Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
        (funext fun k => by simp [k.property.1, k.property.2]) }
  have hsub : embedPairSub_cg i j H =
      (H ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ)).submatrix e e := by
    ext x y
    simp only [embedPairSub_cg, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
      Equiv.coe_fn_mk, Matrix.one_apply]
    have hiff : (∀ k : ι, k ≠ i → k ≠ j → x k = y k) ↔
        ((fun k : rest => x k.val) = fun k : rest => y k.val) :=
      ⟨fun h => funext fun k => h k.val k.property.1 k.property.2,
       fun h k h1 h2 => congrFun h ⟨k, h1, h2⟩⟩
    by_cases h : ∀ k : ι, k ≠ i → k ≠ j → x k = y k
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h')), mul_zero]
  rw [hsub]
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, conjTranspose_kronecker, hH.hermitian, conjTranspose_one]
  · have hmul : (H ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ)).submatrix e e *
        (H ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ)).submatrix e e =
        ((H ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ)) *
          (H ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ))).submatrix e e := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact e.sum_comp fun z =>
        (H ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ)) (e x) z *
        (H ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ)) z (e y)
    rw [hmul, ← mul_kronecker_mul, hH.square, Matrix.mul_one, one_kronecker_one]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

private theorem embedPairMatrix_eq_split_cg {n : ℕ} (cut : Fin n → Bool) {i j : Fin n}
    (hcut : cut i = cut j) (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedPairMatrix_cg i j H =
      if h : cut i = false then
        splitMatrix cut (embedPairSub_cg ⟨i, h⟩ ⟨j, hcut.symm.trans h⟩ H) 1
      else
        splitMatrix cut 1 (embedPairSub_cg ⟨i, by cases hc : cut i <;> simp_all⟩
          ⟨j, by cases hc : cut i <;> simp_all⟩ H) := by
  split_ifs with h
  · have hj : cut j = false := hcut.symm.trans h
    ext x y
    simp only [embedPairMatrix_cg, splitMatrix, embedPairSub_cg, Matrix.one_apply]
    have hiff : (∀ k : Fin n, k ≠ i → k ≠ j → x k = y k) ↔
        ((∀ k : {k : Fin n // cut k = false}, k ≠ ⟨i, h⟩ → k ≠ ⟨j, hj⟩ → x k.val = y k.val) ∧
          (fun k : {k : Fin n // cut k = true} => x k.val) =
            fun k : {k : Fin n // cut k = true} => y k.val) := by
      constructor
      · intro hall
        refine ⟨fun k hki hkj => hall k.val (fun e => hki (Subtype.ext e))
            (fun e => hkj (Subtype.ext e)), funext fun k => ?_⟩
        have hki : k.val ≠ i := fun e => by have := k.property; rw [e, h] at this; cases this
        have hkj : k.val ≠ j := fun e => by have := k.property; rw [e, hj] at this; cases this
        exact hall k.val hki hkj
      · rintro ⟨h0, h1⟩ k hki hkj
        cases hc : cut k
        · exact h0 ⟨k, hc⟩ (fun e => hki (congrArg Subtype.val e))
            (fun e => hkj (congrArg Subtype.val e))
        · exact congrFun h1 ⟨k, hc⟩
    by_cases hall : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
    · rw [ite_eq_left hall, ite_eq_left (hiff.1 hall).1, ite_eq_left (hiff.1 hall).2, mul_one]
    · rw [ite_eq_right hall]
      by_cases h0 : ∀ k : {k : Fin n // cut k = false}, k ≠ ⟨i, h⟩ → k ≠ ⟨j, hj⟩ → x k.val = y k.val
      · have h1 : (fun k : {k : Fin n // cut k = true} => x k.val) ≠
            fun k : {k : Fin n // cut k = true} => y k.val :=
          fun h1 => hall (hiff.2 ⟨h0, h1⟩)
        rw [ite_eq_right h1, mul_zero]
      · rw [ite_eq_right h0, zero_mul]
  · have hi : cut i = true := by cases hc : cut i <;> simp_all
    have hj : cut j = true := hcut.symm.trans hi
    ext x y
    simp only [embedPairMatrix_cg, splitMatrix, embedPairSub_cg, Matrix.one_apply]
    have hiff : (∀ k : Fin n, k ≠ i → k ≠ j → x k = y k) ↔
        ((fun k : {k : Fin n // cut k = false} => x k.val) =
            (fun k : {k : Fin n // cut k = false} => y k.val) ∧
          (∀ k : {k : Fin n // cut k = true}, k ≠ ⟨i, hi⟩ → k ≠ ⟨j, hj⟩ → x k.val = y k.val)) := by
      constructor
      · intro hall
        refine ⟨funext fun k => ?_, fun k hki hkj => hall k.val
          (fun e => hki (Subtype.ext e)) (fun e => hkj (Subtype.ext e))⟩
        have hki : k.val ≠ i := fun e => by have := k.property; rw [e, hi] at this; cases this
        have hkj : k.val ≠ j := fun e => by have := k.property; rw [e, hj] at this; cases this
        exact hall k.val hki hkj
      · rintro ⟨h0, h1⟩ k hki hkj
        cases hc : cut k
        · exact congrFun h0 ⟨k, hc⟩
        · exact h1 ⟨k, hc⟩ (fun e => hki (congrArg Subtype.val e))
            (fun e => hkj (congrArg Subtype.val e))
    by_cases hall : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
    · rw [ite_eq_left hall, ite_eq_left (hiff.1 hall).1, ite_eq_left (hiff.1 hall).2, one_mul]
    · rw [ite_eq_right hall]
      by_cases h0 : (fun k : {k : Fin n // cut k = false} => x k.val) =
          fun k : {k : Fin n // cut k = false} => y k.val
      · have h1 : ¬∀ k : {k : Fin n // cut k = true},
            k ≠ ⟨i, hi⟩ → k ≠ ⟨j, hj⟩ → x k.val = y k.val :=
          fun h1 => hall (hiff.2 ⟨h0, h1⟩)
        rw [ite_eq_right h1, mul_zero]
      · rw [ite_eq_right h0, zero_mul]

private def pairIdx_cg {n : ℕ} (i j : Fin n) (a : Fin 3) : Fin n → Option (Fin 3) :=
  Function.update (Function.update (fun _ => none) i (some a)) j (some a)

private noncomputable def corrFunc_cg {n : ℕ} (i j : Fin n) (s : Bool) : NTable n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (pairIdx_cg i j 0) : NTable n →L[ℝ] ℝ) +
    (if s then (-1 : ℝ) else 1) •
      (ContinuousLinearMap.proj (pairIdx_cg i j 1) : NTable n →L[ℝ] ℝ) +
    (ContinuousLinearMap.proj (pairIdx_cg i j 2) : NTable n →L[ℝ] ℝ)

private theorem corrFunc_apply_cg {n : ℕ} (i j : Fin n) (s : Bool) (w : NTable n) :
    corrFunc_cg i j s w =
      w (pairIdx_cg i j 0) + (if s then -1 else 1) * w (pairIdx_cg i j 1) +
        w (pairIdx_cg i j 2) := by
  cases s <;> simp [corrFunc_cg]

private theorem bloch_vector_norm_le_one_cg {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) {M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hM : M ∈ (quantum (ι → Fin 2)).states) :
    ‖(WithLp.toLp 2 fun a : Fin 3 =>
      (singleSubMat_cg i (pauli (some a)) * M).trace.re : E 3)‖ ≤ 1 := by
  let u : E 3 := WithLp.toLp 2 fun a : Fin 3 =>
    (singleSubMat_cg i (pauli (some a)) * M).trace.re
  change ‖u‖ ≤ 1
  by_cases hu : u = 0
  · rw [hu, norm_zero]; norm_num
  · let d : E 3 := ‖u‖⁻¹ • (-u)
    have hd : ‖d‖ = 1 := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
    have hE_psd : (singleSubMat_cg i (bloch d)).PosSemidef := by
      refine posSemidef_subprod_fin _ fun k => ?_
      by_cases hk : k = i
      · subst hk; simp [(bloch_mem hd.le).1]
      · simp [hk, Matrix.PosSemidef.one]
    have hnn : 0 ≤ (singleSubMat_cg i (bloch d) * M).trace.re :=
      (Complex.nonneg_iff.1 (trace_mul_nonneg hE_psd hM.1)).1
    have hbl : bloch d = ((1 / 2 : ℝ) : ℂ) •
        (1 + (d 0 : ℂ) • pauli (some 0) + (d 1 : ℂ) • pauli (some 1) +
          (d 2 : ℂ) • pauli (some 2)) := by
      ext a b; fin_cases a <;> fin_cases b <;>
        (apply Complex.ext <;> simp [bloch, pauli] <;> ring)
    have hupd_add : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        singleSubMat_cg i (X + Y) = singleSubMat_cg i X + singleSubMat_cg i Y := fun X Y => by
      ext x y
      simp only [singleSubMat_cg, subprodMat, Matrix.add_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hr : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
          ∏ k ∈ Finset.univ.erase i,
            Function.update (fun _ : ι => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i Z k (x k) (y k) =
          ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x k) (y k) := fun Z =>
        Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
      rw [Function.update_self, Function.update_self, Function.update_self, hr, hr, hr,
        Matrix.add_apply, add_mul]
    have hupd_smul : ∀ (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ),
        singleSubMat_cg i (c • X) = c • singleSubMat_cg i X := fun c X => by
      ext x y
      simp only [singleSubMat_cg, subprodMat, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hr : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
          ∏ k ∈ Finset.univ.erase i,
            Function.update (fun _ : ι => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i Z k (x k) (y k) =
          ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x k) (y k) := fun Z =>
        Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
      rw [Function.update_self, Function.update_self, hr, hr, Matrix.smul_apply, smul_eq_mul,
        mul_assoc]
    have hupd_one : singleSubMat_cg i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [singleSubMat_cg, ← subprodMat_one_cg]
      refine congrArg subprodMat (funext fun k => by by_cases hk : k = i <;> simp [hk])
    have hval : (singleSubMat_cg i (bloch d) * M).trace.re = (1 - ‖u‖) / 2 := by
      rw [hbl, hupd_smul, hupd_add, hupd_add, hupd_add, hupd_one, hupd_smul, hupd_smul, hupd_smul,
        Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_add, trace_add,
        trace_add, trace_smul, trace_smul, trace_smul, hM.2]
      have hre_smul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) • z).re = r * z.re := fun r z => by
        simp [Complex.mul_re]
      rw [hre_smul, Complex.add_re, Complex.add_re, Complex.add_re, Complex.one_re,
        hre_smul, hre_smul, hre_smul]
      have hdot : d 0 * u 0 + d 1 * u 1 + d 2 * u 2 = -‖u‖ := by
        have h1 : inner ℝ d u = d 0 * u 0 + d 1 * u 1 + d 2 * u 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp [mul_comm]
        rw [← h1]
        simp only [d, inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq,
          RCLike.conj_to_real]
        have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
        field_simp
      change (1 / 2 : ℝ) * (1 + d 0 * u 0 + d 1 * u 1 + d 2 * u 2) = (1 - ‖u‖) / 2
      linarith
    rw [hval] at hnn
    linarith

private theorem corrFunc_ge_neg_one_cutSeparable_cg {n : ℕ} (cut : Fin n → Bool)
    {i j : Fin n} (hcut : cut i ≠ cut j) (s : Bool) {w : NTable n}
    (hw : w ∈ closure (Set.range (cutSeparableSystem cut).table)) :
    -1 ≤ corrFunc_cg i j s w := by
  have hij : i ≠ j := fun h => hcut (h ▸ rfl)
  have hcl_w : IsClosed {z : NTable n | -1 ≤ corrFunc_cg i j s z} :=
    isClosed_le continuous_const (corrFunc_cg i j s).continuous
  refine closure_minimal ?_ hcl_w hw
  rintro _ ⟨ρ, rfl⟩
  rw [cutSeparableSystem_table_eq_cg]
  let f : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => corrFunc_cg i j s (nMatrixTable M)
      map_add' := fun A B => by rw [nMatrixTable_add_cg, map_add]
      map_smul' := fun c A => by
        change corrFunc_cg i j s (nMatrixTable ((c : ℂ) • A)) =
          c * corrFunc_cg i j s (nMatrixTable A)
        rw [nMatrixTable_smul_real_cg, map_smul, smul_eq_mul] }
  have hf_cont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hcl_M : IsClosed {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | -1 ≤ f M} :=
    isClosed_le continuous_const hf_cont
  have hconv_M : Convex ℝ {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | -1 ≤ f M} :=
    convex_halfSpace_ge f.isLinear (-1)
  refine closure_minimal (convexHull_min ?_ hconv_M) hcl_M ρ.property
  rintro _ ⟨M₀, M₁, rfl⟩
  change -1 ≤ corrFunc_cg i j s (nMatrixTable (splitMatrix cut M₀.val M₁.val))
  have hre_tr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι) (a : Fin 3)
      (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ), M.IsHermitian →
      ((singleSubMat_cg p (pauli (some a)) * M).trace).im = 0 := by
    intro ι _ _ p a M hMh
    have hPh : (singleSubMat_cg p (pauli (some a))).IsHermitian := by
      rw [Matrix.IsHermitian, singleSubMat_cg, subprodMat_conjTranspose_cg]
      refine congrArg subprodMat (funext fun k => by
        by_cases hk : k = p
        · subst hk; simp [(pauli_herm_cg (some a)).eq]
        · simp [hk])
    have hconj : star (singleSubMat_cg p (pauli (some a)) * M).trace =
        (singleSubMat_cg p (pauli (some a)) * M).trace := by
      rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hMh.eq, hPh.eq, Matrix.trace_mul_comm]
    have hre := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at hre
    linarith
  have hbound : ∀ (u v : E 3), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      -1 ≤ u 0 * v 0 + (if s then -1 else 1) * (u 1 * v 1) + u 2 * v 2 := by
    intro u v hu hv
    let v' : E 3 := if s then reflectYVec v else v
    have hv' : ‖v'‖ ≤ 1 := by
      cases s
      · exact hv
      · simp only [v', ite_true]
        have hsq : ‖reflectYVec v‖ ^ 2 = ‖v‖ ^ 2 := by simp [norm_sq_three, reflectYVec]
        rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq]
    have hinner : u 0 * v 0 + (if s then -1 else 1) * (u 1 * v 1) + u 2 * v 2 = inner ℝ u v' := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      cases s <;> (simp [v', reflectYVec]; ring)
    rw [hinner]
    have hcs := abs_real_inner_le_norm u v'
    have hmul : ‖u‖ * ‖v'‖ ≤ 1 := by nlinarith [norm_nonneg u, norm_nonneg v']
    linarith [(abs_le.1 hcs).1]
  cases hci : cut i
  · have hcj : cut j = true := by cases h : cut j <;> simp_all
    have hpair_split : ∀ a : Fin 3,
        pauliProd (pairIdx_cg i j a) =
          splitMatrix cut (singleSubMat_cg ⟨i, hci⟩ (pauli (some a)))
            (singleSubMat_cg ⟨j, hcj⟩ (pauli (some a))) := fun a => by
      ext x y
      simp only [pauliProd, splitMatrix, singleSubMat_cg, subprodMat]
      have h0 : ∏ k : {k : Fin n // cut k = false},
          Function.update (fun _ : {k : Fin n // cut k = false} => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ⟨i, hci⟩ (pauli (some a)) k (x k.val) (y k.val) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => cut k = false),
            pauli (pairIdx_cg i j a k) (x k) (y k) := by
        rw [Finset.prod_subtype (Finset.univ.filter fun k : Fin n => cut k = false)
          (p := fun k : Fin n => cut k = false) (fun k => by simp)]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hkj : k.val ≠ j := fun e => by have := k.property; rw [e, hcj] at this; cases this
        by_cases hki : k.val = i
        · have hk' : k = ⟨i, hci⟩ := Subtype.ext hki
          subst hk'; simp [pairIdx_cg, hij]
        · have hk' : k ≠ ⟨i, hci⟩ := fun e => hki (congrArg Subtype.val e)
          simp [pairIdx_cg, hki, hkj, hk', pauli]
      have h1 : ∏ k : {k : Fin n // cut k = true},
          Function.update (fun _ : {k : Fin n // cut k = true} => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ⟨j, hcj⟩ (pauli (some a)) k (x k.val) (y k.val) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬cut k = false),
            pauli (pairIdx_cg i j a k) (x k) (y k) := by
        rw [Finset.prod_subtype (Finset.univ.filter fun k : Fin n => ¬cut k = false)
          (p := fun k : Fin n => cut k = true)
          (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases cut k <;> simp)]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hki : k.val ≠ i := fun e => by have := k.property; rw [e, hci] at this; cases this
        by_cases hkj : k.val = j
        · have hk' : k = ⟨j, hcj⟩ := Subtype.ext hkj
          subst hk'; simp [pairIdx_cg]
        · have hk' : k ≠ ⟨j, hcj⟩ := fun e => hkj (congrArg Subtype.val e)
          simp [pairIdx_cg, hki, hkj, hk', pauli]
      rw [h0, h1, Finset.prod_filter_mul_prod_filter_not]
    let i0 : {k : Fin n // cut k = false} := ⟨i, hci⟩
    let j1 : {k : Fin n // cut k = true} := ⟨j, hcj⟩
    let u : E 3 := WithLp.toLp 2 fun a : Fin 3 =>
      (singleSubMat_cg i0 (pauli (some a)) * M₀.val).trace.re
    let v : E 3 := WithLp.toLp 2 fun a : Fin 3 =>
      (singleSubMat_cg j1 (pauli (some a)) * M₁.val).trace.re
    have hcoord : ∀ a : Fin 3,
        nMatrixTable (splitMatrix cut M₀.val M₁.val) (pairIdx_cg i j a) = u a * v a := fun a => by
      rw [nMatrixTable, hpair_split a, splitMatrix_mul_cg, splitMatrix_trace_cg,
        Complex.mul_re, hre_tr i0 a M₀.val M₀.property.1.1,
        hre_tr j1 a M₁.val M₁.property.1.1, mul_zero, sub_zero]
    rw [corrFunc_apply_cg, hcoord 0, hcoord 1, hcoord 2]
    exact hbound u v (bloch_vector_norm_le_one_cg i0 M₀.property)
      (bloch_vector_norm_le_one_cg j1 M₁.property)
  · have hcj : cut j = false := by cases h : cut j <;> simp_all
    have hpair_split : ∀ a : Fin 3,
        pauliProd (pairIdx_cg i j a) =
          splitMatrix cut (singleSubMat_cg ⟨j, hcj⟩ (pauli (some a)))
            (singleSubMat_cg ⟨i, hci⟩ (pauli (some a))) := fun a => by
      ext x y
      simp only [pauliProd, splitMatrix, singleSubMat_cg, subprodMat]
      have h0 : ∏ k : {k : Fin n // cut k = false},
          Function.update (fun _ : {k : Fin n // cut k = false} => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ⟨j, hcj⟩ (pauli (some a)) k (x k.val) (y k.val) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => cut k = false),
            pauli (pairIdx_cg i j a k) (x k) (y k) := by
        rw [Finset.prod_subtype (Finset.univ.filter fun k : Fin n => cut k = false)
          (p := fun k : Fin n => cut k = false) (fun k => by simp)]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hki : k.val ≠ i := fun e => by have := k.property; rw [e, hci] at this; cases this
        by_cases hkj : k.val = j
        · have hk' : k = ⟨j, hcj⟩ := Subtype.ext hkj
          subst hk'; simp [pairIdx_cg]
        · have hk' : k ≠ ⟨j, hcj⟩ := fun e => hkj (congrArg Subtype.val e)
          simp [pairIdx_cg, hki, hkj, hk', pauli]
      have h1 : ∏ k : {k : Fin n // cut k = true},
          Function.update (fun _ : {k : Fin n // cut k = true} => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ⟨i, hci⟩ (pauli (some a)) k (x k.val) (y k.val) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬cut k = false),
            pauli (pairIdx_cg i j a k) (x k) (y k) := by
        rw [Finset.prod_subtype (Finset.univ.filter fun k : Fin n => ¬cut k = false)
          (p := fun k : Fin n => cut k = true)
          (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases cut k <;> simp)]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hkj : k.val ≠ j := fun e => by have := k.property; rw [e, hcj] at this; cases this
        by_cases hki : k.val = i
        · have hk' : k = ⟨i, hci⟩ := Subtype.ext hki
          subst hk'; simp [pairIdx_cg, hij]
        · have hk' : k ≠ ⟨i, hci⟩ := fun e => hki (congrArg Subtype.val e)
          simp [pairIdx_cg, hki, hkj, hk', pauli]
      rw [h0, h1, Finset.prod_filter_mul_prod_filter_not]
    let j0 : {k : Fin n // cut k = false} := ⟨j, hcj⟩
    let i1 : {k : Fin n // cut k = true} := ⟨i, hci⟩
    let u : E 3 := WithLp.toLp 2 fun a : Fin 3 =>
      (singleSubMat_cg j0 (pauli (some a)) * M₀.val).trace.re
    let v : E 3 := WithLp.toLp 2 fun a : Fin 3 =>
      (singleSubMat_cg i1 (pauli (some a)) * M₁.val).trace.re
    have hcoord : ∀ a : Fin 3,
        nMatrixTable (splitMatrix cut M₀.val M₁.val) (pairIdx_cg i j a) = u a * v a := fun a => by
      rw [nMatrixTable, hpair_split a, splitMatrix_mul_cg, splitMatrix_trace_cg,
        Complex.mul_re, hre_tr j0 a M₀.val M₀.property.1.1,
        hre_tr i1 a M₁.val M₁.property.1.1, mul_zero, sub_zero]
    rw [corrFunc_apply_cg, hcoord 0, hcoord 1, hcoord 2]
    exact hbound u v (bloch_vector_norm_le_one_cg j0 M₀.property)
      (bloch_vector_norm_le_one_cg i1 M₁.property)

private noncomputable def singletPsi_cg {n : ℕ} (i j : Fin n) : (Fin n → Fin 2) → ℂ :=
  let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  fun x =>
    if x = Function.update (fun _ => 0) j 1 then c
    else if x = Function.update (fun _ => 0) i 1 then -c
    else 0

private noncomputable def singletMat_cg {n : ℕ} (i j : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.vecMulVec (singletPsi_cg i j) (star (singletPsi_cg i j))

private theorem singletMat_mem_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    singletMat_cg i j ∈ (quantum (Fin n → Fin 2)).states := by
  let x01 : Fin n → Fin 2 := Function.update (fun _ => 0) j 1
  let x10 : Fin n → Fin 2 := Function.update (fun _ => 0) i 1
  have hxne : x01 ≠ x10 := fun h => by
    have := congrFun h i; simp [x01, x10, hij] at this
  have hc2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * star ((Real.sqrt 2 / 2 : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨Matrix.PosSemidef.outer_self_conj (singletPsi_cg i j), ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, singletMat_cg, Matrix.vecMulVec_apply, Pi.star_apply]
  have hterm : ∀ x : Fin n → Fin 2, singletPsi_cg i j x * star (singletPsi_cg i j x) =
      (if x = x01 then ((1 / 2 : ℝ) : ℂ) else 0) +
        (if x = x10 then ((1 / 2 : ℝ) : ℂ) else 0) := fun x => by
    by_cases h1 : x = x01
    · subst h1; simp only [singletPsi_cg, x01, x10, hxne, ite_true, ite_false, add_zero]; exact hc2
    · by_cases h2 : x = x10
      · subst h2
        simp only [singletPsi_cg, x01, x10, h1, ite_true, ite_false, zero_add, star_neg, mul_neg,
          neg_mul, neg_neg]
        exact hc2
      · simp [singletPsi_cg, x01, x10, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  push_cast
  norm_num

private theorem corrFunc_flipYAt_singletMat_cg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (ε : Fin n → Bool) :
    corrFunc_cg i j (xor (ε i) (ε j)) (flipYAt ε (nMatrixTable (singletMat_cg i j))) = -3 := by
  have hsing : ∀ a : Fin 3, nMatrixTable (singletMat_cg i j) (pairIdx_cg i j a) = -1 := by
    intro a
    let x01 : Fin n → Fin 2 := Function.update (fun _ => 0) j 1
    let x10 : Fin n → Fin 2 := Function.update (fun _ => 0) i 1
    have hxne : x01 ≠ x10 := fun h => by have := congrFun h i; simp [x01, x10, hij] at this
    let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    have hpsi : singletPsi_cg i j = c • Pi.single x01 1 + (-c) • Pi.single x10 1 :=
      funext fun x => by
      by_cases h1 : x = x01
      · subst h1; simp [singletPsi_cg, x01, x10, hxne, c]
      · by_cases h2 : x = x10
        · subst h2; simp [singletPsi_cg, x01, x10, h1, c]
        · simp [singletPsi_cg, x01, x10, h1, h2, c]
    have htr : (pauliProd (pairIdx_cg i j a) * singletMat_cg i j).trace =
        star (singletPsi_cg i j) ⬝ᵥ pauliProd (pairIdx_cg i j a) *ᵥ singletPsi_cg i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, singletMat_cg,
        Matrix.vecMulVec_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hc2 : star c * c = ((1 / 2 : ℝ) : ℂ) := by
      simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hquad : ∀ A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
        star (singletPsi_cg i j) ⬝ᵥ A *ᵥ singletPsi_cg i j =
          ((1 / 2 : ℝ) : ℂ) * (A x01 x01 - A x01 x10 - A x10 x01 + A x10 x10) := fun A => by
      rw [hpsi]
      simp only [dotProduct, mulVec, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_neg, Pi.single_apply, star_ite, star_zero, mul_ite, ite_mul, mul_one,
        mul_zero, zero_mul, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      linear_combination (A x01 x01 - A x01 x10 - A x10 x01 + A x10 x10) * hc2
    have hpp : ∀ (x y : Fin n → Fin 2),
        (∀ k : Fin n, k ≠ i → k ≠ j → x k = 0 ∧ y k = 0) →
        pauliProd (pairIdx_cg i j a) x y =
          pauli (some a) (x i) (y i) * pauli (some a) (x j) (y j) := fun x y h0 => by
      simp only [pauliProd]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
      have hrest :
          ∏ k ∈ (Finset.univ.erase i).erase j, pauli (pairIdx_cg i j a k) (x k) (y k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          have hk0 := h0 k hki hkj
          simp [pairIdx_cg, hki, hkj, hk0.1, hk0.2, pauli]
      rw [hrest, mul_one]
      simp [pairIdx_cg, hij]
    have h0_01_01 : ∀ k, k ≠ i → k ≠ j → x01 k = 0 ∧ x01 k = 0 := fun k _ hkj => by simp [x01, hkj]
    have h0_01_10 : ∀ k, k ≠ i → k ≠ j → x01 k = 0 ∧ x10 k = 0 := fun k hki hkj => by
      simp [x01, x10, hki, hkj]
    have h0_10_01 : ∀ k, k ≠ i → k ≠ j → x10 k = 0 ∧ x01 k = 0 := fun k hki hkj => by
      simp [x01, x10, hki, hkj]
    have h0_10_10 : ∀ k, k ≠ i → k ≠ j → x10 k = 0 ∧ x10 k = 0 := fun k hki _ => by simp [x10, hki]
    have hxi01 : x01 i = 0 := by simp [x01, hij]
    have hxj01 : x01 j = 1 := by simp [x01]
    have hxi10 : x10 i = 1 := by simp [x10]
    have hxj10 : x10 j = 0 := by simp [x10, hij.symm]
    simp only [nMatrixTable, htr, hquad, hpp x01 x01 h0_01_01, hpp x01 x10 h0_01_10,
      hpp x10 x01 h0_10_01, hpp x10 x10 h0_10_10, hxi01, hxj01, hxi10, hxj10]
    fin_cases a <;> (simp [pauli]; norm_num)
  have hflip0 : flipYAt ε (nMatrixTable (singletMat_cg i j)) (pairIdx_cg i j 0) = -1 := by
    simp only [flipYAt]
    have h1 : (∏ k : Fin n,
        if ε k = true ∧ pairIdx_cg i j 0 k = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k _ => by
        by_cases hkj : k = j
        · subst hkj; simp [pairIdx_cg]
        · by_cases hki : k = i
          · subst hki; simp [pairIdx_cg, hij]
          · simp [pairIdx_cg, hki, hkj]
    rw [h1, one_mul, hsing 0]
  have hflip2 : flipYAt ε (nMatrixTable (singletMat_cg i j)) (pairIdx_cg i j 2) = -1 := by
    simp only [flipYAt]
    have h1 : (∏ k : Fin n,
        if ε k = true ∧ pairIdx_cg i j 2 k = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k _ => by
        by_cases hkj : k = j
        · subst hkj; simp [pairIdx_cg]
        · by_cases hki : k = i
          · subst hki; simp [pairIdx_cg, hij]
          · simp [pairIdx_cg, hki, hkj]
    rw [h1, one_mul, hsing 2]
  have hflip1 : flipYAt ε (nMatrixTable (singletMat_cg i j)) (pairIdx_cg i j 1) =
      if xor (ε i) (ε j) then 1 else -1 := by
    simp only [flipYAt]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if ε k = true ∧ pairIdx_cg i j 1 k = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [pairIdx_cg, hki, hkj]
    rw [hrest, mul_one, hsing 1]
    have hi1 : pairIdx_cg i j 1 i = some (1 : Fin 3) := by simp [pairIdx_cg, hij]
    have hj1 : pairIdx_cg i j 1 j = some (1 : Fin 3) := by simp [pairIdx_cg]
    rw [hi1, hj1]
    cases ε i <;> cases ε j <;> norm_num
  rw [corrFunc_apply_cg, hflip0, hflip1, hflip2]
  cases xor (ε i) (ε j) <;> norm_num

private theorem cutSeparableSystem_turns_cg {n : ℕ} (cut : Fin n → Bool) (i : Fin n) :
    (cutSeparableSystem cut).TurnsPart i := by
  intro ω ω' hω hω'
  obtain ⟨H, hH, hflow⟩ := exists_phase (ballIsQubit.pure hω) (ballIsQubit.pure hω')
  let φ : Motion (ball 3) := ballIsQubit.symm.move (phaseMotion hH)
  let Hn : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i H)
  have hHn_split := tensorMatrix_eq_split_single_cg cut i H
  have hHn_inv : IsInvolution Hn := by
    dsimp only [Hn]
    rw [hHn_split]
    split_ifs with h
    · exact splitMatrix_involution_left_cg cut
        (singleSubMat_involution_cg (⟨i, h⟩ : {k : Fin n // cut k = false}) hH)
    · exact splitMatrix_involution_right_cg cut
        (singleSubMat_involution_cg
          (⟨i, by cases hc : cut i <;> simp_all⟩ : {k : Fin n // cut k = true}) hH)
  have hmaps : ∀ t : ℝ, Set.MapsTo (fun M => phase Hn t * M * (phase Hn t)ᴴ)
      (cutSeparableQuantum cut).states (cutSeparableQuantum cut).states := fun t => by
    refine mapsTo_cutSeparable_conj_cg cut (phase Hn t) fun M₀ M₁ => ?_
    dsimp only [Hn]
    rw [hHn_split]
    split_ifs with h
    · have hH₀ := singleSubMat_involution_cg (⟨i, h⟩ : {k : Fin n // cut k = false}) hH
      rw [phase_splitMatrix_left_cg, splitMatrix_conjTranspose_cg, conjTranspose_one,
        splitMatrix_mul_cg, splitMatrix_mul_cg, Matrix.one_mul, Matrix.mul_one]
      exact subset_closure (subset_convexHull ℝ _
        ⟨(phaseMotion hH₀).flow t M₀, M₁, rfl⟩)
    · have hH₁ := singleSubMat_involution_cg
        (⟨i, by cases hc : cut i <;> simp_all⟩ : {k : Fin n // cut k = true}) hH
      rw [phase_splitMatrix_right_cg, splitMatrix_conjTranspose_cg, conjTranspose_one,
        splitMatrix_mul_cg, splitMatrix_mul_cg, Matrix.one_mul, Matrix.mul_one]
      exact subset_closure (subset_convexHull ℝ _
        ⟨M₀, (phaseMotion hH₁).flow t M₁, rfl⟩)
  let Φ : Motion (cutSeparableQuantum cut) := restrictPhaseMotion_cg cut hHn_inv hmaps
  have hphase_eq : ∀ t : ℝ, phase Hn t =
      tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i
        (phase H t)) := fun t => by
    have h1 : (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
        tensorMatrix (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      (subprodMat_one_cg (ι := Fin n)).symm
    have hadd : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
        tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i (X + Y)) =
          tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i X) +
          tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i Y) := by
      intro X Y; ext x y
      simp only [tensorMatrix, Matrix.add_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hr : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
          ∏ k ∈ Finset.univ.erase i,
            Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i Z k (x k) (y k) =
          ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x k) (y k) := fun Z =>
        Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
      rw [Function.update_self, Function.update_self, Function.update_self, hr, hr, hr,
        Matrix.add_apply, add_mul]
    have hsmul : ∀ (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ),
        tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i (c • X)) =
          c • tensorMatrix
            (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i X) := by
      intro c X; ext x y
      simp only [tensorMatrix, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hr : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
          ∏ k ∈ Finset.univ.erase i,
            Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i Z k (x k) (y k) =
          ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x k) (y k) := fun Z =>
        Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
      rw [Function.update_self, Function.update_self, hr, hr, Matrix.smul_apply, smul_eq_mul,
        mul_assoc]
    have h1' : (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
        tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i 1) := by
      rw [h1]
      exact congrArg tensorMatrix (funext fun k => by by_cases hk : k = i <;> simp [hk])
    simp only [phase, Hn]
    rw [hadd, hsmul, hsmul, ← h1']
  refine ⟨φ, Φ, Real.pi / 2, ?_, fun t ρ qs => ?_⟩
  · change ballIsQubit.toEquiv.symm ((phaseMotion hH).flow (Real.pi / 2)
      (ballIsQubit.toEquiv ω)) = ω'
    rw [hflow, Equiv.symm_apply_apply]
  · change ((tensorMatrix fun k => (ballIsQubit.symm.pull (qs k)).effect) *
        (phase Hn t * ρ.val * (phase Hn t)ᴴ)).trace.re =
      ((tensorMatrix fun k =>
          (ballIsQubit.symm.pull (Function.update qs i (φ.pull t (qs i)) k)).effect) *
        ρ.val).trace.re
    rw [hphase_eq t, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    have htm_ct : ∀ A : Fin n → Matrix (Fin 2) (Fin 2) ℂ,
        (tensorMatrix A)ᴴ = tensorMatrix fun k => (A k)ᴴ := subprodMat_conjTranspose_cg
    have htm_mul : ∀ A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ,
        tensorMatrix A * tensorMatrix B = tensorMatrix fun k => A k * B k := subprodMat_mul_cg
    rw [htm_ct, htm_mul, htm_mul]
    refine congrArg (fun M => (M * ρ.val).trace.re) (congrArg tensorMatrix (funext fun k => ?_))
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      rw [← effect_pull hH t (ballIsQubit.symm.pull (qs k))]
      refine congrArg Question.effect (Question.ext (funext fun σ => ?_))
      change (qs k).yes (ballIsQubit.toEquiv.symm ((phaseMotion hH).flow t σ)) =
        (qs k).yes (ballIsQubit.toEquiv.symm ((phaseMotion hH).flow t
          (ballIsQubit.toEquiv (ballIsQubit.toEquiv.symm σ))))
      rw [Equiv.apply_symm_apply]
    · simp [hk]

private theorem cutSeparableSystem_sameSide_interacts_cg {n : ℕ} (cut : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) (hcut : cut i = cut j) :
    (cutSeparableSystem cut).PairInteracts i j := by
  let H := embedPairMatrix_cg i j controlledPhase
  have hH_split := embedPairMatrix_eq_split_cg cut hcut controlledPhase
  have hH : IsInvolution H := by
    dsimp only [H]
    rw [hH_split]
    split_ifs with h
    · exact splitMatrix_involution_left_cg cut
        (embedPairSub_involution_cg (fun e => hij (congrArg Subtype.val e))
          controlledPhase_involution)
    · exact splitMatrix_involution_right_cg cut
        (embedPairSub_involution_cg (fun e => hij (congrArg Subtype.val e))
          controlledPhase_involution)
  have hmaps : ∀ t : ℝ, Set.MapsTo (fun M => phase H t * M * (phase H t)ᴴ)
      (cutSeparableQuantum cut).states (cutSeparableQuantum cut).states := fun t => by
    refine mapsTo_cutSeparable_conj_cg cut (phase H t) fun M₀ M₁ => ?_
    dsimp only [H]
    rw [hH_split]
    split_ifs with h
    · have hH₀ := embedPairSub_involution_cg
        (i := (⟨i, h⟩ : {k : Fin n // cut k = false}))
        (j := (⟨j, hcut.symm.trans h⟩ : {k : Fin n // cut k = false}))
        (fun e => hij (congrArg Subtype.val e)) controlledPhase_involution
      rw [phase_splitMatrix_left_cg, splitMatrix_conjTranspose_cg, conjTranspose_one,
        splitMatrix_mul_cg, splitMatrix_mul_cg, Matrix.one_mul, Matrix.mul_one]
      exact subset_closure (subset_convexHull ℝ _ ⟨(phaseMotion hH₀).flow t M₀, M₁, rfl⟩)
    · have hi : cut i = true := by cases hc : cut i <;> simp_all
      have hH₁ := embedPairSub_involution_cg
        (i := (⟨i, hi⟩ : {k : Fin n // cut k = true}))
        (j := (⟨j, hcut.symm.trans hi⟩ : {k : Fin n // cut k = true}))
        (fun e => hij (congrArg Subtype.val e)) controlledPhase_involution
      rw [phase_splitMatrix_right_cg, splitMatrix_conjTranspose_cg, conjTranspose_one,
        splitMatrix_mul_cg, splitMatrix_mul_cg, Matrix.one_mul, Matrix.mul_one]
      exact subset_closure (subset_convexHull ℝ _ ⟨M₀, (phaseMotion hH₁).flow t M₁, rfl⟩)
  let Φ : Motion (cutSeparableQuantum cut) := restrictPhaseMotion_cg cut hH hmaps
  let rest := {k : Fin n // k ≠ i ∧ k ≠ j}
  let e : (Fin n → Fin 2) ≃ (Fin 2 × Fin 2) × (rest → Fin 2) :=
    { toFun := fun x => ((x i, x j), fun k => x k.val)
      invFun := fun p k => if h1 : k = i then p.1.1 else if h2 : k = j then p.1.2
        else p.2 ⟨k, h1, h2⟩
      left_inv := fun x => funext fun k => by
        dsimp only; split_ifs with h1 h2
        · exact h1 ▸ rfl
        · exact h2 ▸ rfl
        · rfl
      right_inv := fun p => Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
        (funext fun k => by simp [k.property.1, k.property.2]) }
  have hemb_sub : ∀ V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      embedPairMatrix_cg i j V =
        (V ⊗ₖ (1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ)).submatrix e e := fun V => by
    ext x y
    simp only [embedPairMatrix_cg, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
      Equiv.coe_fn_mk, Matrix.one_apply]
    have hiff : (∀ k : Fin n, k ≠ i → k ≠ j → x k = y k) ↔
        ((fun k : rest => x k.val) = fun k : rest => y k.val) :=
      ⟨fun h => funext fun k => h k.val k.property.1 k.property.2,
       fun h k h1 h2 => congrFun h ⟨k, h1, h2⟩⟩
    by_cases h : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h')), mul_zero]
  have hph_emb : ∀ s : ℝ, phase H s = embedPairMatrix_cg i j (phase controlledPhase s) := by
    intro s
    dsimp only [H]
    rw [hemb_sub, hemb_sub]
    ext x y
    simp only [phase, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hr : (e x).2 = (e y).2
    · have hiff : x = y ↔ (e x).1 = (e y).1 := by
        rw [← e.injective.eq_iff, Prod.ext_iff]; simp [hr]
      simp [hr, hiff]
    · have hxy : x ≠ y := fun h => hr (h ▸ rfl)
      simp [hr, hxy]
  have hsub_mul : ∀ A B : Matrix ((Fin 2 × Fin 2) × (rest → Fin 2))
      ((Fin 2 × Fin 2) × (rest → Fin 2)) ℂ,
      A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := fun A B => by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.sum_comp fun z => A (e x) z * B z (e y)
  have hsub_tr : ∀ A : Matrix ((Fin 2 × Fin 2) × (rest → Fin 2))
      ((Fin 2 × Fin 2) × (rest → Fin 2)) ℂ,
      (A.submatrix e e).trace = A.trace := fun A => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact e.sum_comp fun z => A z z
  have htm_sub : ∀ A : Fin n → Matrix (Fin 2) (Fin 2) ℂ,
      tensorMatrix A = ((A i ⊗ₖ A j) ⊗ₖ subprodMat (fun k : rest => A k.val)).submatrix e e := by
    intro A
    ext x y
    simp only [tensorMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
      Equiv.coe_fn_mk, subprodMat]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
    congr 1
    rw [Finset.prod_subtype ((Finset.univ.erase i).erase j) (p := fun k => k ≠ i ∧ k ≠ j)
      (fun k => by simp [Finset.mem_erase, and_comm])]
  have htr_flow : ∀ (s : ℝ) (νs : Fin n → (ball 3).states) (qs : Fin n → Question (ball 3)),
      ((cutSeparableSystem cut).joint qs).yes (Φ.flow s ((cutSeparableSystem cut).prod νs)) =
        ((((ballIsQubit.symm.pull (qs i)).effect ⊗ₖ (ballIsQubit.symm.pull (qs j)).effect) *
          (phase controlledPhase s * (bloch (νs i) ⊗ₖ bloch (νs j)) *
            (phase controlledPhase s)ᴴ)).trace).re *
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j), (qs k).yes (νs k) := by
    intro s νs qs
    change ((tensorMatrix fun k => (ballIsQubit.symm.pull (qs k)).effect) *
      (phase H s * tensorMatrix (fun k => bloch (νs k)) * (phase H s)ᴴ)).trace.re = _
    rw [hph_emb s, hemb_sub, htm_sub, htm_sub, Matrix.conjTranspose_submatrix, hsub_mul, hsub_mul,
      hsub_mul, hsub_tr, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.trace_kronecker, subprodMat_mul_cg, trace_subprod_fin]
    have hrest : ∏ k : rest, ((ballIsQubit.symm.pull (qs k.val)).effect * bloch (νs k.val)).trace =
        ((∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j),
          (qs k).yes (νs k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, Finset.prod_subtype
        (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j)
        (p := fun k : Fin n => k ≠ i ∧ k ≠ j) (fun k => by simp)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hnn := trace_mul_nonneg (ballIsQubit.symm.pull (qs k.val)).effect_isEffect.1
        (bloch_mem (ball_norm_le (νs k.val))).1
      have him := (Complex.nonneg_iff.1 hnn).2
      have hy := (ballIsQubit.symm.pull (qs k.val)).yes_eq_trace (ballIsQubit.toEquiv (νs k.val))
      have hy2 : (ballIsQubit.symm.pull (qs k.val)).yes (ballIsQubit.toEquiv (νs k.val)) =
          (qs k.val).yes (νs k.val) :=
        congrArg (qs k.val).yes (ballIsQubit.toEquiv.symm_apply_apply (νs k.val))
      rw [hy2] at hy
      exact Complex.ext hy.symm him.symm
    rw [hrest, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hmoves : (cutSeparableSystem cut).MovesOnlyPair i j Φ := fun s νs qs => by
    rw [htr_flow s νs qs, htr_flow s νs]
    have h1 : (if i = i ∨ i = j then qs i else Question.always (ball 3)) = qs i := by simp
    have h2 : (if j = i ∨ j = j then qs j else Question.always (ball 3)) = qs j := by simp
    have hrest1 : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j),
        (if k = i ∨ k = j then qs k else Question.always (ball 3)).yes (νs k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkne := (Finset.mem_filter.1 hk).2
        have hor : ¬(k = i ∨ k = j) := fun h => h.elim hkne.1 hkne.2
        rw [ite_eq_right hor]; rfl
    rw [h1, h2, hrest1, mul_one]
  let x0 : (ball 3).states := ⟨axis 0, mem_closedBall_zero_iff.2 (by simp)⟩
  let ωs : Fin n → (ball 3).states := fun _ => x0
  refine ⟨Φ, Real.pi / 2, ωs, hmoves, fun hunc => ?_⟩
  have hq := hunc (axisQuestion 2) (axisQuestion 0)
  have heval : ∀ (q r : Question (ball 3)),
      ((cutSeparableSystem cut).pairJoint i j q r).yes
          (Φ.flow (Real.pi / 2) ((cutSeparableSystem cut).prod ωs)) =
        (((ballIsQubit.symm.pull q).effect ⊗ₖ (ballIsQubit.symm.pull r).effect) *
          (controlledPhase * (bloch (axis 0) ⊗ₖ bloch (axis 0)) * controlledPhase)).trace.re := by
    intro q r
    change ((cutSeparableSystem cut).joint
      (fun k => if k = i then q else if k = j then r else Question.always (ball 3))).yes
      (Φ.flow (Real.pi / 2) ((cutSeparableSystem cut).prod ωs)) = _
    rw [htr_flow (Real.pi / 2) ωs]
    have hphase : phase controlledPhase (Real.pi / 2) * (bloch (ωs i) ⊗ₖ bloch (ωs j)) *
        (phase controlledPhase (Real.pi / 2))ᴴ =
        controlledPhase * (bloch (axis 0) ⊗ₖ bloch (axis 0)) * controlledPhase := by
      simp only [phase_quarter, conjTranspose_smul, controlledPhase_involution.hermitian,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp [ωs, x0]
    have hrest1 : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j),
        (if k = i then q else if k = j then r else Question.always (ball 3)).yes (ωs k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkne := (Finset.mem_filter.1 hk).2
        rw [ite_eq_right hkne.1, ite_eq_right hkne.2]; rfl
    simp only [ite_true, hij.symm, ite_false]
    rw [hphase, hrest1, mul_one]
  rw [heval, heval, heval, effect_axisQuestion_cg 2, effect_axisQuestion_cg 0,
    effect_always_ball_cg] at hq
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bloch,
    kroneckerMap_apply, diagonal_apply, Matrix.one_apply, controlledPhase] at hq
  norm_num at hq

theorem cutSeparableSystem_disconnected_counterexample {n : ℕ} (cut : Fin n → Bool)
    {i₀ j₀ : Fin n} (hcut : cut i₀ ≠ cut j₀) :
    (∀ i : Fin n, (cutSeparableSystem cut).TurnsPart i) ∧
      (∀ i j : Fin n, i ≠ j → cut i = cut j → (cutSeparableSystem cut).PairInteracts i j) ∧
      (∀ i j : Fin n, cut i ≠ cut j → ¬(cutSeparableSystem cut).PairInteracts i j) ∧
      ¬InteractionGraphConnected (cutSeparableSystem cut) ∧
      IsClosed (Set.range (cutSeparableSystem cut).table) ∧
      (∀ ε : Fin n → Bool,
        closure (Set.range (relabelY ε (cutSeparableSystem cut)).table) ≠ nQubitTables n) := by
  have hTurns : ∀ i : Fin n, (cutSeparableSystem cut).TurnsPart i :=
    cutSeparableSystem_turns_cg cut
  have hSame : ∀ i j : Fin n, i ≠ j → cut i = cut j → (cutSeparableSystem cut).PairInteracts i j :=
    fun _ _ hij hc => cutSeparableSystem_sameSide_interacts_cg cut hij hc
  have hCross : ∀ i j : Fin n, cut i ≠ cut j → ¬(cutSeparableSystem cut).PairInteracts i j := by
    intro i j hcij hInt
    have hij : i ≠ j := fun h => hcij (h ▸ rfl)
    obtain ⟨s, hs⟩ := exists_pair_signedGen_of_interacts (cutSeparableSystem cut) hij
      (hTurns i) (hTurns j) hInt
    let K : Set (NTable n) := closure (Set.range (cutSeparableSystem cut).table)
    have hK : NChanceTables n K := nChanceTables_of_read_cg (cutSeparableSystem cut)
    let S : Set (Table (Fin 3)) := closure (marginalPair_cg i j '' K)
    have hS : ChanceTables S := chanceTables_marginalPair_cg hK hij
    let corr2 : Table (Fin 3) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (some (0 : Fin 3), some (0 : Fin 3)) : Table (Fin 3) →L[ℝ] ℝ) +
      (if s then (-1 : ℝ) else 1) •
        (ContinuousLinearMap.proj (some (1 : Fin 3), some (1 : Fin 3)) : Table (Fin 3) →L[ℝ] ℝ) +
      (ContinuousLinearMap.proj (some (2 : Fin 3), some (2 : Fin 3)) : Table (Fin 3) →L[ℝ] ℝ)
    have hcorr2_apply : ∀ z : Table (Fin 3),
        corr2 z = z (some 0, some 0) + (if s then -1 else 1) * z (some 1, some 1) +
          z (some 2, some 2) := fun z => by
      cases s <;> simp [corr2]
    have hcorr2_ge : ∀ z ∈ S, -1 ≤ corr2 z := by
      have hcl : IsClosed {z : Table (Fin 3) | -1 ≤ corr2 z} :=
        isClosed_le continuous_const corr2.continuous
      refine closure_minimal ?_ hcl
      rintro _ ⟨w, hw, rfl⟩
      have hge := corrFunc_ge_neg_one_cutSeparable_cg cut hcij s hw
      have heq : corr2 (marginalPair_cg i j w) = corrFunc_cg i j s w := by
        rw [corrFunc_apply_cg, hcorr2_apply]
        simp [marginalPair_cg, pairIdx_cg]
      change -1 ≤ corr2 (marginalPair_cg i j w)
      rwa [heq]
    let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    let ψ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then c else if p = (1, 0) then -c else 0
    have hc2 : star c * c = ((1 / 2 : ℝ) : ℂ) := by
      simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hψ : star ψ ⬝ᵥ ψ = 1 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ψ, Pi.star_apply,
        Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_self, ite_true,
        ite_false, star_neg, neg_mul, mul_neg, neg_neg, hc2]
      norm_num
    have hsing_val : ∀ a : Fin 3,
        matrixTable (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (some a, some a) =
          -1 := fun a => by
      have hcre : c.re * c.re = (1 / 2 : ℝ) := by
        simp only [c, Complex.ofReal_re]
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hcim : c.im = 0 := by simp [c]
      simp only [matrixTable, pureState, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ψ,
        Pi.star_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_self,
        ite_true, ite_false, star_neg, mul_neg, neg_mul, neg_neg]
      fin_cases a <;> (simp [pauli, hcre, hcim]; norm_num)
    cases s
    · have hSU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
          Keeps S (unitaryGen H) := fun H hH =>
        keeps_marginalPair_cg hij (by simpa [signedPairGen] using hs H hH)
      have hmem := pureState_table_mem_of_keeps_unitaryGen hS hSU ψ hψ
      have hge := hcorr2_ge _ hmem
      rw [hcorr2_apply, hsing_val 0, hsing_val 1, hsing_val 2] at hge
      simp at hge
      norm_num at hge
    · have hST : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
          Keeps S (flipSecondYOp * unitaryGen H * flipSecondYOp) := fun H hH =>
        keeps_marginalPair_cg hij (by simpa [signedPairGen] using hs H hH)
      have hS' : ChanceTables (flipSecondY '' S) := chanceTables_flipSecondY_cg hS
      have hS'U : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
          Keeps (flipSecondY '' S) (unitaryGen H) := by
        intro H hH t
        let _ : NormedAlgebra ℚ (Table (Fin 3) →L[ℝ] Table (Fin 3)) :=
          NormedAlgebra.restrictScalars ℚ ℝ _
        let u : (Table (Fin 3) →L[ℝ] Table (Fin 3))ˣ :=
          ⟨flipSecondYOp, flipSecondYOp, flipSecondYOp_mul_self_cg, flipSecondYOp_mul_self_cg⟩
        rintro _ ⟨w, hw, rfl⟩
        have hconj : flipSecondYOp * (flipSecondYOp * unitaryGen H * flipSecondYOp) *
            flipSecondYOp = unitaryGen H := by
          calc flipSecondYOp * (flipSecondYOp * unitaryGen H * flipSecondYOp) * flipSecondYOp
              = (flipSecondYOp * flipSecondYOp) * unitaryGen H *
                  (flipSecondYOp * flipSecondYOp) := by simp only [mul_assoc]
            _ = unitaryGen H := by rw [flipSecondYOp_mul_self_cg, one_mul, mul_one]
        have e : t • unitaryGen H =
            u * (t • (flipSecondYOp * unitaryGen H * flipSecondYOp)) * ↑u⁻¹ := by
          conv_lhs => rw [← hconj]
          simp [u, mul_assoc]
        rw [e, exp_units_conj]
        refine ⟨exp (t • (flipSecondYOp * unitaryGen H * flipSecondYOp)) w, hST H hH t w hw, ?_⟩
        symm
        change flipSecondY (exp (t • (flipSecondYOp * unitaryGen H * flipSecondYOp))
          (flipSecondY (flipSecondY w))) = _
        have hinv : flipSecondY (flipSecondY w) = w := by
          funext p; simp only [flipSecondY]; split_ifs <;> simp
        rw [hinv]
      rcases pureState_table_mem_of_keeps_unitaryGen hS' hS'U ψ hψ with ⟨z, hzS, hz_eq⟩
      have hz : z = flipSecondY
          (matrixTable (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
        have hinv : ∀ u : Table (Fin 3), flipSecondY (flipSecondY u) = u := fun u => by
          funext p; simp only [flipSecondY]; split_ifs <;> simp
        rw [← hz_eq, hinv]
      have hge := hcorr2_ge z hzS
      rw [hz, hcorr2_apply] at hge
      simp only [↓reduceIte, flipSecondY, Option.some.injEq, Fin.isValue, zero_ne_one,
        hsing_val 0, hsing_val 1, hsing_val 2] at hge
      norm_num at hge
  have hNotConn : ¬InteractionGraphConnected (cutSeparableSystem cut) := by
    intro hConn
    have hpres : ∀ {a b : Fin n},
        Relation.ReflTransGen
          (fun u v => InteractingEdge (cutSeparableSystem cut) u v ∨
            InteractingEdge (cutSeparableSystem cut) v u) a b →
        cut a = cut b := by
      intro a b hwalk
      induction hwalk with
      | refl => rfl
      | tail _ huv ih =>
        rw [ih]
        by_contra hne
        rcases huv with h1 | h2
        · exact hCross _ _ hne h1.2
        · exact hCross _ _ (Ne.symm hne) h2.2
    exact hcut (hpres (hConn i₀ j₀))
  have hClosed : IsClosed (Set.range (cutSeparableSystem cut).table) := by
    have heq : Set.range (cutSeparableSystem cut).table =
        nTableMatrix ⁻¹' (cutSeparableQuantum cut).states := by
      ext w
      constructor
      · rintro ⟨ρ, rfl⟩
        rw [Set.mem_preimage, cutSeparableSystem_table_eq_cg,
          nTableMatrix_nMatrixTable (cutSeparableQuantum_subset_quantum cut ρ.property).1.1]
        exact ρ.property
      · intro hw
        exact ⟨⟨nTableMatrix w, hw⟩, by
          rw [cutSeparableSystem_table_eq_cg, nMatrixTable_nTableMatrix]⟩
    rw [heq]
    have hcont : Continuous (nTableMatrix (n := n)) := by
      unfold nTableMatrix
      have hsum : Continuous (fun w : NTable n =>
          ∑ α : Fin n → Option (Fin 3), ((w α : ℂ) • pauliProd α)) :=
        continuous_finsetSum Finset.univ fun α _ =>
          (Complex.continuous_ofReal.comp (continuous_apply α)).smul continuous_const
      exact hsum.const_smul ((1 / (2 ^ n : ℝ) : ℝ) : ℂ)
    exact (isClosed_closure : IsClosed (cutSeparableQuantum cut).states).preimage hcont
  have hNe : ∀ ε : Fin n → Bool,
      closure (Set.range (relabelY ε (cutSeparableSystem cut)).table) ≠ nQubitTables n := by
    intro ε heq
    have hij : i₀ ≠ j₀ := fun h => hcut (h ▸ rfl)
    have hsing_mem : nMatrixTable (singletMat_cg i₀ j₀) ∈
        closure (Set.range (relabelY ε (cutSeparableSystem cut)).table) := by
      rw [heq]
      exact ⟨singletMat_cg i₀ j₀, singletMat_mem_cg hij, rfl⟩
    have hcl_eq : closure (Set.range (relabelY ε (cutSeparableSystem cut)).table) =
        flipYAtCLM_cg ε ⁻¹' closure (Set.range (cutSeparableSystem cut).table) := by
      have hrange : Set.range (relabelY ε (cutSeparableSystem cut)).table =
          flipYAt ε '' Set.range (cutSeparableSystem cut).table := by
        ext w
        simp only [Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨ρ, rfl⟩
          exact ⟨(cutSeparableSystem cut).table ρ, ⟨ρ, rfl⟩, (relabelY_table ε _ ρ).symm⟩
        · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
          exact ⟨ρ, relabelY_table ε _ ρ⟩
      have hpre_cl :
          IsClosed (flipYAtCLM_cg ε ⁻¹' closure (Set.range (cutSeparableSystem cut).table)) :=
        isClosed_closure.preimage (flipYAtCLM_cg ε).continuous
      rw [hrange]
      refine Set.Subset.antisymm (closure_minimal ?_ hpre_cl) ?_
      · rintro _ ⟨w, hw, rfl⟩
        rw [Set.mem_preimage]
        change flipYAt ε (flipYAt ε w) ∈ closure (Set.range (cutSeparableSystem cut).table)
        rw [flipYAt_involutive_cg]
        exact subset_closure hw
      · intro w hw
        have hmaps : Set.MapsTo (flipYAtCLM_cg ε) (Set.range (cutSeparableSystem cut).table)
            (flipYAt ε '' Set.range (cutSeparableSystem cut).table) := fun z hz => ⟨z, hz, rfl⟩
        have h := hmaps.closure (flipYAtCLM_cg ε).continuous hw
        simpa [flipYAtCLM_cg, flipYAt_involutive_cg] using h
    rw [hcl_eq, Set.mem_preimage] at hsing_mem
    have hge := corrFunc_ge_neg_one_cutSeparable_cg cut hcut (xor (ε i₀) (ε j₀)) hsing_mem
    have heq3 := corrFunc_flipYAt_singletMat_cg hij ε
    change -1 ≤ corrFunc_cg i₀ j₀ (xor (ε i₀) (ε j₀))
      (flipYAt ε (nMatrixTable (singletMat_cg i₀ j₀))) at hge
    linarith
  exact ⟨hTurns, hSame, hCross, hNotConn, hClosed, hNe⟩

theorem threePart_singleEdge_disconnected_counterexample :
    let cut : Fin 3 → Bool := ![false, false, true]
    let R := cutSeparableSystem cut
    (∀ i : Fin 3, R.TurnsPart i) ∧
      R.PairInteracts 0 1 ∧
      ¬R.PairInteracts 0 2 ∧
      ¬R.PairInteracts 1 2 ∧
      ¬InteractionGraphConnected R ∧
      IsClosed (Set.range R.table) ∧
      (∃ ρ : (cutSeparableQuantum cut).states, R.table ρ ∉ (nSeparable 3).states) ∧
      (∀ ε : Fin 3 → Bool,
        closure (Set.range (relabelY ε R).table) ≠ nQubitTables 3) := by
  dsimp only
  let cut : Fin 3 → Bool := ![false, false, true]
  have hmain := cutSeparableSystem_disconnected_counterexample cut
    (i₀ := (0 : Fin 3)) (j₀ := (2 : Fin 3)) (by decide)
  have hent : ∃ ρ : (cutSeparableQuantum cut).states,
      (cutSeparableSystem cut).table ρ ∉ (nSeparable 3).states := by
    let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    have hc2 : c * star c = ((1 / 2 : ℝ) : ℂ) := by
      simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    let s0 : {i : Fin 3 // cut i = false} := ⟨0, by decide⟩
    let s1 : {i : Fin 3 // cut i = false} := ⟨1, by decide⟩
    let f01 : {i : Fin 3 // cut i = false} → Fin 2 := fun i => if i = s1 then 1 else 0
    let f10 : {i : Fin 3 // cut i = false} → Fin 2 := fun i => if i = s0 then 1 else 0
    have hfne : f01 ≠ f10 := fun h => by
      have := congrFun h s0; simp [f01, f10, s0, s1] at this
    let ψ0 : ({i : Fin 3 // cut i = false} → Fin 2) → ℂ :=
      fun x => if x = f01 then c else if x = f10 then -c else 0
    let M₀ : Matrix ({i : Fin 3 // cut i = false} → Fin 2)
        ({i : Fin 3 // cut i = false} → Fin 2) ℂ := Matrix.vecMulVec ψ0 (star ψ0)
    have hM₀ : M₀ ∈ (quantum ({i : Fin 3 // cut i = false} → Fin 2)).states := by
      refine ⟨Matrix.PosSemidef.outer_self_conj ψ0, ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, M₀, Matrix.vecMulVec_apply, Pi.star_apply]
      have hterm : ∀ x : {i : Fin 3 // cut i = false} → Fin 2, ψ0 x * star (ψ0 x) =
          (if x = f01 then ((1 / 2 : ℝ) : ℂ) else 0) +
            (if x = f10 then ((1 / 2 : ℝ) : ℂ) else 0) := fun x => by
        by_cases h1 : x = f01
        · subst h1; simp only [ψ0, hfne, ite_true, ite_false, add_zero]; exact hc2
        · by_cases h2 : x = f10
          · subst h2
            simp only [ψ0, h1, ite_true, ite_false, zero_add, star_neg, mul_neg, neg_mul, neg_neg]
            exact hc2
          · simp [ψ0, h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      push_cast
      norm_num
    let M₁ : Matrix ({i : Fin 3 // cut i = true} → Fin 2)
        ({i : Fin 3 // cut i = true} → Fin 2) ℂ :=
      subprodMat fun _ => bloch (axis 2)
    have hM₁ : M₁ ∈ (quantum ({i : Fin 3 // cut i = true} → Fin 2)).states := by
      refine ⟨posSemidef_subprod_fin _ fun _ => (bloch_mem (by simp)).1, ?_⟩
      rw [trace_subprod_fin]
      exact Finset.prod_eq_one fun _ _ => (bloch_mem (by simp)).2
    have hsplit_eq : splitMatrix cut M₀ M₁ = singletMat_cg (0 : Fin 3) (1 : Fin 3) := by
      have hbl2 : ∀ a b : Fin 2, bloch (axis 2) a b = if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
        intro a b; fin_cases a <;> fin_cases b <;> (apply Complex.ext <;> simp [bloch, axis])
      ext x y
      simp only [splitMatrix, M₀, M₁, subprodMat, Matrix.vecMulVec_apply, Pi.star_apply,
        singletMat_cg]
      have hprod1 : (∏ i : {i : Fin 3 // cut i = true}, bloch (axis 2) (x i.val) (y i.val)) =
          if x 2 = 0 ∧ y 2 = 0 then (1 : ℂ) else 0 := by
        rw [Finset.prod_eq_single (⟨2, by decide⟩ : {i : Fin 3 // cut i = true})]
        · exact hbl2 (x 2) (y 2)
        · intro i _ hi
          exfalso; apply hi
          have hv : i.val = 2 := by
            rcases i with ⟨v, hv⟩
            match v with
            | ⟨0, _⟩ => exact absurd hv (by simp [cut])
            | ⟨1, _⟩ => exact absurd hv (by simp [cut])
            | ⟨2, _⟩ => rfl
          exact Subtype.ext hv
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod1]
      have hx01 : (fun i : {i : Fin 3 // cut i = false} => x i.val) = f01 ↔
          x 0 = 0 ∧ x 1 = 1 := by
        constructor
        · intro h
          exact ⟨by simpa [f01, s0, s1] using congrFun h s0,
            by simpa [f01, s1] using congrFun h s1⟩
        · rintro ⟨h0, h1⟩
          funext i
          have hv : i.val = 0 ∨ i.val = 1 := by
            rcases i with ⟨v, hv⟩
            match v with
            | ⟨0, _⟩ => exact Or.inl rfl
            | ⟨1, _⟩ => exact Or.inr rfl
            | ⟨2, _⟩ => exact absurd hv (by simp [cut])
          rcases hv with h0' | h1'
          · have hi : i = s0 := Subtype.ext h0'
            subst hi; simp [f01, s0, s1, h0]
          · have hi : i = s1 := Subtype.ext h1'
            subst hi; simp [f01, s1, h1]
      have hx10 : (fun i : {i : Fin 3 // cut i = false} => x i.val) = f10 ↔
          x 0 = 1 ∧ x 1 = 0 := by
        constructor
        · intro h
          exact ⟨by simpa [f10, s0] using congrFun h s0,
            by simpa [f10, s0, s1] using congrFun h s1⟩
        · rintro ⟨h0, h1⟩
          funext i
          have hv : i.val = 0 ∨ i.val = 1 := by
            rcases i with ⟨v, hv⟩
            match v with
            | ⟨0, _⟩ => exact Or.inl rfl
            | ⟨1, _⟩ => exact Or.inr rfl
            | ⟨2, _⟩ => exact absurd hv (by simp [cut])
          rcases hv with h0' | h1'
          · have hi : i = s0 := Subtype.ext h0'
            subst hi; simp [f10, s0, h0]
          · have hi : i = s1 := Subtype.ext h1'
            subst hi; simp [f10, s0, s1, h1]
      have hy01 : (fun i : {i : Fin 3 // cut i = false} => y i.val) = f01 ↔
          y 0 = 0 ∧ y 1 = 1 := by
        constructor
        · intro h
          exact ⟨by simpa [f01, s0, s1] using congrFun h s0,
            by simpa [f01, s1] using congrFun h s1⟩
        · rintro ⟨h0, h1⟩
          funext i
          have hv : i.val = 0 ∨ i.val = 1 := by
            rcases i with ⟨v, hv⟩
            match v with
            | ⟨0, _⟩ => exact Or.inl rfl
            | ⟨1, _⟩ => exact Or.inr rfl
            | ⟨2, _⟩ => exact absurd hv (by simp [cut])
          rcases hv with h0' | h1'
          · have hi : i = s0 := Subtype.ext h0'
            subst hi; simp [f01, s0, s1, h0]
          · have hi : i = s1 := Subtype.ext h1'
            subst hi; simp [f01, s1, h1]
      have hy10 : (fun i : {i : Fin 3 // cut i = false} => y i.val) = f10 ↔
          y 0 = 1 ∧ y 1 = 0 := by
        constructor
        · intro h
          exact ⟨by simpa [f10, s0] using congrFun h s0,
            by simpa [f10, s0, s1] using congrFun h s1⟩
        · rintro ⟨h0, h1⟩
          funext i
          have hv : i.val = 0 ∨ i.val = 1 := by
            rcases i with ⟨v, hv⟩
            match v with
            | ⟨0, _⟩ => exact Or.inl rfl
            | ⟨1, _⟩ => exact Or.inr rfl
            | ⟨2, _⟩ => exact absurd hv (by simp [cut])
          rcases hv with h0' | h1'
          · have hi : i = s0 := Subtype.ext h0'
            subst hi; simp [f10, s0, h0]
          · have hi : i = s1 := Subtype.ext h1'
            subst hi; simp [f10, s0, s1, h1]
      have hxe01 : x = Function.update (fun _ : Fin 3 => (0 : Fin 2)) 1 1 ↔
          x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 := by
        constructor
        · intro h; subst h; simp
        · rintro ⟨h0, h1, h2⟩; funext k; fin_cases k <;> simp [h0, h1, h2]
      have hxe10 : x = Function.update (fun _ : Fin 3 => (0 : Fin 2)) 0 1 ↔
          x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 := by
        constructor
        · intro h; subst h; simp
        · rintro ⟨h0, h1, h2⟩; funext k; fin_cases k <;> simp [h0, h1, h2]
      have hye01 : y = Function.update (fun _ : Fin 3 => (0 : Fin 2)) 1 1 ↔
          y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0 := by
        constructor
        · intro h; subst h; simp
        · rintro ⟨h0, h1, h2⟩; funext k; fin_cases k <;> simp [h0, h1, h2]
      have hye10 : y = Function.update (fun _ : Fin 3 => (0 : Fin 2)) 0 1 ↔
          y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0 := by
        constructor
        · intro h; subst h; simp
        · rintro ⟨h0, h1, h2⟩; funext k; fin_cases k <;> simp [h0, h1, h2]
      simp only [ψ0, singletPsi_cg, hx01, hx10, hy01, hy10, hxe01, hxe10, hye01, hye10]
      rcases Fin.exists_fin_two.1 ⟨x 0, rfl⟩ with hx0 | hx0 <;>
        rcases Fin.exists_fin_two.1 ⟨x 1, rfl⟩ with hx1 | hx1 <;>
        rcases Fin.exists_fin_two.1 ⟨x 2, rfl⟩ with hx2 | hx2 <;>
        rcases Fin.exists_fin_two.1 ⟨y 0, rfl⟩ with hy0 | hy0 <;>
        rcases Fin.exists_fin_two.1 ⟨y 1, rfl⟩ with hy1 | hy1 <;>
        rcases Fin.exists_fin_two.1 ⟨y 2, rfl⟩ with hy2 | hy2 <;>
        simp [hx0, hx1, hx2, hy0, hy1, hy2, c]
    let ρ : (cutSeparableQuantum cut).states :=
      ⟨splitMatrix cut M₀ M₁, subset_closure (subset_convexHull ℝ _ ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, rfl⟩)⟩
    refine ⟨ρ, fun hmem => ?_⟩
    have hsep_ge : ∀ w ∈ (nSeparable 3).states, -1 ≤ corrFunc_cg (0 : Fin 3) (1 : Fin 3) false w := by
      intro w hw
      refine convexHull_min (t := {u : NTable 3 | -1 ≤ corrFunc_cg (0 : Fin 3) (1 : Fin 3) false u})
        ?_ (convex_halfSpace_ge (corrFunc_cg (0 : Fin 3) (1 : Fin 3) false).toLinearMap.isLinear (-1))
        hw
      rintro _ ⟨ωs, rfl⟩
      have hcoord : ∀ a : Fin 3,
          tensN (fun k => stateRow (ωs k)) (pairIdx_cg (0 : Fin 3) (1 : Fin 3) a) =
            (ωs 0 : E 3) a * (ωs 1 : E 3) a := fun a => by
        simp [tensN, Fin.prod_univ_three, pairIdx_cg, stateRow, one, hat]
      change -1 ≤ corrFunc_cg (0 : Fin 3) (1 : Fin 3) false (tensN fun k => stateRow (ωs k))
      rw [corrFunc_apply_cg, hcoord 0, hcoord 1, hcoord 2]
      have hinner : (ωs 0 : E 3) 0 * (ωs 1 : E 3) 0 + 1 * ((ωs 0 : E 3) 1 * (ωs 1 : E 3) 1) +
          (ωs 0 : E 3) 2 * (ωs 1 : E 3) 2 = inner ℝ (ωs 0 : E 3) (ωs 1 : E 3) := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hinner]
      have hcs := abs_real_inner_le_norm (ωs 0 : E 3) (ωs 1 : E 3)
      have hmul : ‖(ωs 0 : E 3)‖ * ‖(ωs 1 : E 3)‖ ≤ 1 := by
        nlinarith [ball_norm_le (ωs 0), ball_norm_le (ωs 1),
          norm_nonneg (ωs 0 : E 3), norm_nonneg (ωs 1 : E 3)]
      linarith [(abs_le.1 hcs).1]
    have hge := hsep_ge _ hmem
    have htab : (cutSeparableSystem cut).table ρ =
        flipYAt (fun _ : Fin 3 => false) (nMatrixTable (singletMat_cg (0 : Fin 3) (1 : Fin 3))) := by
      rw [cutSeparableSystem_table_eq_cg]
      change nMatrixTable (splitMatrix cut M₀ M₁) = _
      rw [hsplit_eq]
      funext α; simp [flipYAt]
    rw [htab] at hge
    have heq3 := corrFunc_flipYAt_singletMat_cg (i := (0 : Fin 3)) (j := (1 : Fin 3))
      (by decide) (fun _ => false)
    simp only [Bool.xor_self] at heq3
    linarith
  exact ⟨hmain.1, hmain.2.1 0 1 (by decide) (by decide),
    hmain.2.2.1 0 2 (by decide), hmain.2.2.1 1 2 (by decide),
    hmain.2.2.2.1, hmain.2.2.2.2.1, hent, hmain.2.2.2.2.2⟩

end WitnessesAndDisconnectedCounterexample

assert_no_sorry interactingEdge_symm
assert_pure_kernel interactingEdge_symm
assert_statement_coupled interactingEdge_symm
  [InteractingEdge, ReadByNParts.PairInteracts]

assert_no_sorry pathEdge_connected
assert_pure_kernel pathEdge_connected

assert_no_sorry interactionGraphConnected_of_edge_graph
assert_pure_kernel interactionGraphConnected_of_edge_graph
assert_statement_coupled interactionGraphConnected_of_edge_graph
  [InteractionGraphConnected, UndirectedConnected, ReadByNParts.PairInteracts]

assert_no_sorry interactionGraphConnected_of_path
assert_pure_kernel interactionGraphConnected_of_path
assert_statement_coupled interactionGraphConnected_of_path
  [InteractionGraphConnected, ReadByNParts.PairInteracts]

assert_no_sorry hasSignedPairGen_symm
assert_pure_kernel hasSignedPairGen_symm
assert_statement_coupled hasSignedPairGen_symm
  [HasSignedPairGen, Keeps, liftPair, signedPairGen]

assert_no_sorry hasSignedPairGen_unique
assert_pure_kernel hasSignedPairGen_unique
assert_statement_coupled hasSignedPairGen_unique
  [NChanceTables, HasSignedPairGen, Keeps, liftPair, signedPairGen]

assert_no_sorry hasSignedPairGen_trans
assert_pure_kernel hasSignedPairGen_trans
assert_statement_coupled hasSignedPairGen_trans
  [HasSignedPairGen, Keeps, liftPair, signedPairGen]

assert_no_sorry hasSignedPairGen_walk
assert_pure_kernel hasSignedPairGen_walk
assert_statement_coupled hasSignedPairGen_walk
  [NChanceTables, HasSignedPairGen, boolXorFin]

assert_no_sorry no_odd_transposed_cycle
assert_pure_kernel no_odd_transposed_cycle
assert_statement_coupled no_odd_transposed_cycle
  [NChanceTables, HasSignedPairGen, boolXorFin]

assert_no_sorry exists_sign_relabel_of_connected_signed_graph
assert_pure_kernel exists_sign_relabel_of_connected_signed_graph
assert_statement_coupled exists_sign_relabel_of_connected_signed_graph
  [NChanceTables, UndirectedConnected, HasSignedPairGen, flipYAt, Keeps, liftPair, unitaryGen]

assert_no_sorry closure_ntable_eq_relabeled_nQubitTables_of_connected
assert_pure_kernel closure_ntable_eq_relabeled_nQubitTables_of_connected
assert_statement_coupled closure_ntable_eq_relabeled_nQubitTables_of_connected
  [ReadByNParts, ball, ReadByNParts.TurnsPart, InteractionGraphConnected,
    relabelY, ReadByNParts.table, nQubitTables]

assert_no_sorry closure_ntable_eq_relabeled_nQubitTables_of_edge_graph
assert_pure_kernel closure_ntable_eq_relabeled_nQubitTables_of_edge_graph
assert_statement_coupled closure_ntable_eq_relabeled_nQubitTables_of_edge_graph
  [ReadByNParts, ball, ReadByNParts.TurnsPart, UndirectedConnected, ReadByNParts.PairInteracts,
    relabelY, ReadByNParts.table, nQubitTables]

assert_no_sorry closure_ntable_eq_relabeled_nQubitTables_of_path
assert_pure_kernel closure_ntable_eq_relabeled_nQubitTables_of_path
assert_statement_coupled closure_ntable_eq_relabeled_nQubitTables_of_path
  [ReadByNParts, ball, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    relabelY, ReadByNParts.table, nQubitTables]

assert_no_sorry range_ntable_and_sameStates_of_connected_isClosed
assert_pure_kernel range_ntable_and_sameStates_of_connected_isClosed
assert_statement_coupled range_ntable_and_sameStates_of_connected_isClosed
  [ReadByNParts, ball, ReadByNParts.TurnsPart, InteractionGraphConnected,
    relabelY, ReadByNParts.table, nQubitTables, SameStates, quantum]

assert_no_sorry many_qubits_mState_equiv_of_connected_isClosed
assert_pure_kernel many_qubits_mState_equiv_of_connected_isClosed
assert_statement_coupled many_qubits_mState_equiv_of_connected_isClosed
  [ReadByNParts, ball, ReadByNParts.TurnsPart, InteractionGraphConnected,
    ReadByNParts.table, MState, QuantumEffect, nMStateMix, mStateEquivQuantumStates,
    ballIsQubit, reflectY]

assert_no_sorry pairInteracts_all_of_partPermutationSymmetry_and_one
assert_pure_kernel pairInteracts_all_of_partPermutationSymmetry_and_one
assert_statement_coupled pairInteracts_all_of_partPermutationSymmetry_and_one
  [ReadByNParts, PartPermutationSymmetry, ReadByNParts.PairInteracts]

assert_no_sorry closure_ntable_eq_relabeled_nQubitTables_of_permutation_and_one
assert_pure_kernel closure_ntable_eq_relabeled_nQubitTables_of_permutation_and_one
assert_statement_coupled closure_ntable_eq_relabeled_nQubitTables_of_permutation_and_one
  [ReadByNParts, ball, ReadByNParts.TurnsPart, PartPermutationSymmetry, ReadByNParts.PairInteracts,
    relabelY, ReadByNParts.table, nQubitTables]

assert_no_sorry nQubitSystem_path_witness
assert_pure_kernel nQubitSystem_path_witness
assert_statement_coupled nQubitSystem_path_witness
  [nQubitSystem, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    InteractionGraphConnected, PartPermutationSymmetry, ReadByNParts.table, nQubitTables]

assert_no_sorry relabeledThreeQubitSystem_connected_without_partPermutationSymmetry
assert_pure_kernel relabeledThreeQubitSystem_connected_without_partPermutationSymmetry
assert_statement_coupled relabeledThreeQubitSystem_connected_without_partPermutationSymmetry
  [relabeledThreeQubitSystem, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    InteractionGraphConnected, PartPermutationSymmetry, ReadByNParts.table]

assert_no_sorry cutSeparableSystem_disconnected_counterexample
assert_pure_kernel cutSeparableSystem_disconnected_counterexample
assert_statement_coupled cutSeparableSystem_disconnected_counterexample
  [cutSeparableSystem, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    InteractionGraphConnected, relabelY, ReadByNParts.table, nQubitTables]

assert_no_sorry threePart_singleEdge_disconnected_counterexample
assert_pure_kernel threePart_singleEdge_disconnected_counterexample
assert_statement_coupled threePart_singleEdge_disconnected_counterexample
  [cutSeparableSystem, cutSeparableQuantum, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    InteractionGraphConnected, ReadByNParts.table, nSeparable, relabelY, nQubitTables]

end PhysProof.ItFromBit
