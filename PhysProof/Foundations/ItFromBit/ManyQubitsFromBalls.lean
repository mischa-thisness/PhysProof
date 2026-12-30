import PhysProof.Foundations.ItFromBit.TwoInteractingBallsAreQubits
import PhysProof.Foundations.ItFromBit.BlochBallQuantumEquiv
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Many interacting balls are many qubits — n 3-balls read by parts with local turns and pairwise interactions match n-qubit density matrices (closure; exact if closed) and MState; qubits only, affine questions assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Kronecker

section ReadByNPartsSection

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ReadByNParts (n : ℕ) {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] (S : StateSpace V) (P : StateSpace U) where
  joint : (Fin n → Question S) → Question P
  prod : (Fin n → S.states) → P.states
  joint_prod : ∀ qs ωs, (joint qs).yes (prod ωs) = ∏ i : Fin n, (qs i).yes (ωs i)
  joint_always : ∀ ρ, (joint (fun _ => Question.always S)).yes ρ = 1
  part_given : ∀ (ρ : P.states) (i : Fin n) (qs : Fin n → Question S),
    ∃ (c : ℝ) (ω : S.states), ∀ q : Question S,
      (joint (Function.update qs i q)).yes ρ = c * q.yes ω
  parts_suffice : ∀ ρ ρ', (∀ qs, (joint qs).yes ρ = (joint qs).yes ρ') → ρ = ρ'

namespace ReadByNParts

variable {n : ℕ} {V V' U U' : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  {S : StateSpace V} {S' : StateSpace V'} {P : StateSpace U} {P' : StateSpace U'}

def MovesPart (R : ReadByNParts n S P) (i : Fin n) (φ : Motion S) (Φ : Motion P) : Prop :=
  ∀ t ρ qs, (R.joint qs).yes (Φ.flow t ρ) =
    (R.joint (Function.update qs i (φ.pull t (qs i)))).yes ρ

def TurnsPart (R : ReadByNParts n S P) (i : Fin n) : Prop :=
  ∀ ω ω', S.Pure ω → S.Pure ω' →
    ∃ φ Φ t, φ.flow t ω = ω' ∧ R.MovesPart i φ Φ

def pairJoint (R : ReadByNParts n S P) (i j : Fin n) (q r : Question S) : Question P :=
  R.joint (fun k => if k = i then q else if k = j then r else Question.always S)

def PairUncorrelated (R : ReadByNParts n S P) (i j : Fin n) (ρ : P.states) : Prop :=
  ∀ q r, (R.pairJoint i j q r).yes ρ =
    (R.pairJoint i j q (Question.always S)).yes ρ *
      (R.pairJoint i j (Question.always S) r).yes ρ

def MovesOnlyPair (R : ReadByNParts n S P) (i j : Fin n) (Φ : Motion P) : Prop :=
  ∀ t (ωs : Fin n → S.states) (qs : Fin n → Question S),
    (R.joint qs).yes (Φ.flow t (R.prod ωs)) =
      (R.joint (fun k => if k = i ∨ k = j then qs k else Question.always S)).yes
        (Φ.flow t (R.prod ωs)) *
      ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), (qs k).yes (ωs k)

def PairInteracts (R : ReadByNParts n S P) (i j : Fin n) : Prop :=
  ∃ (Φ : Motion P) (t : ℝ) (ωs : Fin n → S.states),
    R.MovesOnlyPair i j Φ ∧ ¬R.PairUncorrelated i j (Φ.flow t (R.prod ωs))

def parts (R : ReadByNParts n S P) (e : Fin n → SameStates S S') : ReadByNParts n S' P where
  joint qs := R.joint (fun i => (e i).pull (qs i))
  prod ωs := R.prod (fun i => (e i).toEquiv.symm (ωs i))
  joint_prod qs ωs := by
    rw [R.joint_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (qs i).yes ((e i).toEquiv ((e i).toEquiv.symm (ωs i))) = (qs i).yes (ωs i)
    rw [Equiv.apply_symm_apply]
  joint_always ρ := by
    have hfun : (fun i : Fin n => (e i).pull (Question.always S')) =
        fun _ => Question.always S := funext fun i => Question.ext (funext fun _ => rfl)
    rw [hfun]
    exact R.joint_always ρ
  part_given ρ i qs := by
    obtain ⟨c, ω, h⟩ := R.part_given ρ i (fun k => (e k).pull (qs k))
    refine ⟨c, (e i).toEquiv ω, fun q => ?_⟩
    have hupd : (fun k => (e k).pull (Function.update qs i q k)) =
        Function.update (fun k => (e k).pull (qs k)) i ((e i).pull q) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [hupd, h ((e i).pull q)]
    rfl
  parts_suffice ρ ρ' h := R.parts_suffice ρ ρ' fun qs => by
    have h1 := h (fun i => (e i).symm.pull (qs i))
    have hback : (fun i : Fin n => (e i).pull ((e i).symm.pull (qs i))) = qs := funext fun i =>
      Question.ext (funext fun ω => congrArg (qs i).yes ((e i).toEquiv.symm_apply_apply ω))
    rwa [hback] at h1

def transport (R : ReadByNParts n S P) (e : SameStates P P') : ReadByNParts n S P' where
  joint qs := e.symm.pull (R.joint qs)
  prod ωs := e.toEquiv (R.prod ωs)
  joint_prod qs ωs := by
    change (R.joint qs).yes (e.toEquiv.symm (e.toEquiv (R.prod ωs))) = _
    rw [Equiv.symm_apply_apply, R.joint_prod]
  joint_always ρ := R.joint_always (e.toEquiv.symm ρ)
  part_given ρ i qs := R.part_given (e.toEquiv.symm ρ) i qs
  parts_suffice ρ ρ' h := e.toEquiv.symm.injective (R.parts_suffice _ _ h)

end ReadByNParts

noncomputable def relabelY {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (ε : Fin n → Bool) (R : ReadByNParts n (ball 3) P) :
    ReadByNParts n (ball 3) P :=
  R.parts (fun i => if ε i then reflectY else idSameStates (ball 3))

end ReadByNPartsSection

section NQubitTables

abbrev NTable (n : ℕ) : Type := (Fin n → Option (Fin 3)) → ℝ

def choiceCoeff (o : Option (Fin 3)) (b : Bool) : ℝ :=
  match o, b with
  | none, false => 1
  | none, true => 0
  | some _, false => -1
  | some _, true => 2

noncomputable def choiceQ (o : Option (Fin 3)) (b : Bool) : Question (ball 3) :=
  match o, b with
  | none, _ => Question.always (ball 3)
  | some _, false => Question.always (ball 3)
  | some k, true => axisQuestion k

noncomputable def ReadByNParts.table {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ρ : P.states) : NTable n :=
  fun α => ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) *
    (R.joint (fun i => choiceQ (α i) (b i))).yes ρ

noncomputable def pauliProd {n : ℕ} (α : Fin n → Option (Fin 3)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => ∏ i : Fin n, pauli (α i) (x i) (y i)

noncomputable def nMatrixTable {n : ℕ} (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : NTable n :=
  fun α => (pauliProd α * M).trace.re

noncomputable def nTableMatrix {n : ℕ} (w : NTable n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) • ∑ α : Fin n → Option (Fin 3), (w α : ℂ) • pauliProd α

def partialTransposeAt {n : ℕ} (ε : Fin n → Bool)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => M (fun i => if ε i then y i else x i) (fun i => if ε i then x i else y i)

def flipYAt {n : ℕ} (ε : Fin n → Bool) (w : NTable n) : NTable n :=
  fun α => (∏ i : Fin n, if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) * w α

noncomputable def nQubitTables (n : ℕ) : Set (NTable n) :=
  nMatrixTable '' (quantum (Fin n → Fin 2)).states

def tensN {n : ℕ} (ζ : Fin n → Row (Fin 3)) : NTable n :=
  fun α => ∏ i : Fin n, ζ i (α i)

noncomputable def evN {n : ℕ} (ξ : Fin n → Row (Fin 3)) : NTable n →L[ℝ] ℝ :=
  ∑ α : Fin n → Option (Fin 3), (∏ i : Fin n, ξ i (α i)) •
    (ContinuousLinearMap.proj α : NTable n →L[ℝ] ℝ)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure NChanceTables (n : ℕ) (K : Set (NTable n)) : Prop where
  closed : IsClosed K
  product_mem : ∀ x : Fin n → E 3, (∀ i, ‖x i‖ ≤ 1) → tensN (fun i => one + hat (x i)) ∈ K
  total : ∀ w ∈ K, evN (fun _ => one) w = 1
  chance : ∀ w ∈ K, ∀ u : Fin n → E 3, (∀ i, ‖u i‖ = 1) →
    0 ≤ evN (fun i => one + hat (u i)) w

def slicePair {n : ℕ} (i j : Fin n) (α : Fin n → Option (Fin 3)) (w : NTable n) :
    Table (Fin 3) :=
  fun p => w (Function.update (Function.update α i p.1) j p.2)

noncomputable def liftPair {n : ℕ} (i j : Fin n) (A : Table (Fin 3) →L[ℝ] Table (Fin 3)) :
    NTable n →L[ℝ] NTable n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w α => A (slicePair i j α w) (α i, α j)
      map_add' := fun w₁ w₂ => funext fun α => by
        have hs : slicePair i j α (w₁ + w₂) = slicePair i j α w₁ + slicePair i j α w₂ := rfl
        rw [hs, map_add]
        rfl
      map_smul' := fun c w => funext fun α => by
        have hs : slicePair i j α (c • w) = c • slicePair i j α w := rfl
        rw [hs, map_smul]
        rfl }

noncomputable def flipSecondYOp : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := flipSecondY
      map_add' := fun w₁ w₂ => funext fun p => by
        simp only [flipSecondY, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c w => funext fun p => by
        simp only [flipSecondY, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

noncomputable def signedPairGen (transposed : Bool)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  if transposed then flipSecondYOp * unitaryGen H * flipSecondYOp else unitaryGen H

private theorem nTableMatrix_add {n : ℕ} (w₁ w₂ : NTable n) :
    nTableMatrix (w₁ + w₂) = nTableMatrix w₁ + nTableMatrix w₂ := by
  simp only [nTableMatrix, Pi.add_apply, Complex.ofReal_add, add_smul, sum_add_distrib, smul_add]

private theorem nTableMatrix_smul {n : ℕ} (c : ℝ) (w : NTable n) :
    nTableMatrix (c • w) = (c : ℂ) • nTableMatrix w := by
  simp only [nTableMatrix, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, ← smul_sum,
    smul_comm ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) (c : ℂ)]

private theorem nMatrixTable_add {n : ℕ} (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable (A + B) = nMatrixTable A + nMatrixTable B := by
  funext α
  simp [nMatrixTable, Matrix.mul_add]

private theorem nMatrixTable_smul_real {n : ℕ} (c : ℝ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable ((c : ℂ) • A) = c • nMatrixTable A := by
  funext α
  simp [nMatrixTable, trace_smul, Complex.mul_re]

noncomputable def nUnitaryGen {n : ℕ} (H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    NTable n →L[ℝ] NTable n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => nMatrixTable (Complex.I • (H * nTableMatrix w - nTableMatrix w * H))
      map_add' := fun w₁ w₂ => by
        rw [nTableMatrix_add, Matrix.mul_add, Matrix.add_mul]
        have h : H * nTableMatrix w₁ + H * nTableMatrix w₂ -
            (nTableMatrix w₁ * H + nTableMatrix w₂ * H) =
            (H * nTableMatrix w₁ - nTableMatrix w₁ * H) +
              (H * nTableMatrix w₂ - nTableMatrix w₂ * H) := by abel
        rw [h, smul_add, nMatrixTable_add]
      map_smul' := fun c w => by
        rw [nTableMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
          smul_comm Complex.I (c : ℂ), nMatrixTable_smul_real]
        rfl }

private theorem pauli_herm (o : Option (Fin 3)) : (pauli o).IsHermitian := by
  rcases o with _ | i
  · exact isHermitian_one
  · fin_cases i <;>
      (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [pauli])

private theorem pauli_mul_tr (a b : Option (Fin 3)) :
    (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  rcases a with _ | i <;> rcases b with _ | j
  · simp [pauli]
  · fin_cases j <;> simp [pauli, trace_fin_two]
  · fin_cases i <;> simp [pauli, trace_fin_two]
  · fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> simp [pauli, trace_fin_two, one_add_one_eq_two])

private theorem pauliProd_isHermitian {n : ℕ} (α : Fin n → Option (Fin 3)) :
    (pauliProd α).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, pauliProd, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [conjTranspose_apply] using congrFun (congrFun (pauli_herm (α i)).eq (x i)) (y i)

private theorem pauliProd_mul {n : ℕ} (α β : Fin n → Option (Fin 3)) (x z : Fin n → Fin 2) :
    (pauliProd α * pauliProd β) x z = ∏ i : Fin n, (pauli (α i) * pauli (β i)) (x i) (z i) := by
  simp only [Matrix.mul_apply, pauliProd]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

private theorem pauliProd_mul_trace {n : ℕ} (α β : Fin n → Option (Fin 3)) :
    (pauliProd α * pauliProd β).trace = if α = β then ((2 ^ n : ℝ) : ℂ) else 0 := by
  have htr : (pauliProd α * pauliProd β).trace =
      ∏ i : Fin n, (pauli (α i) * pauli (β i)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, pauliProd_mul]
    rw [Fintype.prod_sum]
  rw [htr]
  by_cases h : α = β
  · subst h
    simp only [ite_true, pauli_mul_tr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [pauli_mul_tr, ite_eq_right hi]

theorem nTableMatrix_isHermitian {n : ℕ} (w : NTable n) : (nTableMatrix w).IsHermitian := by
  rw [IsHermitian, nTableMatrix, conjTranspose_smul, conjTranspose_sum]
  simp only [RCLike.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [conjTranspose_smul, (pauliProd_isHermitian α).eq]
  simp

theorem nMatrixTable_nTableMatrix {n : ℕ} (w : NTable n) :
    nMatrixTable (nTableMatrix w) = w := by
  funext α
  simp only [nMatrixTable, nTableMatrix, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]
  have h : ∑ β : Fin n → Option (Fin 3),
      (w β : ℂ) • (pauliProd α * pauliProd β).trace = (w α : ℂ) * ((2 ^ n : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single α]
    · rw [pauliProd_mul_trace, ite_eq_left rfl, smul_eq_mul]
    · intro β _ hβα
      rw [pauliProd_mul_trace, ite_eq_right (Ne.symm hβα), smul_zero]
    · intro hα
      exact absurd (Finset.mem_univ α) hα
  rw [h, smul_eq_mul]
  have h2 : ((2 ^ n : ℝ) : ℂ) ≠ 0 := by positivity
  have h1 : ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) * ((w α : ℂ) * ((2 ^ n : ℝ) : ℂ)) = (w α : ℂ) := by
    push_cast
    field_simp
  rw [h1, Complex.ofReal_re]

theorem nTableMatrix_nMatrixTable {n : ℕ} {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hM : M.IsHermitian) : nTableMatrix (nMatrixTable M) = M := by
  let W := selfAdjoint.submodule ℝ (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
  let f : NTable n →ₗ[ℝ] W :=
    { toFun := fun w => ⟨nTableMatrix w, nTableMatrix_isHermitian w⟩
      map_add' := fun w₁ w₂ => Subtype.ext (nTableMatrix_add w₁ w₂)
      map_smul' := fun c w => Subtype.ext (by
        change nTableMatrix (c • w) = c • nTableMatrix w
        rw [nTableMatrix_smul]
        ext x y
        simp [Complex.real_smul]) }
  have hinj : Function.Injective f := fun w₁ w₂ h => by
    have h1 : nTableMatrix w₁ = nTableMatrix w₂ := congrArg Subtype.val h
    have h2 := congrArg nMatrixTable h1
    rwa [nMatrixTable_nTableMatrix, nMatrixTable_nTableMatrix] at h2
  have hrank : Module.finrank ℝ (NTable n) = Module.finrank ℝ W := by
    rw [Module.finrank_pi_fintype, finrank_hermitian]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj
  obtain ⟨w, hw⟩ := hsurj ⟨M, hM⟩
  have hMw : nTableMatrix w = M := congrArg Subtype.val hw
  rw [← hMw, nMatrixTable_nTableMatrix]

theorem nMatrixTable_partialTransposeAt {n : ℕ} (ε : Fin n → Bool)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable (partialTransposeAt ε M) = flipYAt ε (nMatrixTable M) := by
  sorry

theorem relabelY_table {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (ε : Fin n → Bool) (R : ReadByNParts n (ball 3) P) (ρ : P.states) :
    (relabelY ε R).table ρ = flipYAt ε (R.table ρ) := by
  sorry

end NQubitTables

section MStateBridge

def nMStateMix {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : MState d) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : MState d where
  M := a • ρ.M + b • σ.M
  nonneg := add_nonneg (smul_nonneg ha ρ.nonneg) (smul_nonneg hb σ.nonneg)
  tr := by simp [ρ.tr, σ.tr, hab]

def mStateEquivQuantumStatesOf (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] :
    MState d ≃ (quantum d).states where
  toFun ρ := ⟨ρ.m, ρ.psd, ρ.trace_m⟩
  invFun ω := ⟨⟨ω.val, ω.property.1.1⟩, HermitianMat.zero_le_iff.2 ω.property.1,
    (HermitianMat.trace_eq_one_iff ⟨ω.val, ω.property.1.1⟩).2 ω.property.2⟩
  left_inv _ := MState.ext_m rfl
  right_inv _ := Subtype.ext rfl

def QuantumEffect (d : Type*) [Fintype d] [DecidableEq d] :=
  { E : HermitianMat d ℂ // 0 ≤ E ∧ E ≤ 1 }

theorem mStateEquivQuantumStatesOf_fin2 (ρ : MState (Fin 2)) :
    mStateEquivQuantumStatesOf (Fin 2) ρ = mStateEquivQuantumStates ρ := rfl

theorem mStateEquivQuantumStatesOf_mix {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρ σ : MState d) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mStateEquivQuantumStatesOf d (nMStateMix ρ σ a b ha hb hab) =
      (quantum d).mix (mStateEquivQuantumStatesOf d ρ) (mStateEquivQuantumStatesOf d σ)
        a b ha hb hab := by
  apply Subtype.ext
  ext i j
  simp [mStateEquivQuantumStatesOf, nMStateMix, StateSpace.mix, MState.m]

end MStateBridge

section MainTheorems

theorem no_odd_transposed_triangle {K : Set (NTable 3)} (hK : NChanceTables 3 K)
    (s01 s12 s02 : Bool)
    (h01 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair (0 : Fin 3) (1 : Fin 3) (signedPairGen s01 H)))
    (h12 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair (1 : Fin 3) (2 : Fin 3) (signedPairGen s12 H)))
    (h02 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair (0 : Fin 3) (2 : Fin 3) (signedPairGen s02 H))) :
    xor (xor s01 s12) s02 = false := by
  sorry

theorem no_odd_transposed_triangle_of_distinct {n : ℕ} {K : Set (NTable n)}
    (hK : NChanceTables n K) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (sij sjk sik : Bool)
    (h1 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair i j (signedPairGen sij H)))
    (h2 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair j k (signedPairGen sjk H)))
    (h3 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair i k (signedPairGen sik H))) :
    xor (xor sij sjk) sik = false := by
  sorry

theorem exists_pair_signedGen_of_interacts {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {i j : Fin n} (hij : i ≠ j)
    (hi : R.TurnsPart i) (hj : R.TurnsPart j) (hint : R.PairInteracts i j) :
    ∃ s : Bool, ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps (closure (Set.range R.table)) (liftPair i j (signedPairGen s H)) := by
  sorry

theorem keeps_nUnitaryGen_of_pairs {n : ℕ} {K : Set (NTable n)} (hKcl : IsClosed K)
    (hPair : ∀ i j : Fin n, i ≠ j →
      ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
        Keeps K (liftPair i j (unitaryGen H)))
    (hSingle : ∀ i : Fin n, ∀ a : Fin 3,
      Keeps K (nUnitaryGen (pauliProd (Function.update (fun _ => none) i (some a))))) :
    ∀ H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, H.IsHermitian →
      Keeps K (nUnitaryGen H) := by
  sorry

theorem eq_nQubitTables_of_keeps_nUnitaryGen {n : ℕ} {K : Set (NTable n)}
    (hK : NChanceTables n K) (hconv : Convex ℝ K)
    (hU : ∀ H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, H.IsHermitian →
      Keeps K (nUnitaryGen H)) :
    K = nQubitTables n := by
  sorry

theorem closure_ntable_eq_relabeled_nQubitTables {n : ℕ} {U : Type*} [AddCommGroup U]
    [Module ℝ U] {P : StateSpace U} (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hPairs : ∀ i j : Fin n, i ≠ j → R.PairInteracts i j) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n := by
  sorry

theorem range_ntable_and_sameStates_of_isClosed {n : ℕ} {U : Type*} [AddCommGroup U]
    [Module ℝ U] {P : StateSpace U} (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hPairs : ∀ i j : Fin n, i ≠ j → R.PairInteracts i j)
    (hcl : IsClosed (Set.range R.table)) :
    (∃ ε : Fin n → Bool, Set.range (relabelY ε R).table = nQubitTables n) ∧
      Nonempty (SameStates P (quantum (Fin n → Fin 2))) := by
  sorry

theorem many_qubits_mState_equiv_of_isClosed {n : ℕ} {U : Type*} [AddCommGroup U]
    [Module ℝ U] {P : StateSpace U} (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hPairs : ∀ i j : Fin n, i ≠ j → R.PairInteracts i j)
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
  sorry

end MainTheorems

section WitnessesAndControls

def tensorMatrix {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => ∏ i : Fin n, A i (x i) (y i)

private def finSuccFunEquiv (n : ℕ) : (Fin (n + 1) → Fin 2) ≃ Fin 2 × (Fin n → Fin 2) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := funext fun i => by refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := Prod.ext rfl (funext fun _ => rfl)

private def finSplitEquiv {n : ℕ} (i : Fin n) :
    (Fin n → Fin 2) ≃ Fin 2 × ({k : Fin n // k ≠ i} → Fin 2) where
  toFun f := (f i, fun k => f k.val)
  invFun p k := if h : k = i then p.1 else p.2 ⟨k, h⟩
  left_inv f := funext fun k => by
    dsimp only
    split_ifs with h
    · exact h ▸ rfl
    · rfl
  right_inv p := Prod.ext (by simp) (funext fun k => by simp [k.property])

private theorem tensorMatrix_succ {n : ℕ} (A : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix A =
      (A 0 ⊗ₖ tensorMatrix (fun i : Fin n => A i.succ)).submatrix
        (finSuccFunEquiv n) (finSuccFunEquiv n) := by
  ext x y
  simp [tensorMatrix, finSuccFunEquiv, Fin.prod_univ_succ]

private theorem posSemidef_tensorMatrix {n : ℕ} {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (tensorMatrix A).PosSemidef := by
  induction n with
  | zero =>
    have h1 : tensorMatrix A = (1 : Matrix (Fin 0 → Fin 2) (Fin 0 → Fin 2) ℂ) := by
      ext x y
      have hxy : x = y := funext fun i => Fin.elim0 i
      subst hxy
      simp [tensorMatrix]
    rw [h1]
    exact PosSemidef.one
  | succ m ih =>
    rw [tensorMatrix_succ]
    exact ((hA 0).kronecker (ih fun i => hA i.succ)).submatrix (finSuccFunEquiv m)

private theorem isEffect_tensorMatrix {n : ℕ} {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i, IsEffect (A i)) : IsEffect (tensorMatrix A) := by
  induction n with
  | zero =>
    have h1 : tensorMatrix A = (1 : Matrix (Fin 0 → Fin 2) (Fin 0 → Fin 2) ℂ) := by
      ext x y
      have hxy : x = y := funext fun i => Fin.elim0 i
      subst hxy
      simp [tensorMatrix]
    rw [h1]
    exact ⟨PosSemidef.one, by simpa using PosSemidef.zero⟩
  | succ m ih =>
    rw [tensorMatrix_succ]
    have hk := isEffect_kronecker (hA 0) (ih fun i => hA i.succ)
    refine ⟨hk.1.submatrix _, ?_⟩
    have hsub : (1 : Matrix (Fin (m + 1) → Fin 2) (Fin (m + 1) → Fin 2) ℂ) -
        (A 0 ⊗ₖ tensorMatrix (fun i : Fin m => A i.succ)).submatrix
          (finSuccFunEquiv m) (finSuccFunEquiv m) =
        (1 - (A 0 ⊗ₖ tensorMatrix (fun i : Fin m => A i.succ))).submatrix
          (finSuccFunEquiv m) (finSuccFunEquiv m) := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
        (finSuccFunEquiv m).injective.eq_iff]
    rw [hsub]
    exact hk.2.submatrix _

private theorem trace_tensorMatrix_mul {n : ℕ}
    (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix A * tensorMatrix B).trace = ∏ i : Fin n, (A i * B i).trace := by
  have hmul : ∀ x z : Fin n → Fin 2,
      (tensorMatrix A * tensorMatrix B) x z = ∏ i : Fin n, (A i * B i) (x i) (z i) := by
    intro x z
    simp only [Matrix.mul_apply, tensorMatrix]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  simp only [Matrix.trace, Matrix.diag_apply, hmul]
  rw [Fintype.prod_sum]

private theorem trace_tensorMatrix {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix A).trace = ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorMatrix]
  rw [Fintype.prod_sum]

private def subprodMatrix {n : ℕ} (i : Fin n) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ({k : Fin n // k ≠ i} → Fin 2) ({k : Fin n // k ≠ i} → Fin 2) ℂ :=
  fun x y => ∏ k : {k : Fin n // k ≠ i}, A k.val (x k) (y k)

private theorem posSemidef_subprod {n : ℕ} (i : Fin n)
    {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ k, (A k).PosSemidef) :
    (subprodMatrix i A).PosSemidef := by
  let e : {k : Fin n // k ≠ i} ≃ Fin (Fintype.card {k : Fin n // k ≠ i}) :=
    Fintype.equivFin _
  let B : Fin (Fintype.card {k : Fin n // k ≠ i}) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun r => A (e.symm r).val
  have hB : ∀ r, (B r).PosSemidef := fun r => hA (e.symm r).val
  let f : ({k : Fin n // k ≠ i} → Fin 2) → (Fin (Fintype.card {k : Fin n // k ≠ i}) → Fin 2) :=
    fun x r => x (e.symm r)
  have heq : subprodMatrix i A = (tensorMatrix B).submatrix f f := by
    ext x y
    simp only [subprodMatrix, Matrix.submatrix_apply, tensorMatrix, B, f]
    exact (e.symm.prod_comp fun k : {k : Fin n // k ≠ i} => A k.val (x k) (y k)).symm
  rw [heq]
  exact (posSemidef_tensorMatrix hB).submatrix f

private theorem tensorMatrix_update_split {n : ℕ} (i : Fin n)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix (Function.update A i M) =
      (M ⊗ₖ subprodMatrix i A).submatrix (finSplitEquiv i) (finSplitEquiv i) := by
  ext x y
  simp only [tensorMatrix, Matrix.submatrix_apply, finSplitEquiv, Equiv.coe_fn_mk]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  change Function.update A i M i (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, Function.update A i M k (x k) (y k) =
    M (x i) (y i) * subprodMatrix i A (fun k => x k.val) (fun k => y k.val)
  congr 1
  · simp
  · rw [subprodMatrix, Finset.prod_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
      (fun k => by simp [Finset.mem_erase])]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [k.property]

private theorem choice_effect_sum (o : Option (Fin 3)) :
    ∑ b : Bool, (choiceCoeff o b : ℂ) • (ballIsQubit.symm.pull (choiceQ o b)).effect =
      pauli o := by
  have hall : (ballIsQubit.symm.pull (Question.always (ball 3))).effect = 1 := by
    have h : ballIsQubit.symm.pull (Question.always (ball 3)) =
        Question.always (quantum (Fin 2)) := Question.ext (funext fun _ => rfl)
    rw [h, effect_always]
  have hax : ∀ k : Fin 3,
      (ballIsQubit.symm.pull (axisQuestion k)).effect =
        ((1 / 2 : ℝ) : ℂ) • (1 + pauli (some k)) := fun k => by
    have hbl : bloch (axis k) = ((1 / 2 : ℝ) : ℂ) • (1 + pauli (some k)) := by
      fin_cases k <;>
        (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [bloch, pauli])
      all_goals norm_num
    have hmem : bloch (axis k) ∈ (quantum (Fin 2)).states := bloch_mem (by simp)
    have hE : IsEffect (bloch (axis k)) := isEffect_of_state ⟨bloch (axis k), hmem⟩
    rw [← hbl, ← effect_effectQuestion hE]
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
  rcases o with _ | k
  · simp [choiceCoeff, choiceQ, hall, pauli]
  · simp only [Fintype.sum_bool, choiceCoeff, choiceQ, hall, hax]
    push_cast
    rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
    ext a b
    simp [Matrix.add_apply]

noncomputable def nQubitSystem (n : ℕ) :
    ReadByNParts n (ball 3) (quantum (Fin n → Fin 2)) where
  joint qs := effectQuestion (tensorMatrix fun i => (ballIsQubit.symm.pull (qs i)).effect)
    (isEffect_tensorMatrix fun i => (ballIsQubit.symm.pull (qs i)).effect_isEffect)
  prod ωs := ⟨tensorMatrix fun i => bloch (ωs i),
    posSemidef_tensorMatrix fun i => (bloch_mem (ball_norm_le (ωs i))).1, by
      rw [trace_tensorMatrix]
      refine Finset.prod_eq_one fun i _ => (bloch_mem (ball_norm_le (ωs i))).2⟩
  joint_prod qs ωs := by
    simp only [effectQuestion]
    rw [trace_tensorMatrix_mul]
    have hre : ∀ i : Fin n,
        (((ballIsQubit.symm.pull (qs i)).effect * bloch (ωs i)).trace : ℂ) =
          (((qs i).yes (ωs i) : ℝ) : ℂ) := fun i => by
      have hnn := trace_mul_nonneg (ballIsQubit.symm.pull (qs i)).effect_isEffect.1
        (bloch_mem (ball_norm_le (ωs i))).1
      have him := (Complex.nonneg_iff.1 hnn).2
      have hy := (ballIsQubit.symm.pull (qs i)).yes_eq_trace (ballIsQubit.toEquiv (ωs i))
      have hy2 : (ballIsQubit.symm.pull (qs i)).yes (ballIsQubit.toEquiv (ωs i)) =
          (qs i).yes (ωs i) :=
        congrArg (qs i).yes (ballIsQubit.toEquiv.symm_apply_apply (ωs i))
      rw [hy2] at hy
      exact Complex.ext hy.symm him.symm
    have hprod : (∏ i : Fin n, ((ballIsQubit.symm.pull (qs i)).effect * bloch (ωs i)).trace) =
        ((∏ i : Fin n, (qs i).yes (ωs i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ => hre i
    rw [hprod, Complex.ofReal_re]
  joint_always ρ := by
    have h1 : (fun i : Fin n => (ballIsQubit.symm.pull (Question.always (ball 3))).effect) =
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := funext fun _ => by
      have h : ballIsQubit.symm.pull (Question.always (ball 3)) =
          Question.always (quantum (Fin 2)) := Question.ext (funext fun _ => rfl)
      rw [h, effect_always]
    have ht : tensorMatrix (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      ext x y
      simp only [tensorMatrix, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy]
        have hex : ∃ i : Fin n, x i ≠ y i := by
          by_contra hall
          push Not at hall
          exact hxy (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp only [effectQuestion, h1, ht, Matrix.one_mul]
    rw [ρ.property.2, Complex.one_re]
  part_given ρ i qs := by
    let B : Matrix ({k : Fin n // k ≠ i} → Fin 2) ({k : Fin n // k ≠ i} → Fin 2) ℂ :=
      subprodMatrix i (fun k => (ballIsQubit.symm.pull (qs k)).effect)
    have hB : B.PosSemidef := posSemidef_subprod i fun k =>
      (ballIsQubit.symm.pull (qs k)).effect_isEffect.1
    let ρ' : Matrix (Fin 2 × ({k : Fin n // k ≠ i} → Fin 2))
        (Fin 2 × ({k : Fin n // k ≠ i} → Fin 2)) ℂ :=
      (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ).submatrix
        (finSplitEquiv i).symm (finSplitEquiv i).symm
    have hρ' : ρ'.PosSemidef := ρ.property.1.submatrix _
    let F : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun A => (((A : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) * ρ').trace.re
        map_add' := fun A₁ A₂ => by simp [add_kronecker, Matrix.add_mul]
        map_smul' := fun c A => by simp [smul_kronecker] }
    obtain ⟨c, σ, hσ⟩ := exists_given F fun A hA =>
      (Complex.nonneg_iff.1 (trace_mul_nonneg (hA.kronecker hB) hρ')).1
    refine ⟨c, ballIsQubit.toEquiv.symm σ, fun q => ?_⟩
    have hupd : (fun k => (ballIsQubit.symm.pull (Function.update qs i q k)).effect) =
        Function.update (fun k => (ballIsQubit.symm.pull (qs k)).effect) i
          (ballIsQubit.symm.pull q).effect := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have htr : ((tensorMatrix fun k =>
          (ballIsQubit.symm.pull (Function.update qs i q k)).effect) *
        (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace =
        (((ballIsQubit.symm.pull q).effect ⊗ₖ B) * ρ').trace := by
      rw [hupd, tensorMatrix_update_split]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply, ρ']
      rw [← (finSplitEquiv i).sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← (finSplitEquiv i).sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [B]
    simp only [effectQuestion]
    rw [htr]
    have hF := hσ ⟨(ballIsQubit.symm.pull q).effect, (ballIsQubit.symm.pull q).effect_isEffect.1.1⟩
    have hq := (ballIsQubit.symm.pull q).yes_eq_trace σ
    exact hF.trans (by rw [← hq]; rfl)
  parts_suffice ρ ρ' h := by
    have htab : nMatrixTable (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
        nMatrixTable (ρ' : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
      funext α
      have hpauli : pauliProd α = ∑ b : Fin n → Bool,
          (∏ i : Fin n, (choiceCoeff (α i) (b i) : ℂ)) •
            tensorMatrix (fun i => (ballIsQubit.symm.pull (choiceQ (α i) (b i))).effect) := by
        ext x y
        simp only [pauliProd, Matrix.sum_apply, Matrix.smul_apply, tensorMatrix, smul_eq_mul]
        have h1 : ∀ i : Fin n, pauli (α i) (x i) (y i) =
            ∑ b : Bool, (choiceCoeff (α i) b : ℂ) *
              (ballIsQubit.symm.pull (choiceQ (α i) b)).effect (x i) (y i) := fun i => by
          have hc := congrFun (congrFun (choice_effect_sum (α i)) (x i)) (y i)
          simpa [Matrix.sum_apply, Matrix.smul_apply] using hc.symm
        simp_rw [h1]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.prod_mul_distrib]
      have heval : ∀ σ : (quantum (Fin n → Fin 2)).states,
          (pauliProd α * (σ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace.re =
            ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) *
              (((tensorMatrix (fun i => (ballIsQubit.symm.pull (choiceQ (α i) (b i))).effect)) *
                (σ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace.re) := fun σ => by
        rw [hpauli, Matrix.sum_mul, trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_prod, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [nMatrixTable, heval]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := h (fun i => choiceQ (α i) (b i))
      simp only [effectQuestion] at hb
      rw [hb]
    have hM := congrArg nTableMatrix htab
    rw [nTableMatrix_nMatrixTable ρ.property.1.1, nTableMatrix_nMatrixTable ρ'.property.1.1] at hM
    exact Subtype.ext hM

noncomputable def ghz3Ket : Ket (Fin 3 → Fin 2) where
  vec x := if x = (fun _ => 0) ∨ x = (fun _ => 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  normalized' := by
    have h01 : (fun _ : Fin 3 => (0 : Fin 2)) ≠ (fun _ : Fin 3 => (1 : Fin 2)) := by
      intro h
      have := congrFun h 0
      norm_num at this
    have hterm : ∀ x : Fin 3 → Fin 2,
        ‖(if x = (fun _ => 0) ∨ x = (fun _ => 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)‖ ^ 2 =
          (if x = (fun _ => 0) then (1 / 2 : ℝ) else 0) +
            (if x = (fun _ => 1) then (1 / 2 : ℝ) else 0) := fun x => by
      by_cases h0 : x = fun _ => 0
      · subst h0
        simp only [true_or, ite_true, h01, ite_false, add_zero, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2), div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · by_cases h1 : x = fun _ => 1
        · subst h1
          simp only [or_true, ite_true, h0, ite_false, zero_add, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2), div_pow, one_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · simp [h0, h1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
    norm_num

noncomputable def ghz3State : MState (Fin 3 → Fin 2) := MState.pure ghz3Ket

private noncomputable def embedPairMatrix {n : ℕ} (i j : Fin n)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => if ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k then H (x i, x j) (y i, y j) else 0

noncomputable def oddTriangleBadMatrix : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  let ρ0 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := tensorMatrix fun _ => bloch (axis 2)
  let U1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    phase (embedPairMatrix (0 : Fin 3) (1 : Fin 3) (pauli (some 0) ⊗ₖ pauli none)) (Real.pi / 2)
  let U2 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    phase (embedPairMatrix (0 : Fin 3) (1 : Fin 3) (pauli (some 0) ⊗ₖ pauli (some 1))) (Real.pi / 4)
  let swapMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  let U3 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    phase (embedPairMatrix (1 : Fin 3) (2 : Fin 3) swapMat) (Real.pi / 2)
  let U4 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    phase (embedPairMatrix (0 : Fin 3) (2 : Fin 3) (pauli (some 0) ⊗ₖ pauli (some 1))) (Real.pi / 4)
  let ρ1 := U2 * (U1 * ρ0 * U1ᴴ) * U2ᴴ
  let ρ2 := U3 * ρ1 * U3ᴴ
  let ε2 : Fin 3 → Bool := ![false, false, true]
  partialTransposeAt ε2 (U4 * partialTransposeAt ε2 ρ2 * U4ᴴ)

noncomputable def nSeparable (n : ℕ) : StateSpace (NTable n) where
  states := convexHull ℝ {w : NTable n | ∃ ωs : Fin n → (ball 3).states,
    tensN (fun i => stateRow (ωs i)) = w}
  convex := convex_convexHull ℝ _
  nonempty := by
    obtain ⟨o, ho⟩ := (ball 3).nonempty
    exact ⟨_, subset_convexHull ℝ _ ⟨fun _ => ⟨o, ho⟩, rfl⟩⟩

private theorem nSeparable_induction {n : ℕ} {p : NTable n → Prop} (hp : Convex ℝ {w | p w})
    (h : ∀ ωs : Fin n → (ball 3).states, p (tensN (fun i => stateRow (ωs i))))
    (ρ : (nSeparable n).states) : p ρ :=
  convexHull_min (t := {w | p w}) (by rintro _ ⟨ωs, rfl⟩; exact h ωs) hp ρ.property

private theorem evN_apply {n : ℕ} (ξ : Fin n → Row (Fin 3)) (w : NTable n) :
    evN ξ w = ∑ α : Fin n → Option (Fin 3), (∏ i : Fin n, ξ i (α i)) * w α := by
  simp [evN]

private theorem evN_tensN {n : ℕ} (ξ ζ : Fin n → Row (Fin 3)) :
    evN ξ (tensN ζ) = ∏ i : Fin n, dot (ξ i) (ζ i) := by
  rw [evN_apply]
  simp only [dot, tensN]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.prod_mul_distrib]

private noncomputable def nSeparableJoint {n : ℕ} (qs : Fin n → Question (ball 3)) :
    Question (nSeparable n) where
  yes ρ := evN (fun i => rowOf (qs i)) ρ
  nonneg ρ := nSeparable_induction (p := fun w => 0 ≤ evN (fun i => rowOf (qs i)) w)
    (convex_halfSpace_ge (evN (fun i => rowOf (qs i))).toLinearMap.isLinear 0) (fun ωs => by
      rw [evN_tensN]
      refine Finset.prod_nonneg fun i _ => ?_
      rw [← rowOf_spec]
      exact (qs i).nonneg (ωs i)) ρ
  le_one ρ := nSeparable_induction (p := fun w => evN (fun i => rowOf (qs i)) w ≤ 1)
    (convex_halfSpace_le (evN (fun i => rowOf (qs i))).toLinearMap.isLinear 1) (fun ωs => by
      rw [evN_tensN]
      have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, dot (rowOf (qs i)) (stateRow (ωs i)) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha0 : 0 ≤ dot (rowOf (qs a)) (stateRow (ωs a)) := by
            rw [← rowOf_spec]; exact (qs a).nonneg (ωs a)
          have ha1 : dot (rowOf (qs a)) (stateRow (ωs a)) ≤ 1 := by
            rw [← rowOf_spec]; exact (qs a).le_one (ωs a)
          have hs0 : 0 ≤ ∏ i ∈ s, dot (rowOf (qs i)) (stateRow (ωs i)) :=
            Finset.prod_nonneg fun i _ => by rw [← rowOf_spec]; exact (qs i).nonneg (ωs i)
          nlinarith
      exact hprod Finset.univ) ρ
  yes_mix ρ σ a b ha hb hab := by
    simp [StateSpace.mix]

private theorem exists_given_npart {n : ℕ} (f : Question (ball 3) → NTable n →ₗ[ℝ] ℝ)
    (h : ∀ ωs : Fin n → (ball 3).states, ∃ (c : ℝ) (ν : (ball 3).states), 0 ≤ c ∧
      ∀ q, f q (tensN (fun i => stateRow (ωs i))) = c * q.yes ν)
    (ρ : (nSeparable n).states) :
    ∃ (c : ℝ) (ν : (ball 3).states), 0 ≤ c ∧ ∀ q, f q (ρ : NTable n) = c * q.yes ν := by
  refine nSeparable_induction (p := fun w => ∃ (c : ℝ) (ν : (ball 3).states), 0 ≤ c ∧
    ∀ q, f q w = c * q.yes ν) ?_ h ρ
  rintro w ⟨c, ν, hc, h1⟩ w' ⟨c', ν', hc', h2⟩ a b ha hb hab
  have hac := mul_nonneg ha hc
  have hbc := mul_nonneg hb hc'
  rcases (add_nonneg hac hbc).eq_or_lt with h0 | hpos
  · have e1 : a * c = 0 := by linarith
    have e2 : b * c' = 0 := by linarith
    refine ⟨0, ν, le_rfl, fun q => ?_⟩
    rw [map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]
    linear_combination q.yes ν * e1 + q.yes ν' * e2
  · refine ⟨a * c + b * c', (ball 3).mix ν ν' (a * c / (a * c + b * c'))
      (b * c' / (a * c + b * c')) (by positivity) (by positivity) (by field_simp), hpos.le,
      fun q => ?_⟩
    rw [map_add, map_smul, map_smul, h1, h2, q.yes_mix, smul_eq_mul, smul_eq_mul]
    field_simp

private theorem choice_row_sum (o : Option (Fin 3)) (o' : Option (Fin 3)) :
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

noncomputable def nSeparableSystem (n : ℕ) : ReadByNParts n (ball 3) (nSeparable n) where
  joint := nSeparableJoint
  prod ωs := ⟨tensN (fun i => stateRow (ωs i)), subset_convexHull ℝ _ ⟨ωs, rfl⟩⟩
  joint_prod qs ωs := by
    simp only [nSeparableJoint]
    rw [evN_tensN]
    refine Finset.prod_congr rfl fun i _ => (rowOf_spec (qs i) (ωs i)).symm
  joint_always ρ := by
    simp only [nSeparableJoint]
    have hall : (fun _ : Fin n => rowOf (Question.always (ball 3))) = fun _ => one :=
      funext fun _ => rowOf_eq ReadByParts.always_row
    rw [hall]
    exact nSeparable_induction (p := fun w => evN (fun _ => one) w = 1)
      (convex_hyperplane (evN (fun _ => one)).toLinearMap.isLinear 1) (fun ωs => by
        rw [evN_tensN]
        refine Finset.prod_eq_one fun i _ => by
          rw [← ReadByParts.always_row]
          rfl) ρ
  part_given ρ i qs := by
    obtain ⟨c, ν, -, h⟩ := exists_given_npart
      (fun q => (evN (fun k => rowOf (Function.update qs i q k))).toLinearMap)
      (fun ωs =>
        ⟨∏ k ∈ Finset.univ.erase i, (qs k).yes (ωs k), ωs i,
          Finset.prod_nonneg fun k _ => (qs k).nonneg (ωs k), fun q => by
            change evN (fun k => rowOf (Function.update qs i q k)) _ = _
            rw [evN_tensN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
            congr 1
            · refine Finset.prod_congr rfl fun k hk => ?_
              have hki : k ≠ i := (Finset.mem_erase.1 hk).1
              rw [Function.update_of_ne hki, ← rowOf_spec]
            · simp [← rowOf_spec]⟩) ρ
    exact ⟨c, ν, h⟩
  parts_suffice ρ ρ' h := by
    have heval : ∀ (w : NTable n) (α : Fin n → Option (Fin 3)),
        ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) *
          evN (fun i => rowOf (choiceQ (α i) (b i))) w = w α := fun w α => by
      simp_rw [evN_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ β : Fin n → Option (Fin 3),
          ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) *
            ((∏ i : Fin n, rowOf (choiceQ (α i) (b i)) (β i)) * w β) =
          if β = α then w α else 0 := fun β => by
        have h1 : ∀ b : Fin n → Bool,
            (∏ i : Fin n, choiceCoeff (α i) (b i)) *
              ((∏ i : Fin n, rowOf (choiceQ (α i) (b i)) (β i)) * w β) =
            (∏ i : Fin n, choiceCoeff (α i) (b i) * rowOf (choiceQ (α i) (b i)) (β i)) * w β :=
          fun b => by rw [← mul_assoc, ← Finset.prod_mul_distrib]
        simp_rw [h1]
        rw [← Finset.sum_mul,
          ← Fintype.prod_sum (fun i b => choiceCoeff (α i) b * rowOf (choiceQ (α i) b) (β i))]
        simp_rw [choice_row_sum]
        by_cases hβα : β = α
        · subst hβα; simp
        · rw [ite_eq_right hβα]
          have hex : ∃ i : Fin n, β i ≠ α i := by
            by_contra hall
            push Not at hall
            exact hβα (funext hall)
          obtain ⟨i, hi⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · intro hα; exact absurd (Finset.mem_univ α) hα
    refine Subtype.ext (funext fun α => ?_)
    rw [← heval ρ.val α, ← heval ρ'.val α]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := h (fun i => choiceQ (α i) (b i))
    simp only [nSeparableJoint] at hb
    rw [hb]

noncomputable def relabeledThreeQubitSystem :
    ReadByNParts 3 (ball 3) (quantum (Fin 3 → Fin 2)) :=
  relabelY ![false, true, false] (nQubitSystem 3)

theorem nQubitSystem_witness (n : ℕ) :
    (∀ i : Fin n, (nQubitSystem n).TurnsPart i) ∧
      (∀ i j : Fin n, i ≠ j → (nQubitSystem n).PairInteracts i j) ∧
      IsClosed (Set.range (nQubitSystem n).table) ∧
      Set.range (nQubitSystem n).table = nQubitTables n := by
  sorry

theorem ghz3_witness_entangled :
    (nQubitSystem 3).table (mStateEquivQuantumStatesOf (Fin 3 → Fin 2) ghz3State) ∈
      Set.range (nQubitSystem 3).table ∧
    (nQubitSystem 3).table (mStateEquivQuantumStatesOf (Fin 3 → Fin 2) ghz3State) ∉
      (nSeparable 3).states := by
  sorry

theorem relabeledThreeQubit_witness :
    (∀ i : Fin 3, relabeledThreeQubitSystem.TurnsPart i) ∧
      (∀ i j : Fin 3, i ≠ j → relabeledThreeQubitSystem.PairInteracts i j) ∧
      IsClosed (Set.range relabeledThreeQubitSystem.table) ∧
      Set.range relabeledThreeQubitSystem.table ≠ nQubitTables 3 := by
  sorry

theorem oddTriangleBadMatrix_negative_chance :
    evN (fun _ => one + hat (axis 2)) (nMatrixTable oddTriangleBadMatrix) = -4 := by
  sorry

theorem nSeparableSystem_noninteracting_counterexample {n : ℕ} (hn : 2 ≤ n) :
    (∀ i : Fin n, (nSeparableSystem n).TurnsPart i) ∧
      (∀ i j : Fin n, i ≠ j → ¬(nSeparableSystem n).PairInteracts i j) ∧
      (∀ ε : Fin n → Bool,
        closure (Set.range (relabelY ε (nSeparableSystem n)).table) ≠ nQubitTables n) := by
  sorry

end WitnessesAndControls

assert_no_sorry nTableMatrix_isHermitian
assert_pure_kernel nTableMatrix_isHermitian

assert_no_sorry nMatrixTable_nTableMatrix
assert_pure_kernel nMatrixTable_nTableMatrix

assert_no_sorry nTableMatrix_nMatrixTable
assert_pure_kernel nTableMatrix_nMatrixTable

assert_no_sorry mStateEquivQuantumStatesOf_fin2
assert_pure_kernel mStateEquivQuantumStatesOf_fin2
assert_statement_coupled mStateEquivQuantumStatesOf_fin2
  [mStateEquivQuantumStatesOf, mStateEquivQuantumStates]

assert_no_sorry mStateEquivQuantumStatesOf_mix
assert_pure_kernel mStateEquivQuantumStatesOf_mix
assert_statement_coupled mStateEquivQuantumStatesOf_mix
  [mStateEquivQuantumStatesOf, nMStateMix, StateSpace.mix, quantum]

end PhysProof.ItFromBit
