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

private theorem choice_stateRow_sum (o : Option (Fin 3)) (ω : (ball 3).states) :
    ∑ b : Bool, choiceCoeff o b * (choiceQ o b).yes ω = stateRow ω o := by
  simp_rw [rowOf_spec, dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ o' : Option (Fin 3),
      ∑ b : Bool, choiceCoeff o b * (rowOf (choiceQ o b) o' * stateRow ω o') =
        (if o' = o then 1 else 0) * stateRow ω o' := fun o' => by
    simp_rw [← mul_assoc, ← Finset.sum_mul, choice_row_sum]
  simp_rw [hterm]
  rw [Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'; simp [ho']
  · intro ho; exact absurd (Finset.mem_univ o) ho

private theorem ReadByNParts.joint_eq_aux {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ρ : P.states)
    (qs : Fin n → Question (ball 3)) (ξ : Fin n → Row (Fin 3))
    (hξ : ∀ i ω, (qs i).yes ω = dot (ξ i) (stateRow ω)) :
    ∀ s : Finset (Fin n),
      (R.joint qs).yes ρ =
        ∑ α : Fin n → Option (Fin 3), ∑ b : Fin n → Bool,
          (if ∀ i, i ∉ s → α i = none ∧ b i = false then
            (∏ i ∈ s, ξ i (α i) * choiceCoeff (α i) (b i)) *
              (R.joint (fun i => if i ∈ s then choiceQ (α i) (b i) else qs i)).yes ρ
          else 0) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_eq_single (fun _ => none)]
    · rw [Finset.sum_eq_single (fun _ => false)]
      · simp
      · intro b _ hb
        have hex : ∃ i, b i ≠ false := by
          by_contra hall; push Not at hall; exact hb (funext hall)
        obtain ⟨i, hi⟩ := hex
        rw [ite_eq_right (fun h => hi (h i (Finset.notMem_empty i)).2)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro α _ hα
      refine Finset.sum_eq_zero fun b _ => ?_
      have hex : ∃ i, α i ≠ none := by
        by_contra hall; push Not at hall; exact hα (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [ite_eq_right (fun h => hi (h i (Finset.notMem_empty i)).1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  | @insert j s hj ih =>
    rw [ih]
    have hstep : ∀ (α : Fin n → Option (Fin 3)) (b : Fin n → Bool),
        (if ∀ i, i ∉ s → α i = none ∧ b i = false then
          (∏ i ∈ s, ξ i (α i) * choiceCoeff (α i) (b i)) *
            (R.joint (fun i => if i ∈ s then choiceQ (α i) (b i) else qs i)).yes ρ
        else 0) =
        ∑ o : Option (Fin 3), ∑ c : Bool,
          if ∀ i, i ∉ s → α i = none ∧ b i = false then
            (∏ i ∈ insert j s, ξ i (Function.update α j o i) *
              choiceCoeff (Function.update α j o i) (Function.update b j c i)) *
            (R.joint (fun i => if i ∈ insert j s then
              choiceQ (Function.update α j o i) (Function.update b j c i) else qs i)).yes ρ
          else 0 := by
      intro α b
      by_cases hcond : ∀ i, i ∉ s → α i = none ∧ b i = false
      · rw [ite_eq_left hcond]
        simp_rw [ite_eq_left hcond]
        let qs' : Fin n → Question (ball 3) := fun i => if i ∈ s then choiceQ (α i) (b i) else qs i
        obtain ⟨k, ω, hk⟩ := R.part_given ρ j qs'
        have hqs'j : Function.update qs' j (qs j) = qs' := by
          funext i
          by_cases hi : i = j
          · subst hi
            rw [Function.update_self]
            dsimp only [qs']
            rw [ite_eq_right hj]
          · rw [Function.update_of_ne hi]
        have hjval : (R.joint qs').yes ρ =
            ∑ o : Option (Fin 3), ∑ c : Bool,
              (ξ j o * choiceCoeff o c) *
                (R.joint (Function.update qs' j (choiceQ o c))).yes ρ := by
          calc (R.joint qs').yes ρ
              = (R.joint (Function.update qs' j (qs j))).yes ρ := by rw [hqs'j]
            _ = k * (qs j).yes ω := hk (qs j)
            _ = k * ∑ o : Option (Fin 3), ξ j o * stateRow ω o := by rw [hξ j ω, dot]
            _ = ∑ o : Option (Fin 3), k * (ξ j o * stateRow ω o) := Finset.mul_sum _ _ _
            _ = ∑ o : Option (Fin 3), ∑ c : Bool,
                  (ξ j o * choiceCoeff o c) * (k * (choiceQ o c).yes ω) := by
                  refine Finset.sum_congr rfl fun o _ => ?_
                  rw [← choice_stateRow_sum o ω, Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun c _ => by ring
            _ = ∑ o : Option (Fin 3), ∑ c : Bool,
                  (ξ j o * choiceCoeff o c) *
                    (R.joint (Function.update qs' j (choiceQ o c))).yes ρ := by
                  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun c _ => ?_
                  rw [hk (choiceQ o c)]
        rw [hjval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.prod_insert hj]
        have hprod_eq : ∏ i ∈ s, ξ i (Function.update α j o i) *
            choiceCoeff (Function.update α j o i) (Function.update b j c i) =
            ∏ i ∈ s, ξ i (α i) * choiceCoeff (α i) (b i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [hij]
        have hq_eq : (fun i => if i ∈ insert j s then
            choiceQ (Function.update α j o i) (Function.update b j c i) else qs i) =
            Function.update qs' j (choiceQ o c) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, qs']
        rw [hprod_eq, hq_eq, Function.update_self, Function.update_self]
        ring
      · simp [hcond]
    simp_rw [hstep]
    let g : (Fin n → Option (Fin 3)) × (Fin n → Bool) → ℝ := fun p =>
      if ∀ i, i ∉ insert j s → p.1 i = none ∧ p.2 i = false then
        (∏ i ∈ insert j s, ξ i (p.1 i) * choiceCoeff (p.1 i) (p.2 i)) *
          (R.joint (fun i => if i ∈ insert j s then choiceQ (p.1 i) (p.2 i) else qs i)).yes ρ
      else 0
    have hlhs : (∑ α : Fin n → Option (Fin 3), ∑ b : Fin n → Bool,
        ∑ o : Option (Fin 3), ∑ c : Bool,
          if ∀ i, i ∉ s → α i = none ∧ b i = false then
            (∏ i ∈ insert j s, ξ i (Function.update α j o i) *
              choiceCoeff (Function.update α j o i) (Function.update b j c i)) *
            (R.joint (fun i => if i ∈ insert j s then
              choiceQ (Function.update α j o i) (Function.update b j c i) else qs i)).yes ρ
          else 0) =
        ∑ o : Option (Fin 3), ∑ c : Bool, ∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool),
          if p.1 j = none ∧ p.2 j = false then g (Function.update p.1 j o, Function.update p.2 j c)
          else 0 := by
      have hswap : (∑ α : Fin n → Option (Fin 3), ∑ b : Fin n → Bool,
          ∑ o : Option (Fin 3), ∑ c : Bool,
            if ∀ i, i ∉ s → α i = none ∧ b i = false then
              (∏ i ∈ insert j s, ξ i (Function.update α j o i) *
                choiceCoeff (Function.update α j o i) (Function.update b j c i)) *
              (R.joint (fun i => if i ∈ insert j s then
                choiceQ (Function.update α j o i) (Function.update b j c i) else qs i)).yes ρ
            else 0) =
          ∑ o : Option (Fin 3), ∑ c : Bool, ∑ α : Fin n → Option (Fin 3), ∑ b : Fin n → Bool,
            if ∀ i, i ∉ s → α i = none ∧ b i = false then
              (∏ i ∈ insert j s, ξ i (Function.update α j o i) *
                choiceCoeff (Function.update α j o i) (Function.update b j c i)) *
              (R.joint (fun i => if i ∈ insert j s then
                choiceQ (Function.update α j o i) (Function.update b j c i) else qs i)).yes ρ
            else 0 := by
        let F : ((Fin n → Option (Fin 3)) × (Fin n → Bool)) → (Option (Fin 3) × Bool) → ℝ :=
          fun p q =>
            if ∀ i, i ∉ s → p.1 i = none ∧ p.2 i = false then
              (∏ i ∈ insert j s, ξ i (Function.update p.1 j q.1 i) *
                choiceCoeff (Function.update p.1 j q.1 i) (Function.update p.2 j q.2 i)) *
              (R.joint (fun i => if i ∈ insert j s then
                choiceQ (Function.update p.1 j q.1 i) (Function.update p.2 j q.2 i)
                else qs i)).yes ρ
            else 0
        calc ∑ α, ∑ b, ∑ o, ∑ c, F (α, b) (o, c)
            = ∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool),
                ∑ q : Option (Fin 3) × Bool, F p q := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Fintype.sum_prod_type]
          _ = ∑ q : Option (Fin 3) × Bool,
                ∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool), F p q := Finset.sum_comm
          _ = ∑ o, ∑ c, ∑ α, ∑ b, F (α, b) (o, c) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun c _ => ?_
              rw [Fintype.sum_prod_type]
      rw [hswap]
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hj0 : α j = none ∧ b j = false
      · rw [ite_eq_left hj0]
        dsimp only [g]
        have hiff : (∀ i, i ∉ s → α i = none ∧ b i = false) ↔
            (∀ i, i ∉ insert j s → Function.update α j o i = none ∧
              Function.update b j c i = false) := by
          constructor
          · intro h i hi
            have hij : i ≠ j := fun h' => hi (h' ▸ Finset.mem_insert_self j s)
            have his : i ∉ s := fun h' => hi (Finset.mem_insert_of_mem h')
            simpa [hij] using h i his
          · intro h i his
            by_cases hij : i = j
            · subst hij; exact hj0
            · have hi : i ∉ insert j s := by simp [hij, his]
              simpa [hij] using h i hi
        by_cases hc : ∀ i, i ∉ s → α i = none ∧ b i = false
        · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.2 h))]
      · rw [ite_eq_right hj0, ite_eq_right (fun h => hj0 (h j hj))]
    have hfiber : ∀ (o : Option (Fin 3)) (c : Bool),
        (∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool),
          if p.1 j = none ∧ p.2 j = false then g (Function.update p.1 j o, Function.update p.2 j c)
          else 0) =
        ∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool),
          if p.1 j = o ∧ p.2 j = c then g p else 0 := fun o c => by
      let sw : ((Fin n → Option (Fin 3)) × (Fin n → Bool)) ≃
          ((Fin n → Option (Fin 3)) × (Fin n → Bool)) :=
        { toFun := fun p => (Function.update p.1 j (Equiv.swap none o (p.1 j)),
            Function.update p.2 j (Equiv.swap false c (p.2 j)))
          invFun := fun p => (Function.update p.1 j (Equiv.swap none o (p.1 j)),
            Function.update p.2 j (Equiv.swap false c (p.2 j)))
          left_inv := fun ⟨α, b⟩ => Prod.ext
            (funext fun i => by
              by_cases hi : i = j
              · subst hi; simp
              · simp [hi])
            (funext fun i => by
              by_cases hi : i = j
              · subst hi; simp
              · simp [hi])
          right_inv := fun ⟨α, b⟩ => Prod.ext
            (funext fun i => by
              by_cases hi : i = j
              · subst hi; simp
              · simp [hi])
            (funext fun i => by
              by_cases hi : i = j
              · subst hi; simp
              · simp [hi]) }
      refine Fintype.sum_equiv sw _ _ fun p => ?_
      by_cases hp : p.1 j = none ∧ p.2 j = false
      · have hsw : (sw p).1 j = o ∧ (sw p).2 j = c := by simp [sw, hp.1, hp.2]
        have hsw_eq : sw p = (Function.update p.1 j o, Function.update p.2 j c) := by
          ext i <;> simp [sw, hp.1, hp.2]
        rw [ite_eq_left hp, ite_eq_left hsw, hsw_eq]
      · have hsw : ¬((sw p).1 j = o ∧ (sw p).2 j = c) := by
          intro h
          apply hp
          have h1 : Equiv.swap none o (p.1 j) = o := by simpa [sw] using h.1
          have h2 : Equiv.swap false c (p.2 j) = c := by simpa [sw] using h.2
          exact ⟨(Equiv.swap none o).injective (by simpa using h1),
            (Equiv.swap false c).injective (by simpa using h2)⟩
        rw [ite_eq_right hp, ite_eq_right hsw]
    rw [hlhs]
    simp_rw [hfiber]
    have hrhs : (∑ o : Option (Fin 3), ∑ c : Bool, ∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool),
        if p.1 j = o ∧ p.2 j = c then g p else 0) =
        ∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool), g p := by
      rw [← Fintype.sum_prod_type' (fun o c =>
        ∑ p : (Fin n → Option (Fin 3)) × (Fin n → Bool),
          if p.1 j = o ∧ p.2 j = c then g p else 0)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (p.1 j)]
      · rw [Finset.sum_eq_single (p.2 j)]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro o _ ho
        exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm ho]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs, Fintype.sum_prod_type]

private theorem ReadByNParts.joint_eq {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ρ : P.states)
    (qs : Fin n → Question (ball 3)) (ξ : Fin n → Row (Fin 3))
    (hξ : ∀ i ω, (qs i).yes ω = dot (ξ i) (stateRow ω)) :
    (R.joint qs).yes ρ = evN ξ (R.table ρ) := by
  have h := R.joint_eq_aux ρ qs ξ hξ Finset.univ
  have htriv : ∀ (α : Fin n → Option (Fin 3)) (b : Fin n → Bool),
      ∀ i : Fin n, i ∉ (Finset.univ : Finset (Fin n)) → α i = none ∧ b i = false :=
    fun _ _ i hi => absurd (Finset.mem_univ i) hi
  simp_rw [ite_eq_left (htriv _ _)] at h
  simp only [Finset.mem_univ, ite_true] at h
  rw [h, evN_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ReadByNParts.table, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem ReadByNParts.table_prod {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ωs : Fin n → (ball 3).states) :
    R.table (R.prod ωs) = tensN (fun i => stateRow (ωs i)) := by
  funext α
  simp only [ReadByNParts.table, R.joint_prod, tensN]
  have h1 : ∀ b : Fin n → Bool,
      (∏ i : Fin n, choiceCoeff (α i) (b i)) * (∏ i : Fin n, (choiceQ (α i) (b i)).yes (ωs i)) =
      ∏ i : Fin n, choiceCoeff (α i) (b i) * (choiceQ (α i) (b i)).yes (ωs i) :=
    fun b => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => choiceCoeff (α i) b * (choiceQ (α i) b).yes (ωs i))]
  exact Finset.prod_congr rfl fun i _ => choice_stateRow_sum (α i) (ωs i)

private theorem ReadByNParts.table_injective {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {ρ ρ' : P.states}
    (h : R.table ρ = R.table ρ') : ρ = ρ' :=
  R.parts_suffice ρ ρ' fun qs => by
    rw [R.joint_eq ρ qs (fun i => rowOf (qs i)) (fun i ω => rowOf_spec (qs i) ω),
      R.joint_eq ρ' qs (fun i => rowOf (qs i)) (fun i ω => rowOf_spec (qs i) ω), h]

private theorem pauli_transp (o : Option (Fin 3)) :
    (pauli o)ᵀ = if o = some (1 : Fin 3) then -pauli o else pauli o := by
  rcases o with _ | i
  · simp [pauli]
  · fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli])

private noncomputable def embedPairMatrix {n : ℕ} (i j : Fin n)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => if ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k then H (x i, x j) (y i, y j) else 0

theorem nMatrixTable_partialTransposeAt {n : ℕ} (ε : Fin n → Bool)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable (partialTransposeAt ε M) = flipYAt ε (nMatrixTable M) := by
  funext α
  simp only [nMatrixTable, flipYAt]
  let swapIdx : ((Fin n → Fin 2) × (Fin n → Fin 2)) ≃ ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
    { toFun := fun p => (fun i => if ε i then p.2 i else p.1 i,
        fun i => if ε i then p.1 i else p.2 i)
      invFun := fun p => (fun i => if ε i then p.2 i else p.1 i,
        fun i => if ε i then p.1 i else p.2 i)
      left_inv := fun ⟨x, y⟩ => Prod.ext (funext fun i => by cases h : ε i <;> simp [h])
        (funext fun i => by cases h : ε i <;> simp [h])
      right_inv := fun ⟨x, y⟩ => Prod.ext (funext fun i => by cases h : ε i <;> simp [h])
        (funext fun i => by cases h : ε i <;> simp [h]) }
  have htr : (pauliProd α * partialTransposeAt ε M).trace =
      ((∏ i : Fin n, if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1 : ℝ) : ℂ) *
        (pauliProd α * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliProd, partialTransposeAt]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Fintype.sum_equiv swapIdx _ _ fun p => ?_
    have hprod : (∏ i : Fin n, pauli (α i) (p.1 i) (p.2 i)) =
        ((∏ i : Fin n, if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1 : ℝ) : ℂ) *
          ∏ i : Fin n, pauli (α i) ((swapIdx p).1 i) ((swapIdx p).2 i) := by
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hε : ε i
      · simp [swapIdx, hε]
      · simp only [swapIdx, Equiv.coe_fn_mk, hε, true_and, ↓reduceIte]
        have hT := congrFun (congrFun (pauli_transp (α i)) (p.2 i)) (p.1 i)
        simp only [Matrix.transpose_apply] at hT
        by_cases hα : α i = some (1 : Fin 3)
        · rw [hα] at hT ⊢
          simp only [ite_true, Matrix.neg_apply, Complex.ofReal_neg, Complex.ofReal_one,
            neg_one_mul] at hT ⊢
          rw [hT]
        · rw [ite_eq_right hα] at hT ⊢
          simp only [Complex.ofReal_one, one_mul]
          exact hT
    rw [hprod, mul_assoc]
    rfl
  rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def flipRowYAt (b : Bool) (ζ : Row (Fin 3)) : Row (Fin 3) :=
  fun o => if b = true ∧ o = some (1 : Fin 3) then -ζ o else ζ o

theorem relabelY_table {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (ε : Fin n → Bool) (R : ReadByNParts n (ball 3) P) (ρ : P.states) :
    (relabelY ε R).table ρ = flipYAt ε (R.table ρ) := by
  have hpull : ∀ (b : Bool) (q : Question (ball 3)) (ω : (ball 3).states),
      ((if b then reflectY else idSameStates (ball 3)).pull q).yes ω =
        dot (flipRowYAt b (rowOf q)) (stateRow ω) := fun b q ω => by
    cases b
    · have hfl : flipRowYAt false (rowOf q) = rowOf q := by
        ext o; simp [flipRowYAt]
      simp only [Bool.false_eq_true, ↓reduceIte, idSameStates, SameStates.pull, Equiv.refl_apply,
        hfl]
      exact rowOf_spec q ω
    · simp only [↓reduceIte, SameStates.pull]
      rw [rowOf_spec q (reflectY.toEquiv ω)]
      simp only [dot, flipRowYAt, true_and, Fintype.sum_option, Fin.sum_univ_three, stateRow,
        hat, reflectY, reflectYVec, Pi.add_apply]
      have h10 : (one : Row (Fin 3)) (some 1) = 0 := rfl
      simp [h10]
  funext α
  dsimp only [flipYAt]
  rw [ReadByNParts.table]
  simp only [relabelY, ReadByNParts.parts]
  have hterm : ∀ b : Fin n → Bool,
      (R.joint (fun i => (if ε i then reflectY else idSameStates (ball 3)).pull
        (choiceQ (α i) (b i)))).yes ρ =
      evN (fun i => flipRowYAt (ε i) (rowOf (choiceQ (α i) (b i)))) (R.table ρ) := fun b =>
    R.joint_eq ρ _ _ fun i ω => hpull (ε i) (choiceQ (α i) (b i)) ω
  simp_rw [hterm, evN_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hbeta : ∀ β : Fin n → Option (Fin 3),
      ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) *
        ((∏ i : Fin n, flipRowYAt (ε i) (rowOf (choiceQ (α i) (b i))) (β i)) * R.table ρ β) =
      if β = α then (∏ i : Fin n, if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
        R.table ρ α else 0 := fun β => by
    have h1 : ∀ b : Fin n → Bool,
        (∏ i : Fin n, choiceCoeff (α i) (b i)) *
          ((∏ i : Fin n, flipRowYAt (ε i) (rowOf (choiceQ (α i) (b i))) (β i)) * R.table ρ β) =
        (∏ i : Fin n, choiceCoeff (α i) (b i) *
          flipRowYAt (ε i) (rowOf (choiceQ (α i) (b i))) (β i)) * R.table ρ β := fun b => by
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i b =>
      choiceCoeff (α i) b * flipRowYAt (ε i) (rowOf (choiceQ (α i) b)) (β i))]
    have hcoord : ∀ i : Fin n,
        ∑ b : Bool, choiceCoeff (α i) b * flipRowYAt (ε i) (rowOf (choiceQ (α i) b)) (β i) =
          (if ε i = true ∧ β i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
            (if β i = α i then 1 else 0) := fun i => by
      by_cases hcond : ε i = true ∧ β i = some (1 : Fin 3)
      · have hflip : ∀ b : Bool,
            flipRowYAt (ε i) (rowOf (choiceQ (α i) b)) (β i) =
              -rowOf (choiceQ (α i) b) (β i) := fun b => by
          dsimp only [flipRowYAt]; rw [ite_eq_left hcond]
        simp_rw [hflip, mul_neg, Finset.sum_neg_distrib]
        rw [ite_eq_left hcond, neg_one_mul, choice_row_sum]
      · have hflip : ∀ b : Bool,
            flipRowYAt (ε i) (rowOf (choiceQ (α i) b)) (β i) =
              rowOf (choiceQ (α i) b) (β i) := fun b => by
          dsimp only [flipRowYAt]; rw [ite_eq_right hcond]
        simp_rw [hflip]
        rw [ite_eq_right hcond, one_mul, choice_row_sum]
    simp_rw [hcoord]
    by_cases hβα : β = α
    · subst hβα
      simp
    · rw [ite_eq_right hβα]
      have hex : ∃ i : Fin n, β i ≠ α i := by
        by_contra hall; push Not at hall; exact hβα (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  simp_rw [hbeta]
  rw [Finset.sum_eq_single α]
  · rw [ite_eq_left rfl]
  · intro β _ hβα; rw [ite_eq_right hβα]
  · intro hα; exact absurd (Finset.mem_univ α) hα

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

private noncomputable def flipYAtCLM {n : ℕ} (ε : Fin n → Bool) : NTable n →L[ℝ] NTable n :=
  LinearMap.toContinuousLinearMap
    { toFun := flipYAt ε
      map_add' := fun w₁ w₂ => funext fun α => by
        simp only [flipYAt, Pi.add_apply]; ring
      map_smul' := fun c w => funext fun α => by
        simp only [flipYAt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private theorem flipYAt_involutive {n : ℕ} (ε : Fin n → Bool) (w : NTable n) :
    flipYAt ε (flipYAt ε w) = w := by
  funext α
  simp only [flipYAt, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hsq : ∀ i : Fin n,
      (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
        (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 := fun i => by
    split_ifs <;> norm_num
  simp_rw [hsq]
  simp

private theorem flipYAtCLM_mul_self {n : ℕ} (ε : Fin n → Bool) :
    flipYAtCLM ε * flipYAtCLM ε = 1 := by
  ext w α
  exact congrFun (flipYAt_involutive ε w) α

private theorem keeps_flipYAt_image {n : ℕ} {K : Set (NTable n)} {X : NTable n →L[ℝ] NTable n}
    (ε : Fin n → Bool) (hX : Keeps K X) :
    Keeps (flipYAt ε '' K) (flipYAtCLM ε * X * flipYAtCLM ε) := by
  let _ : NormedAlgebra ℚ (NTable n →L[ℝ] NTable n) := NormedAlgebra.restrictScalars ℚ ℝ _
  let u : (NTable n →L[ℝ] NTable n)ˣ :=
    ⟨flipYAtCLM ε, flipYAtCLM ε, flipYAtCLM_mul_self ε, flipYAtCLM_mul_self ε⟩
  rintro t _ ⟨w, hw, rfl⟩
  have e : t • (flipYAtCLM ε * X * flipYAtCLM ε) = u * (t • X) * ↑u⁻¹ := by
    simp [u, mul_assoc]
  rw [e, exp_units_conj]
  refine ⟨exp (t • X) w, hX t w hw, ?_⟩
  symm
  change flipYAt ε (exp (t • X) (flipYAt ε (flipYAt ε w))) = flipYAt ε (exp (t • X) w)
  rw [flipYAt_involutive]

private theorem evN_flipYAt {n : ℕ} (ε : Fin n → Bool) (ξ : Fin n → Row (Fin 3)) (w : NTable n) :
    evN ξ (flipYAt ε w) = evN (fun i => flipRowYAt (ε i) (ξ i)) w := by
  simp only [evN_apply, flipYAt]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [flipRowYAt]
  split_ifs <;> ring

private theorem nChanceTables_flipYAt {n : ℕ} {K : Set (NTable n)} (hK : NChanceTables n K)
    (ε : Fin n → Bool) : NChanceTables n (flipYAt ε '' K) := by
  have himg : flipYAt ε '' K = flipYAtCLM ε ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change flipYAt ε (flipYAt ε z) ∈ K
      rwa [flipYAt_involutive]
    · intro hw
      exact ⟨flipYAt ε w, hw, flipYAt_involutive ε w⟩
  have href : ∀ (b : Bool) (x : E 3),
      flipRowYAt b (one + hat x) = one + hat (if b then reflectYVec x else x) := fun b x => by
    ext o
    cases b
    · simp [flipRowYAt]
    · rcases o with _ | k
      · simp [flipRowYAt, one, hat]
      · fin_cases k <;> simp [flipRowYAt, one, hat, reflectYVec]
  have hnorm : ∀ (b : Bool) (x : E 3), ‖if b then reflectYVec x else x‖ = ‖x‖ := fun b x => by
    cases b
    · simp
    · simp only [ite_true]
      have hsq : ‖reflectYVec x‖ ^ 2 = ‖x‖ ^ 2 := by simp [norm_sq_three, reflectYVec]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  refine ⟨himg ▸ hK.closed.preimage (flipYAtCLM ε).continuous, ?_, ?_, ?_⟩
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
    rw [evN_flipYAt]
    have hone : (fun i : Fin n => flipRowYAt (ε i) (one : Row (Fin 3))) = fun _ => one := by
      funext i; ext o; rcases o with _ | k <;> simp [flipRowYAt, one]
    rw [hone]
    exact hK.total w hw
  · rintro _ ⟨w, hw, rfl⟩ u hu
    rw [evN_flipYAt]
    simp_rw [href]
    exact hK.chance w hw (fun i => if ε i then reflectYVec (u i) else u i)
      (fun i => by rw [hnorm]; exact hu i)

private theorem embedPairMatrix_hermitian {n : ℕ} {i j : Fin n}
    {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH : H.IsHermitian) :
    (embedPairMatrix i j H).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, embedPairMatrix]
  have hiff : (∀ k : Fin n, k ≠ i → k ≠ j → y k = x k) ↔
      (∀ k : Fin n, k ≠ i → k ≠ j → x k = y k) :=
    ⟨fun h k hki hkj => (h k hki hkj).symm, fun h k hki hkj => (h k hki hkj).symm⟩
  by_cases h : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    simpa [conjTranspose_apply] using congrFun (congrFun hH.eq (x i, x j)) (y i, y j)
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h, star_zero]

private theorem embedPairMatrix_involution {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH : IsInvolution H) :
    IsInvolution (embedPairMatrix i j H) := by
  refine ⟨embedPairMatrix_hermitian hH.hermitian, ?_⟩
  ext x z
  simp only [Matrix.mul_apply, embedPairMatrix, Matrix.one_apply]
  by_cases hrest : ∀ k : Fin n, k ≠ i → k ≠ j → x k = z k
  · let f : Fin 2 × Fin 2 → (Fin n → Fin 2) :=
      fun p => Function.update (Function.update x i p.1) j p.2
    have hsum : ∑ y : Fin n → Fin 2,
        (if ∀ k, k ≠ i → k ≠ j → x k = y k then H (x i, x j) (y i, y j) else 0) *
        (if ∀ k, k ≠ i → k ≠ j → y k = z k then H (y i, y j) (z i, z j) else 0) =
        ∑ p : Fin 2 × Fin 2, H (x i, x j) p * H p (z i, z j) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : ∀ k, k ≠ i → k ≠ j → x k = f p k := fun k hki hkj => by
            simp [f, hki, hkj]
          have h2 : ∀ k, k ≠ i → k ≠ j → f p k = z k := fun k hki hkj => by
            rw [← h1 k hki hkj]; exact hrest k hki hkj
          have hfij : (f p i, f p j) = p := by simp [f, hij]
          rw [ite_eq_left h1, ite_eq_left h2, hfij]
        · intro p _ q _ hpq
          have hi' := congrFun hpq i
          have hj' := congrFun hpq j
          simp only [f, Function.update_of_ne hij, Function.update_self] at hi' hj'
          exact Prod.ext hi' hj'
      · intro y _ hy
        by_cases hxy : ∀ k, k ≠ i → k ≠ j → x k = y k
        · exfalso
          apply hy
          refine Finset.mem_image.2 ⟨(y i, y j), Finset.mem_univ _, ?_⟩
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [f]
          · by_cases hki : k = i
            · subst hki; simp [f, hij]
            · simp [f, hki, hkj, hxy k hki hkj]
        · rw [ite_eq_right hxy, zero_mul]
    rw [hsum]
    have hsq := congrFun (congrFun hH.square (x i, x j)) (z i, z j)
    simp only [Matrix.mul_apply, Matrix.one_apply] at hsq
    rw [hsq]
    have hiff : (x i, x j) = (z i, z j) ↔ x = z := by
      constructor
      · intro h
        funext k
        by_cases hki : k = i
        · subst hki; exact congrArg Prod.fst h
        · by_cases hkj : k = j
          · subst hkj; exact congrArg Prod.snd h
          · exact hrest k hki hkj
      · intro h; subst h; rfl
    by_cases hxz : x = z
    · rw [ite_eq_left (hiff.2 hxz), ite_eq_left hxz]
    · rw [ite_eq_right (fun h => hxz (hiff.1 h)), ite_eq_right hxz]
  · have hxz : x ≠ z := fun h => hrest (fun k _ _ => congrFun h k)
    rw [ite_eq_right hxz]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : ∀ k, k ≠ i → k ≠ j → x k = y k
    · have h2 : ¬∀ k, k ≠ i → k ≠ j → y k = z k := fun h2 =>
        hrest (fun k hki hkj => (h1 k hki hkj).trans (h2 k hki hkj))
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem nMatrixTable_phase_deriv {n : ℕ}
    {H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hH : IsInvolution H)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hM : M.IsHermitian) (t : ℝ) :
    HasDerivAt (fun s => nMatrixTable (phase H s * M * (phase H s)ᴴ))
      (nUnitaryGen H (nMatrixTable (phase H t * M * (phase H t)ᴴ))) t := by
  have hMt : (phase H t * M * (phase H t)ᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq,
      Matrix.mul_assoc]
  have hd_phase : ∀ x y : Fin n → Fin 2,
      HasDerivAt (fun s => phase H s x y) ((Complex.I • (H * phase H t)) x y) t := fun x y => by
    have hc : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
      simpa using (Real.hasDerivAt_cos t).ofReal_comp
    have hs : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos t : ℂ) t := by
      simpa using (Real.hasDerivAt_sin t).ofReal_comp
    have hcomb : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ) * (1 : Matrix (Fin n → Fin 2) _ ℂ) x y +
        ((Real.sin s : ℂ) * Complex.I) * H x y)
        ((-(Real.sin t : ℂ)) * (1 : Matrix (Fin n → Fin 2) _ ℂ) x y +
          ((Real.cos t : ℂ) * Complex.I) * H x y) t :=
      (hc.mul_const _).add ((hs.mul_const Complex.I).mul_const _)
    refine hcomb.congr_deriv ?_
    have hmul : Complex.I • (H * phase H t) =
        (-(Real.sin t : ℂ)) • (1 : Matrix (Fin n → Fin 2) _ ℂ) +
          ((Real.cos t : ℂ) * Complex.I) • H := by
      simp only [phase, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hH.square, smul_add,
        smul_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (Real.sin t : ℂ) * (1 : Matrix (Fin n → Fin 2) _ ℂ) a b * Complex.I_mul_I
    rw [hmul]
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hd_conj : ∀ x y : Fin n → Fin 2,
      HasDerivAt (fun s => (phase H s)ᴴ x y) ((-(Complex.I • ((phase H t)ᴴ * H))) x y) t := by
    intro x y
    have hfun : (fun s => (phase H s)ᴴ x y) = fun s => phase H (-s) x y :=
      funext fun s => by rw [phase_conjTranspose hH]
    rw [hfun]
    have hneg : HasDerivAt (fun s => phase H (-s) x y)
        (-((Complex.I • (H * phase H (-t))) x y)) t := by
      have hc := ((Real.hasDerivAt_cos (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
      have hs := ((Real.hasDerivAt_sin (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
      have hcomb := (hc.mul_const ((1 : Matrix (Fin n → Fin 2) _ ℂ) x y)).add
        ((hs.mul_const Complex.I).mul_const (H x y))
      refine hcomb.congr_deriv ?_
      have hmul : Complex.I • (H * phase H (-t)) =
          (-(Real.sin (-t) : ℂ)) • (1 : Matrix (Fin n → Fin 2) _ ℂ) +
            ((Real.cos (-t) : ℂ) * Complex.I) • H := by
        simp only [phase, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hH.square, smul_add,
          smul_smul]
        ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Real.sin (-t) : ℂ) * (1 : Matrix (Fin n → Fin 2) _ ℂ) a b *
          Complex.I_mul_I
      rw [hmul]
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    refine hneg.congr_deriv ?_
    have hcomm : H * phase H (-t) = (phase H t)ᴴ * H := by
      rw [phase_conjTranspose hH]
      simp only [phase, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    rw [hcomm]
    rfl
  have hd_mat : ∀ x y : Fin n → Fin 2,
      HasDerivAt (fun s => (phase H s * M * (phase H s)ᴴ) x y)
        ((Complex.I • (H * (phase H t * M * (phase H t)ᴴ) -
          (phase H t * M * (phase H t)ᴴ) * H)) x y) t := fun x y => by
    have hfn : (fun s => (phase H s * M * (phase H s)ᴴ) x y) =
        fun s => ∑ b : Fin n → Fin 2, ∑ a : Fin n → Fin 2,
          (phase H s x a * M a b) * (phase H s)ᴴ b y := funext fun s => by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hfn]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
        ((hd_phase x a).mul_const (M a b)).mul (hd_conj b y)
    refine hsum.congr_deriv ?_
    have hrhs : (Complex.I • (H * (phase H t * M * (phase H t)ᴴ) -
        (phase H t * M * (phase H t)ᴴ) * H)) x y =
        ((Complex.I • (H * phase H t)) * M * (phase H t)ᴴ +
          phase H t * M * (-(Complex.I • ((phase H t)ᴴ * H)))) x y := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_assoc,
        sub_eq_add_neg, smul_add, smul_neg]
    rw [hrhs]
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_add_distrib]
  rw [hasDerivAt_pi]
  intro α
  change HasDerivAt (fun s => ((pauliProd α * (phase H s * M * (phase H s)ᴴ)).trace).re)
    (nMatrixTable (Complex.I • (H * nTableMatrix (nMatrixTable (phase H t * M * (phase H t)ᴴ)) -
      nTableMatrix (nMatrixTable (phase H t * M * (phase H t)ᴴ)) * H)) α) t
  rw [nTableMatrix_nMatrixTable hMt]
  have htr : (fun s => (pauliProd α * (phase H s * M * (phase H s)ᴴ)).trace) =
      fun s => ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
        pauliProd α x y * (phase H s * M * (phase H s)ᴴ) y x := funext fun s => by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hdt : HasDerivAt (fun s => (pauliProd α * (phase H s * M * (phase H s)ᴴ)).trace)
      ((pauliProd α * (Complex.I • (H * (phase H t * M * (phase H t)ᴴ) -
        (phase H t * M * (phase H t)ᴴ) * H))).trace) t := by
    rw [htr]
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
        (hd_mat y x).const_mul (pauliProd α x y)
    refine h1.congr_deriv ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simpa [nMatrixTable, Complex.reCLM_apply, Function.comp_def] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdt

private theorem exp_nUnitaryGen_phase {n : ℕ}
    {H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hH : IsInvolution H)
    {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hM : M.IsHermitian) (t : ℝ) :
    exp (t • nUnitaryGen H) (nMatrixTable M) = nMatrixTable (phase H t * M * (phase H t)ᴴ) := by
  let _ : NormedAlgebra ℚ (NTable n →L[ℝ] NTable n) := NormedAlgebra.restrictScalars ℚ ℝ _
  let g : ℝ → NTable n := fun s => nMatrixTable (phase H s * M * (phase H s)ᴴ)
  let f : ℝ → NTable n := fun s => exp (s • -nUnitaryGen H) (g s)
  have hf : ∀ s, HasDerivAt f 0 s := fun s => by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-nUnitaryGen H) s
    refine (HasDerivAt.clm_apply h1 (nMatrixTable_phase_deriv hH M hM s)).congr_deriv ?_
    simp
  have hf0 : f t = f 0 := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  have hinv : exp (t • nUnitaryGen H) * exp (t • -nUnitaryGen H) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
  have h3 : exp (t • nUnitaryGen H) (f t) = g t := by
    simp only [f]
    rw [← mul_apply_eq_comp, hinv]
    rfl
  rw [hf0] at h3
  refine Eq.trans ?_ h3
  simp [f, g, phase_zero]

private theorem liftPair_unitaryGen {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    liftPair i j (unitaryGen H) = nUnitaryGen (embedPairMatrix i j H) := by
  have hbasis : ∀ β : Fin n → Option (Fin 3),
      liftPair i j (unitaryGen H) (Pi.single β (1 : ℝ)) =
        nUnitaryGen (embedPairMatrix i j H) (Pi.single β (1 : ℝ)) := by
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
          · rintro h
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
        have hk := congrFun h k
        simpa [hki, hkj] using hk
    have hcomm_mat : ∀ (x z : Fin n → Fin 2),
        (embedPairMatrix i j H * pauliProd β - pauliProd β * embedPairMatrix i j H) x z =
          ((H * (pauli (β i) ⊗ₖ pauli (β j)) - (pauli (β i) ⊗ₖ pauli (β j)) * H)
            (x i, x j) (z i, z j)) *
          ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
      intro x z
      let f1 : Fin 2 × Fin 2 → (Fin n → Fin 2) := fun p => Function.update (Function.update x i p.1) j p.2
      let f2 : Fin 2 × Fin 2 → (Fin n → Fin 2) := fun p => Function.update (Function.update z i p.1) j p.2
      have hmul1 : (embedPairMatrix i j H * pauliProd β) x z =
          (H * (pauli (β i) ⊗ₖ pauli (β j))) (x i, x j) (z i, z j) *
            ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
        simp only [Matrix.mul_apply, embedPairMatrix, pauliProd]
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
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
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
            refine Finset.mem_image.2 ⟨(y i, y j), Finset.mem_univ _, ?_⟩
            funext k
            by_cases hkj : k = j
            · subst hkj; simp [f1]
            · by_cases hki : k = i
              · subst hki; simp [f1, hij]
              · simp [f1, hki, hkj, hxy k hki hkj]
          · rw [ite_eq_right hxy, zero_mul]
      have hmul2 : (pauliProd β * embedPairMatrix i j H) x z =
          ((pauli (β i) ⊗ₖ pauli (β j)) * H) (x i, x j) (z i, z j) *
            ∏ k ∈ (Finset.univ.erase i).erase j, pauli (β k) (x k) (z k) := by
        simp only [Matrix.mul_apply, embedPairMatrix, pauliProd]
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
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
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
            refine Finset.mem_image.2 ⟨(y i, y j), Finset.mem_univ _, ?_⟩
            funext k
            by_cases hkj : k = j
            · subst hkj; simp [f2]
            · by_cases hki : k = i
              · subst hki; simp [f2, hij]
              · simp [f2, hki, hkj, hyz k hki hkj]
          · rw [ite_eq_right hyz, mul_zero]
      simp only [Matrix.sub_apply, hmul1, hmul2]
      ring
    let D := H * (pauli (β i) ⊗ₖ pauli (β j)) - (pauli (β i) ⊗ₖ pauli (β j)) * H
    have htr : (pauliProd α * (embedPairMatrix i j H * pauliProd β -
        pauliProd β * embedPairMatrix i j H)).trace =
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
          pauliProd α x y * (embedPairMatrix i j H * pauliProd β -
            pauliProd β * embedPairMatrix i j H) y x =
        (∑ p1 : Fin 2 × Fin 2, ∑ q1 : Fin 2 × Fin 2,
          (pauli (α i) ⊗ₖ pauli (α j)) p1 q1 * D q1 p1) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (pauli (α k) * pauli (β k)).trace
      rw [← split.symm.sum_comp]
      have hinner : ∀ p : (Fin 2 × Fin 2) × (rest → Fin 2),
          ∑ y : Fin n → Fin 2, pauliProd α (split.symm p) y *
            (embedPairMatrix i j H * pauliProd β - pauliProd β * embedPairMatrix i j H) y
              (split.symm p) =
          ∑ q : (Fin 2 × Fin 2) × (rest → Fin 2),
            ((pauli (α i) ⊗ₖ pauli (α j)) p.1 q.1 * D q.1 p.1) *
              ∏ k : rest, pauli (α k.val) (p.2 k) (q.2 k) * pauli (β k.val) (q.2 k) (p.2 k) := by
        intro p
        rw [← split.symm.sum_comp]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hcomm_mat]
        have hpa : pauliProd α (split.symm p) (split.symm q) =
            (pauli (α i) ⊗ₖ pauli (α j)) p.1 q.1 *
              ∏ k : rest, pauli (α k.val) (p.2 k) (q.2 k) := by
          simp only [pauliProd, Matrix.kroneckerMap_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          have hi1 : split.symm p i = p.1.1 := by simp [split]
          have hi2 : split.symm q i = q.1.1 := by simp [split]
          have hj1 : split.symm p j = p.1.2 := by simp [split, Ne.symm hij]
          have hj2 : split.symm q j = q.1.2 := by simp [split, Ne.symm hij]
          rw [hi1, hi2, hj1, hj2, ← mul_assoc]
          congr 1
          rw [Finset.prod_subtype ((Finset.univ.erase i).erase j) (p := fun k => k ≠ i ∧ k ≠ j)
            (fun k => by simp [Finset.mem_erase, and_comm])]
          refine Finset.prod_congr rfl fun k _ => ?_
          simp [split, k.property.1, k.property.2]
        have hpb : ∏ k ∈ (Finset.univ.erase i).erase j,
              pauli (β k) (split.symm q k) (split.symm p k) =
            ∏ k : rest, pauli (β k.val) (q.2 k) (p.2 k) := by
          rw [Finset.prod_subtype ((Finset.univ.erase i).erase j) (p := fun k => k ≠ i ∧ k ≠ j)
            (fun k => by simp [Finset.mem_erase, and_comm])]
          refine Finset.prod_congr rfl fun k _ => ?_
          simp [split, k.property.1, k.property.2]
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
            ∑ p2 : rest → Fin 2, ∏ k : rest, (pauli (α k.val) * pauli (β k.val)) (p2 k) (p2 k) := by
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
      refine Finset.prod_congr rfl fun k _ => rfl
    change unitaryGen H (slicePair i j α (Pi.single β 1)) (α i, α j) =
      nMatrixTable (Complex.I • (embedPairMatrix i j H * nTableMatrix (Pi.single β 1) -
        nTableMatrix (Pi.single β 1) * embedPairMatrix i j H)) α
    rw [hslice, htm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      smul_comm Complex.I ((1 / (2 ^ n : ℝ) : ℝ) : ℂ), nMatrixTable_smul_real]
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
          rw [hrest k hki hkj, pauli_mul_tr, ite_eq_left rfl]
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
      have hre_lhs : (((1 / 4 : ℝ) : ℂ) * (Complex.I * ((pauli (α i) ⊗ₖ pauli (α j)) * D).trace)).re =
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
        Finset.prod_eq_zero hk (by rw [pauli_mul_tr, ite_eq_right hne])
      rw [hzero, mul_zero, mul_zero, Complex.zero_re, mul_zero]
  ext w α
  have hw : w = ∑ β : Fin n → Option (Fin 3), w β • Pi.single β (1 : ℝ) := by
    funext γ
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun β _ => by rw [hbasis β]

private theorem flipSecondYOp_mul_self : flipSecondYOp * flipSecondYOp = 1 := by
  ext w p
  change flipSecondY (flipSecondY w) p = w p
  simp only [flipSecondY]
  split_ifs <;> simp

private noncomputable def flipPairOp (b1 b2 : Bool) : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w p =>
        (if b1 = true ∧ p.1 = some (1 : Fin 3) then (-1 : ℝ) else 1) *
        (if b2 = true ∧ p.2 = some (1 : Fin 3) then (-1 : ℝ) else 1) * w p
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private theorem flipPairOp_conj_unitaryGen (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    flipPairOp true true * unitaryGen H * flipPairOp true true = unitaryGen (-Hᵀ) := by
  have hkronT : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := fun _ _ => rfl
  have hkron_neg_l : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (-A) ⊗ₖ B = -(A ⊗ₖ B) := fun A B => by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
  have hkron_neg_r : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B => by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
  have htm_T : ∀ w : Table (Fin 3), tableMatrix (flipPairOp true true w) = (tableMatrix w)ᵀ := by
    intro w
    simp only [tableMatrix, Matrix.transpose_smul, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hkronT, pauli_transp p.1, pauli_transp p.2]
    simp only [flipPairOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      true_and]
    split_ifs <;> simp [hkron_neg_l, hkron_neg_r]
  have hmt_T : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      flipPairOp true true (matrixTable M) = matrixTable Mᵀ := by
    intro M
    funext p
    simp only [flipPairOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      true_and, matrixTable]
    have htr : ((pauli p.1 ⊗ₖ pauli p.2) * Mᵀ).trace =
        (((pauli p.1)ᵀ ⊗ₖ (pauli p.2)ᵀ) * M).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        hkronT, Matrix.trace_mul_comm]
    rw [htr, pauli_transp p.1, pauli_transp p.2]
    split_ifs <;> simp [hkron_neg_l, hkron_neg_r]
  ext w p
  change (flipPairOp true true (matrixTable (Complex.I •
    (H * tableMatrix (flipPairOp true true w) - tableMatrix (flipPairOp true true w) * H)))) p =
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

private theorem flipYAt_conj_liftPair_signedPairGen {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (ε : Fin n → Bool) (s : Bool) (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    flipYAtCLM ε * liftPair i j (signedPairGen s H) * flipYAtCLM ε =
      liftPair i j (signedPairGen (xor (xor s (ε i)) (ε j)) (if ε i then -Hᵀ else H)) := by
  have hconj_lift : ∀ A : Table (Fin 3) →L[ℝ] Table (Fin 3),
      flipYAtCLM ε * liftPair i j A * flipYAtCLM ε =
        liftPair i j (flipPairOp (ε i) (ε j) * A * flipPairOp (ε i) (ε j)) := by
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
        cRest • flipPairOp (ε i) (ε j) (slicePair i j α w) := by
      funext ⟨a, b⟩
      change flipYAt ε w (Function.update (Function.update α i a) j b) = _
      simp only [flipYAt]
      rw [hsign_split (Function.update (Function.update α i a) j b) (fun k hki hkj => by
        simp [hki, hkj])]
      simp only [Function.update_of_ne hij, Function.update_self, Pi.smul_apply, smul_eq_mul,
        flipPairOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        slicePair]
      ring
    simp only [flipYAt]
    rw [hsign_split α (fun _ _ _ => rfl)]
    change _ * A (slicePair i j α (flipYAt ε w)) (α i, α j) = _
    rw [hslice_eq, map_smul, Pi.smul_apply, smul_eq_mul]
    change _ = (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      (if ε j = true ∧ α j = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      A (flipPairOp (ε i) (ε j) (slicePair i j α w)) (α i, α j)
    linear_combination (if ε i = true ∧ α i = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      (if ε j = true ∧ α j = some (1 : Fin 3) then (-1 : ℝ) else 1) *
      A (flipPairOp (ε i) (ε j) (slicePair i j α w)) (α i, α j) * hcRest_sq
  have hflipFT : flipPairOp false true = flipSecondYOp := by
    ext w p
    simp only [flipPairOp, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, false_and, ↓reduceIte, one_mul, true_and]
    split_ifs <;> ring
  have hflipFF : flipPairOp false false = 1 := by
    ext w p
    simp [flipPairOp]
  have hflipTF : flipPairOp true false = flipPairOp true true * flipSecondYOp := by
    ext w p
    change (if true = true ∧ p.1 = some (1 : Fin 3) then (-1 : ℝ) else 1) *
        (if false = true ∧ p.2 = some (1 : Fin 3) then (-1 : ℝ) else 1) * w p =
      flipPairOp true true (flipSecondYOp w) p
    simp only [flipPairOp, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, false_and, ↓reduceIte, mul_one, true_and]
    split_ifs <;> ring
  have hflipTT_comm : flipPairOp true true * flipSecondYOp = flipSecondYOp * flipPairOp true true := by
    ext w p
    change flipPairOp true true (flipSecondYOp w) p = flipSecondYOp (flipPairOp true true w) p
    simp only [flipPairOp, flipSecondYOp, flipSecondY, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, true_and]
    split_ifs <;> ring
  have hflipTT_conj : flipPairOp true true * unitaryGen H * flipPairOp true true =
      unitaryGen (-Hᵀ) := flipPairOp_conj_unitaryGen H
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
      _ = unitaryGen H := by rw [flipSecondYOp_mul_self, one_mul, mul_one]
  · simp only [signedPairGen, Bool.bne_true, Bool.bne_false, Bool.not_false, ite_true, hflipTF]
    calc flipPairOp true true * flipSecondYOp * unitaryGen H *
          (flipPairOp true true * flipSecondYOp)
        = (flipSecondYOp * flipPairOp true true) * unitaryGen H *
            (flipPairOp true true * flipSecondYOp) := by rw [hflipTT_comm]
      _ = flipSecondYOp * (flipPairOp true true * unitaryGen H * flipPairOp true true) *
            flipSecondYOp := by simp only [mul_assoc]
      _ = flipSecondYOp * unitaryGen (-Hᵀ) * flipSecondYOp := by rw [hflipTT_conj]
  · simp only [signedPairGen, Bool.bne_true, Bool.bne_false, Bool.not_true, ite_true, hflipTF]
    calc flipPairOp true true * flipSecondYOp * (flipSecondYOp * unitaryGen H * flipSecondYOp) *
          (flipPairOp true true * flipSecondYOp)
        = flipPairOp true true * ((flipSecondYOp * flipSecondYOp) * unitaryGen H) *
            (flipSecondYOp * flipPairOp true true) * flipSecondYOp := by simp only [mul_assoc]
      _ = flipPairOp true true * unitaryGen H * (flipPairOp true true * flipSecondYOp) *
            flipSecondYOp := by rw [flipSecondYOp_mul_self, one_mul, ← hflipTT_comm]
      _ = (flipPairOp true true * unitaryGen H * flipPairOp true true) *
            (flipSecondYOp * flipSecondYOp) := by simp only [mul_assoc]
      _ = unitaryGen (-Hᵀ) := by rw [flipSecondYOp_mul_self, mul_one, hflipTT_conj]
  · simp only [signedPairGen, Bool.bne_true, Bool.not_false, Bool.not_true, ite_true]
    exact hflipTT_conj
  · simp only [signedPairGen, Bool.bne_true, Bool.not_true, Bool.not_false, ite_true]
    calc flipPairOp true true * (flipSecondYOp * unitaryGen H * flipSecondYOp) * flipPairOp true true
        = (flipPairOp true true * flipSecondYOp) * unitaryGen H *
            (flipSecondYOp * flipPairOp true true) := by simp only [mul_assoc]
      _ = (flipSecondYOp * flipPairOp true true) * unitaryGen H *
            (flipPairOp true true * flipSecondYOp) := by rw [hflipTT_comm]
      _ = flipSecondYOp * (flipPairOp true true * unitaryGen H * flipPairOp true true) *
            flipSecondYOp := by simp only [mul_assoc]
      _ = flipSecondYOp * unitaryGen (-Hᵀ) * flipSecondYOp := by rw [hflipTT_conj]

private theorem evN_axis2_nMatrixTable {n : ℕ}
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    evN (fun _ => one + hat (axis 2)) (nMatrixTable M) =
      (2 ^ n : ℝ) * (M (fun _ => 0) (fun _ => 0)).re := by
  have h1 : ∀ i : Fin n, (one + hat (axis 2) : Row (Fin 3)) (none) = 1 := fun _ => by
    simp [one, hat]
  let P0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun x y => if x = (fun _ => 0) ∧ y = (fun _ => 0) then (1 : ℂ) else 0
  have h2 : ∑ α : Fin n → Option (Fin 3),
      ((∏ i : Fin n, (one + hat (axis 2) : Row (Fin 3)) (α i) : ℝ) : ℂ) • pauliProd α =
      ((2 ^ n : ℝ) : ℂ) • P0 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, pauliProd, smul_eq_mul, Complex.ofReal_prod, P0]
    have hprod : ∀ α : Fin n → Option (Fin 3),
        (∏ i : Fin n, ((one + hat (axis 2) : Row (Fin 3)) (α i) : ℂ)) *
          (∏ i : Fin n, pauli (α i) (x i) (y i)) =
        ∏ i : Fin n, ((one + hat (axis 2) : Row (Fin 3)) (α i) : ℂ) * pauli (α i) (x i) (y i) :=
      fun α => (Finset.prod_mul_distrib).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i o =>
      ((one + hat (axis 2) : Row (Fin 3)) o : ℂ) * pauli o (x i) (y i))]
    have hsingle : ∀ i : Fin n,
        ∑ o : Option (Fin 3), ((one + hat (axis 2) : Row (Fin 3)) o : ℂ) * pauli o (x i) (y i) =
          (2 : ℂ) * if x i = 0 ∧ y i = 0 then (1 : ℂ) else 0 := fun i => by
      rw [Fintype.sum_option, Fin.sum_univ_three]
      generalize hxi : x i = a
      generalize hyi : y i = b
      fin_cases a <;> fin_cases b
      · simp [one, hat, axis, pauli]; norm_num
      · simp [one, hat, axis, pauli]
      · simp [one, hat, axis, pauli]
      · simp [one, hat, axis, pauli]
    simp_rw [hsingle, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    · push_cast; rfl
    · by_cases hxy : x = (fun _ => 0) ∧ y = (fun _ => 0)
      · dsimp only
        rw [ite_eq_left hxy]
        refine Finset.prod_eq_one fun i _ => by simp [hxy.1, hxy.2]
      · dsimp only
        rw [ite_eq_right hxy]
        have hex : ∃ i : Fin n, ¬(x i = 0 ∧ y i = 0) := by
          by_contra hall
          push Not at hall
          apply hxy
          exact ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [evN_apply]
  have hre : (∑ α : Fin n → Option (Fin 3),
      (∏ i : Fin n, (one + hat (axis 2) : Row (Fin 3)) (α i)) * (pauliProd α * M).trace.re) =
      (((∑ α : Fin n → Option (Fin 3),
        ((∏ i : Fin n, (one + hat (axis 2) : Row (Fin 3)) (α i) : ℝ) : ℂ) • pauliProd α) *
          M).trace).re := by
    rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  simp only [nMatrixTable]
  rw [hre, h2, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have htr : (P0 * M).trace = M (fun _ => 0) (fun _ => 0) := by
    change ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2, P0 x y * M y x = M (fun _ => 0) (fun _ => 0)
    rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
    · rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
      · simp [P0]
      · intro y _ hy; simp [P0, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [P0, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr]

private theorem oddTriangleBad_eval
    (ρ0 U1 U2 U3 U4 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
    (hρ0_def : ∀ x y, ρ0 x y = ∏ i : Fin 3, bloch (axis 2) (x i) (y i))
    (hU1_def : U1 =
      phase (embedPairMatrix (0 : Fin 3) (1 : Fin 3) (pauli (some 0) ⊗ₖ pauli none)) (Real.pi / 2))
    (hU2_def : U2 =
      phase (embedPairMatrix (0 : Fin 3) (1 : Fin 3) (pauli (some 0) ⊗ₖ pauli (some 1)))
        (Real.pi / 4))
    (hU3_def : U3 =
      phase (embedPairMatrix (1 : Fin 3) (2 : Fin 3)
        (fun p q => if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0)) (Real.pi / 2))
    (hU4_def : U4 =
      phase (embedPairMatrix (0 : Fin 3) (2 : Fin 3) (pauli (some 0) ⊗ₖ pauli (some 1)))
        (Real.pi / 4)) :
    evN (fun _ => one + hat (axis 2))
      (nMatrixTable (partialTransposeAt ![false, false, true]
        (U4 * partialTransposeAt ![false, false, true]
          (U3 * (U2 * (U1 * ρ0 * U1ᴴ) * U2ᴴ) * U3ᴴ) * U4ᴴ))) = -4 := by
  rw [evN_axis2_nMatrixTable]
  let e : Fin 2 → Fin 2 → Fin 2 → (Fin 3 → Fin 2) → ℂ := fun a b c => Pi.single ![a, b, c] 1
  have h000_eq : (fun _ : Fin 3 => (0 : Fin 2)) = ![0, 0, 0] := by
    funext i; fin_cases i <;> rfl
  have hpt_diag : ∀ M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ,
      partialTransposeAt ![false, false, true] M (fun _ => 0) (fun _ => 0) =
        M (fun _ => 0) (fun _ => 0) := fun M => by
    simp only [partialTransposeAt]
    congr 1 <;> (funext i; fin_cases i <;> rfl)
  rw [hpt_diag]
  have fin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have hbloch2 : ∀ a b : Fin 2, bloch (axis 2) a b = if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> (apply Complex.ext <;> simp [bloch, axis])
  have hρ0 : ρ0 = vecMulVec (e 0 0 0) (star (e 0 0 0)) := by
    ext x y
    rw [hρ0_def]
    simp only [vecMulVec_apply, e, Pi.star_apply, Pi.single_apply, hbloch2]
    by_cases hxy : x = ![0, 0, 0] ∧ y = ![0, 0, 0]
    · rw [ite_eq_left hxy.1, ite_eq_left hxy.2, star_one, mul_one]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hxy.1, hxy.2]
      fin_cases i <;> simp
    · have hex : ∃ i : Fin 3, ¬(x i = 0 ∧ y i = 0) := by
        by_contra hall
        push Not at hall
        apply hxy
        exact ⟨funext fun i => by fin_cases i <;> exact (hall _).1,
          funext fun i => by fin_cases i <;> exact (hall _).2⟩
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      by_cases hx : x = ![0, 0, 0]
      · have hy : y ≠ ![0, 0, 0] := fun hy => hxy ⟨hx, hy⟩
        simp [hx, hy]
      · simp [hx]
  have hconj_vec : ∀ (U : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (v : (Fin 3 → Fin 2) → ℂ),
      U * vecMulVec v (star v) * Uᴴ = vecMulVec (U *ᵥ v) (star (U *ᵥ v)) := fun U v => by
    ext x y
    simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, mulVec,
      dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hmul_e : ∀ (M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (a b c : Fin 2)
      (x : Fin 3 → Fin 2), (M *ᵥ e a b c) x = M x ![a, b, c] := fun M a b c x => by
    simp [mulVec, dotProduct, e, Pi.single_apply]
  have hv1 : U1 *ᵥ e 0 0 0 = Complex.I • e 1 0 0 := by
    ext x
    rw [hmul_e, Pi.smul_apply, smul_eq_mul, hU1_def]
    simp only [phase_quarter, Matrix.smul_apply, smul_eq_mul, embedPairMatrix, e,
      Pi.single_apply]
    have hxe : x = ![1, 0, 0] ↔ x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
    have hcond : (∀ k : Fin 3, k ≠ 0 → k ≠ 1 → x k = ![0, 0, 0] k) ↔ x 2 = 0 := by
      constructor
      · intro h; exact h 2 (by decide) (by decide)
      · intro h k hk0 hk1; fin_cases k
        · exact absurd rfl hk0
        · exact absurd rfl hk1
        · exact h
    rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
      rcases fin2_cases (x 2) with h2 | h2
    all_goals simp [h0, h1, h2, hxe, hcond, pauli, Matrix.kroneckerMap_apply]
  let c4 : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hcos4 : (Real.cos (Real.pi / 4) : ℂ) = c4 := by
    rw [Real.cos_pi_div_four]
  have hsin4 : (Real.sin (Real.pi / 4) : ℂ) = c4 := by
    rw [Real.sin_pi_div_four]
  have hv2 : U2 *ᵥ (U1 *ᵥ e 0 0 0) = (Complex.I * c4) • (e 1 0 0 - e 0 1 0) := by
    rw [hv1, Matrix.mulVec_smul]
    ext x
    rw [Pi.smul_apply, Pi.smul_apply, hmul_e, Pi.sub_apply, hU2_def]
    simp only [phase, hcos4, hsin4, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      embedPairMatrix, e, Pi.single_apply, smul_eq_mul]
    have hxe1 : x = ![1, 0, 0] ↔ x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
    have hxe2 : x = ![0, 1, 0] ↔ x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
    have hcond : (∀ k : Fin 3, k ≠ 0 → k ≠ 1 → x k = ![1, 0, 0] k) ↔ x 2 = 0 := by
      constructor
      · intro h; exact h 2 (by decide) (by decide)
      · intro h k hk0 hk1; fin_cases k
        · exact absurd rfl hk0
        · exact absurd rfl hk1
        · exact h
    rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
      rcases fin2_cases (x 2) with h2 | h2
    all_goals
      simp [h0, h1, h2, hxe1, hxe2, hcond, pauli, Matrix.kroneckerMap_apply]
      first | done | linear_combination Complex.I * c4 * Complex.I_mul_I | ring
  have hv3 : U3 *ᵥ (U2 *ᵥ (U1 *ᵥ e 0 0 0)) = (-c4) • (e 1 0 0 - e 0 0 1) := by
    rw [hv2, Matrix.mulVec_smul, Matrix.mulVec_sub]
    have h1 : U3 *ᵥ e 1 0 0 = Complex.I • e 1 0 0 := by
      ext x
      rw [hmul_e, Pi.smul_apply, smul_eq_mul, hU3_def]
      simp only [phase_quarter, Matrix.smul_apply, smul_eq_mul, embedPairMatrix, e,
        Pi.single_apply]
      have hxe : x = ![1, 0, 0] ↔ x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 := by
        constructor
        · intro h; subst h; simp
        · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
      have hcond : (∀ k : Fin 3, k ≠ 1 → k ≠ 2 → x k = ![1, 0, 0] k) ↔ x 0 = 1 := by
        constructor
        · intro h; exact h 0 (by decide) (by decide)
        · intro h k hk1 hk2; fin_cases k
          · exact h
          · exact absurd rfl hk1
          · exact absurd rfl hk2
      rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
        rcases fin2_cases (x 2) with h2 | h2
      all_goals simp [h0, h1, h2, hxe, hcond]
    have h2 : U3 *ᵥ e 0 1 0 = Complex.I • e 0 0 1 := by
      ext x
      rw [hmul_e, Pi.smul_apply, smul_eq_mul, hU3_def]
      simp only [phase_quarter, Matrix.smul_apply, smul_eq_mul, embedPairMatrix, e,
        Pi.single_apply]
      have hxe : x = ![0, 0, 1] ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1 := by
        constructor
        · intro h; subst h; simp
        · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
      have hcond : (∀ k : Fin 3, k ≠ 1 → k ≠ 2 → x k = ![0, 1, 0] k) ↔ x 0 = 0 := by
        constructor
        · intro h; exact h 0 (by decide) (by decide)
        · intro h k hk1 hk2; fin_cases k
          · exact h
          · exact absurd rfl hk1
          · exact absurd rfl hk2
      rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
        rcases fin2_cases (x 2) with h2 | h2
      all_goals simp [h0, h1, h2, hxe, hcond]
    rw [h1, h2, ← smul_sub, smul_smul]
    congr 1
    linear_combination c4 * Complex.I_mul_I
  have hw4 : U4ᴴ *ᵥ e 0 0 0 = c4 • (e 0 0 0 + e 1 0 1) := by
    have hH4 : IsInvolution (embedPairMatrix (0 : Fin 3) (2 : Fin 3)
        (pauli (some 0) ⊗ₖ pauli (some 1))) := by
      refine embedPairMatrix_involution (by decide) ⟨?_, ?_⟩
      · rw [conjTranspose_kronecker, (pauli_herm (some 0)).eq, (pauli_herm (some 1)).eq]
      · rw [← mul_kronecker_mul]
        have hx2 : pauli (some 0) * pauli (some 0) = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
        have hy2 : pauli (some 1) * pauli (some 1) = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
        rw [hx2, hy2, one_kronecker_one]
    have hU4h : U4ᴴ = phase (embedPairMatrix (0 : Fin 3) (2 : Fin 3)
        (pauli (some 0) ⊗ₖ pauli (some 1))) (-(Real.pi / 4)) := by
      rw [hU4_def, phase_conjTranspose hH4]
    rw [hU4h]
    ext x
    rw [hmul_e, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    simp only [phase, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, hcos4, hsin4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, embedPairMatrix, e, Pi.single_apply,
      smul_eq_mul]
    have hxe0 : x = ![0, 0, 0] ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
    have hxe1 : x = ![1, 0, 1] ↔ x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1 := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
    have hcond : (∀ k : Fin 3, k ≠ 0 → k ≠ 2 → x k = ![0, 0, 0] k) ↔ x 1 = 0 := by
      constructor
      · intro h; exact h 1 (by decide) (by decide)
      · intro h k hk0 hk2; fin_cases k
        · exact absurd rfl hk0
        · exact h
        · exact absurd rfl hk2
    rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
      rcases fin2_cases (x 2) with h2 | h2
    all_goals
      simp [h0, h1, h2, hxe0, hxe1, hcond, pauli, Matrix.kroneckerMap_apply]
      first | done | linear_combination -c4 * Complex.I_mul_I | ring
  have hρ2 : U3 * (U2 * (U1 * ρ0 * U1ᴴ) * U2ᴴ) * U3ᴴ =
      ((1 / 2 : ℝ) : ℂ) • vecMulVec (e 1 0 0 - e 0 0 1) (star (e 1 0 0 - e 0 0 1)) := by
    rw [hρ0, hconj_vec, hconj_vec, hconj_vec, hv3]
    ext x y
    simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, star_smul, star_neg,
      Matrix.smul_apply, smul_eq_mul, c4, Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    calc (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * (e 1 0 0 - e 0 0 1) x) *
          (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((e 1 0 0 - e 0 0 1) y))
        = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
            ((e 1 0 0 - e 0 0 1) x * (starRingEnd ℂ) ((e 1 0 0 - e 0 0 1) y)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * ((e 1 0 0 - e 0 0 1) x *
            (starRingEnd ℂ) ((e 1 0 0 - e 0 0 1) y)) := by rw [hsq]
  rw [hρ2]
  let B : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    partialTransposeAt ![false, false, true]
      (((1 / 2 : ℝ) : ℂ) • vecMulVec (e 1 0 0 - e 0 0 1) (star (e 1 0 0 - e 0 0 1)))
  have hdiag : (U4 * B * U4ᴴ) (fun _ => 0) (fun _ => 0) = star (U4ᴴ *ᵥ e 0 0 0) ⬝ᵥ B *ᵥ (U4ᴴ *ᵥ e 0 0 0) := by
    rw [h000_eq]
    simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
      star_star, Finset.sum_mul, Finset.mul_sum, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  change (2 ^ 3 : ℝ) * ((U4 * B * U4ᴴ) (fun _ => 0) (fun _ => 0)).re = -4
  rw [hdiag, hw4]
  have hquad : star (c4 • (e 0 0 0 + e 1 0 1)) ⬝ᵥ B *ᵥ (c4 • (e 0 0 0 + e 1 0 1)) =
      ((-1 / 2 : ℝ) : ℂ) := by
    have hc4_sq : star c4 * c4 = ((1 / 2 : ℝ) : ℂ) := by
      simp only [c4, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, hc4_sq]
    have hsum : star (e 0 0 0 + e 1 0 1) ⬝ᵥ B *ᵥ (e 0 0 0 + e 1 0 1) =
        B ![0, 0, 0] ![0, 0, 0] + B ![0, 0, 0] ![1, 0, 1] +
          B ![1, 0, 1] ![0, 0, 0] + B ![1, 0, 1] ![1, 0, 1] := by
      simp only [star_add, add_dotProduct, Matrix.mulVec_add, dotProduct_add]
      have hpe : ∀ (a1 b1 c1 a2 b2 c2 : Fin 2),
          star (e a1 b1 c1) ⬝ᵥ B *ᵥ e a2 b2 c2 = B ![a1, b1, c1] ![a2, b2, c2] := by
        intro a1 b1 c1 a2 b2 c2
        simp [dotProduct, hmul_e, e, Pi.single_apply]
      simp_rw [hpe]
      ring
    rw [hsum]
    have hb00 : B ![0, 0, 0] ![0, 0, 0] = 0 := by
      have h1 : (fun i : Fin 3 => if (![false, false, true] : Fin 3 → Bool) i then
          (![0, 0, 0] : Fin 3 → Fin 2) i else ![0, 0, 0] i) = ![0, 0, 0] := by
        funext i; fin_cases i <;> rfl
      have hne1 : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := fun h => by
        have := congrFun h 0; norm_num at this
      have hne2 : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := fun h => by
        have := congrFun h 2; norm_num at this
      simp [B, partialTransposeAt, vecMulVec_apply, e, hne1, hne2]
    have hb11 : B ![1, 0, 1] ![1, 0, 1] = 0 := by
      have hne1 : (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := fun h => by
        have := congrFun h 2; norm_num at this
      have hne2 : (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := fun h => by
        have := congrFun h 0; norm_num at this
      simp [B, partialTransposeAt, vecMulVec_apply, e, hne1, hne2]
    have hb01 : B ![0, 0, 0] ![1, 0, 1] = ((-1 / 2 : ℝ) : ℂ) := by
      have h1 : (fun i : Fin 3 => if (![false, false, true] : Fin 3 → Bool) i then
          (![1, 0, 1] : Fin 3 → Fin 2) i else ![0, 0, 0] i) = ![0, 0, 1] := by
        funext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 3 => if (![false, false, true] : Fin 3 → Bool) i then
          (![0, 0, 0] : Fin 3 → Fin 2) i else ![1, 0, 1] i) = ![1, 0, 0] := by
        funext i; fin_cases i <;> rfl
      have hne : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := fun h => by
        have := congrFun h 0; norm_num at this
      simp only [B, partialTransposeAt, h1, h2, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
        Pi.star_apply, e, Pi.single_apply, hne, Ne.symm hne, ↓reduceIte, smul_eq_mul,
        zero_sub, sub_zero, star_one]
      push_cast
      ring
    have hb10 : B ![1, 0, 1] ![0, 0, 0] = ((-1 / 2 : ℝ) : ℂ) := by
      have h1 : (fun i : Fin 3 => if (![false, false, true] : Fin 3 → Bool) i then
          (![0, 0, 0] : Fin 3 → Fin 2) i else ![1, 0, 1] i) = ![1, 0, 0] := by
        funext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 3 => if (![false, false, true] : Fin 3 → Bool) i then
          (![1, 0, 1] : Fin 3 → Fin 2) i else ![0, 0, 0] i) = ![0, 0, 1] := by
        funext i; fin_cases i <;> rfl
      have hne : (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := fun h => by
        have := congrFun h 0; norm_num at this
      simp only [B, partialTransposeAt, h1, h2, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
        Pi.star_apply, e, Pi.single_apply, hne, Ne.symm hne, ↓reduceIte, smul_eq_mul,
        zero_sub, sub_zero, star_neg, star_one]
      push_cast
      ring
    rw [hb00, hb01, hb10, hb11, smul_eq_mul]
    push_cast
    ring
  rw [hquad, Complex.ofReal_re]
  norm_num

private theorem partialTransposeAt_isHermitian {n : ℕ} (ε : Fin n → Bool)
    {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hM : M.IsHermitian) :
    (partialTransposeAt ε M).IsHermitian := by
  ext x y
  rw [conjTranspose_apply]
  change star (M (fun i => if ε i then x i else y i) (fun i => if ε i then y i else x i)) =
    M (fun i => if ε i then y i else x i) (fun i => if ε i then x i else y i)
  have h := congrFun (congrFun hM.eq (fun i => if ε i then y i else x i))
    (fun i => if ε i then x i else y i)
  simpa [conjTranspose_apply] using h

theorem no_odd_transposed_triangle {K : Set (NTable 3)} (hK : NChanceTables 3 K)
    (s01 s12 s02 : Bool)
    (h01 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair (0 : Fin 3) (1 : Fin 3) (signedPairGen s01 H)))
    (h12 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair (1 : Fin 3) (2 : Fin 3) (signedPairGen s12 H)))
    (h02 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K (liftPair (0 : Fin 3) (2 : Fin 3) (signedPairGen s02 H))) :
    xor (xor s01 s12) s02 = false := by
  by_contra hodd
  have hodd_true : xor (xor s01 s12) s02 = true := by
    cases h : xor (xor s01 s12) s02
    · exact absurd h hodd
    · rfl
  let ε : Fin 3 → Bool := ![s01, false, s12]
  let K' : Set (NTable 3) := flipYAt ε '' K
  have hK' : NChanceTables 3 K' := nChanceTables_flipYAt hK ε
  have hK'01 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K' (liftPair (0 : Fin 3) (1 : Fin 3) (unitaryGen H)) := by
    intro H hH
    let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := if s01 then -Hᵀ else H
    have hH₀ : H₀.IsHermitian := by
      cases s01
      · exact hH
      · simp only [H₀, ite_true]
        ext p q
        simpa [conjTranspose_apply, transpose_apply] using
          congrArg (fun z => -z) (congrFun (congrFun hH.eq q) p)
    have hk := keeps_flipYAt_image ε (h01 H₀ hH₀)
    rw [flipYAt_conj_liftPair_signedPairGen (by decide)] at hk
    have hs : xor (xor s01 (ε 0)) (ε 1) = false := by simp [ε]
    have hback : (if ε 0 then -H₀ᵀ else H₀) = H := by
      cases s01 <;> simp [ε, H₀]
    simpa [hs, hback, signedPairGen] using hk
  have hK'12 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K' (liftPair (1 : Fin 3) (2 : Fin 3) (unitaryGen H)) := by
    intro H hH
    have hk := keeps_flipYAt_image ε (h12 H hH)
    rw [flipYAt_conj_liftPair_signedPairGen (by decide)] at hk
    have hs : xor (xor s12 (ε 1)) (ε 2) = false := by simp [ε]
    have hback : (if ε 1 then -Hᵀ else H) = H := by simp [ε]
    simpa [hs, hback, signedPairGen] using hk
  have hK'02 : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps K' (liftPair (0 : Fin 3) (2 : Fin 3) (signedPairGen true H)) := by
    intro H hH
    let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := if s01 then -Hᵀ else H
    have hH₀ : H₀.IsHermitian := by
      cases s01
      · exact hH
      · simp only [H₀, ite_true]
        ext p q
        simpa [conjTranspose_apply, transpose_apply] using
          congrArg (fun z => -z) (congrFun (congrFun hH.eq q) p)
    have hk := keeps_flipYAt_image ε (h02 H₀ hH₀)
    rw [flipYAt_conj_liftPair_signedPairGen (by decide)] at hk
    have hs : xor (xor s02 (ε 0)) (ε 2) = true := by
      cases s01 <;> cases s12 <;> cases s02 <;> simp [ε] at hodd_true ⊢
    have hback : (if ε 0 then -H₀ᵀ else H₀) = H := by
      cases s01 <;> simp [ε, H₀]
    simpa [hs, hback] using hk
  let ρ0 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    fun x y => ∏ i : Fin 3, bloch (axis 2) (x i) (y i)
  have hρ0_herm : ρ0.IsHermitian := by
    ext x y
    change star (∏ i : Fin 3, bloch (axis 2) (y i) (x i)) = ∏ i : Fin 3, bloch (axis 2) (x i) (y i)
    rw [star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hb : (bloch (axis 2)).IsHermitian := (bloch_mem (by simp)).1.1
    simpa [conjTranspose_apply] using congrFun (congrFun hb.eq (x i)) (y i)
  have hρ0_mem : nMatrixTable ρ0 ∈ K' := by
    have htab : nMatrixTable ρ0 = tensN (fun _ : Fin 3 => one + hat (axis 2)) := by
      funext α
      simp only [nMatrixTable, tensN]
      have htr : (pauliProd α * ρ0).trace = ∏ i : Fin 3, (pauli (α i) * bloch (axis 2)).trace := by
        change ∑ x : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
            (∏ i : Fin 3, pauli (α i) (x i) (y i)) * (∏ i : Fin 3, bloch (axis 2) (y i) (x i)) =
          ∏ i : Fin 3, ∑ a : Fin 2, (pauli (α i) * bloch (axis 2)) a a
        have h1 : ∀ x : Fin 3 → Fin 2,
            (∑ y : Fin 3 → Fin 2, (∏ i : Fin 3, pauli (α i) (x i) (y i)) *
              (∏ i : Fin 3, bloch (axis 2) (y i) (x i))) =
            ∏ i : Fin 3, (pauli (α i) * bloch (axis 2)) (x i) (x i) := fun x => by
          have hm : ∀ y : Fin 3 → Fin 2,
              (∏ i : Fin 3, pauli (α i) (x i) (y i)) * (∏ i : Fin 3, bloch (axis 2) (y i) (x i)) =
              ∏ i : Fin 3, pauli (α i) (x i) (y i) * bloch (axis 2) (y i) (x i) :=
            fun y => (Finset.prod_mul_distrib).symm
          simp_rw [hm]
          rw [← Fintype.prod_sum (fun i b => pauli (α i) (x i) b * bloch (axis 2) b (x i))]
          rfl
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun i a => (pauli (α i) * bloch (axis 2)) a a)]
      have hsingle : ∀ o : Option (Fin 3),
          (pauli o * bloch (axis 2)).trace = (((one + hat (axis 2) : Row (Fin 3)) o : ℝ) : ℂ) := by
        intro o
        rcases o with _ | k
        · apply Complex.ext <;> simp [pauli, bloch, axis, one, hat, trace_fin_two]
        · fin_cases k <;> (apply Complex.ext <;> simp [pauli, bloch, axis, one, hat, trace_fin_two])
      rw [htr]
      simp_rw [hsingle]
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    rw [htab]
    exact hK'.product_mem (fun _ => axis 2) (fun _ => by simp)
  let H1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauli (some 0) ⊗ₖ pauli none
  let H2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauli (some 0) ⊗ₖ pauli (some 1)
  let swapMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  have hpx2 : pauli (some 0) * pauli (some 0) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
  have hpy2 : pauli (some 1) * pauli (some 1) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
  have hH1_inv : IsInvolution H1 :=
    ⟨by rw [conjTranspose_kronecker, (pauli_herm (some 0)).eq, (pauli_herm none).eq],
     by rw [← mul_kronecker_mul, hpx2, show pauli none = 1 from rfl, Matrix.mul_one,
       one_kronecker_one]⟩
  have hH2_inv : IsInvolution H2 :=
    ⟨by rw [conjTranspose_kronecker, (pauli_herm (some 0)).eq, (pauli_herm (some 1)).eq],
     by rw [← mul_kronecker_mul, hpx2, hpy2, one_kronecker_one]⟩
  have hSw_inv : IsInvolution swapMat := by
    refine ⟨?_, ?_⟩
    · ext ⟨a, b⟩ ⟨c, d⟩
      rw [conjTranspose_apply]
      dsimp only [swapMat]
      by_cases h : c = b ∧ d = a
      · rw [ite_eq_left h, ite_eq_left ⟨h.2.symm, h.1.symm⟩, star_one]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), star_zero]
    · ext ⟨a, b⟩ ⟨c, d⟩
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [swapMat]
      rw [Finset.sum_eq_single (b, a)]
      · simp [and_comm, Prod.mk.injEq]
      · rintro ⟨r, s⟩ _ hne
        have h1 : ¬(a = s ∧ b = r) := fun h => hne (Prod.ext h.2.symm h.1.symm)
        rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  let U1 := phase (embedPairMatrix (0 : Fin 3) (1 : Fin 3) H1) (Real.pi / 2)
  let U2 := phase (embedPairMatrix (0 : Fin 3) (1 : Fin 3) H2) (Real.pi / 4)
  let U3 := phase (embedPairMatrix (1 : Fin 3) (2 : Fin 3) swapMat) (Real.pi / 2)
  let U4 := phase (embedPairMatrix (0 : Fin 3) (2 : Fin 3) H2) (Real.pi / 4)
  have hE1 := embedPairMatrix_involution (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) hH1_inv
  have hE2 := embedPairMatrix_involution (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) hH2_inv
  have hE3 := embedPairMatrix_involution (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) hSw_inv
  have hE4 := embedPairMatrix_involution (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) hH2_inv
  have hconj_herm : ∀ (U M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ),
      M.IsHermitian → (U * M * Uᴴ).IsHermitian := fun U M hM => by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq,
      Matrix.mul_assoc]
  have hstep1 : nMatrixTable (U1 * ρ0 * U1ᴴ) ∈ K' := by
    have hk := hK'01 H1 hH1_inv.hermitian
    rw [liftPair_unitaryGen (by decide)] at hk
    rw [← exp_nUnitaryGen_phase hE1 hρ0_herm (Real.pi / 2)]
    exact hk (Real.pi / 2) _ hρ0_mem
  have hstep2 : nMatrixTable (U2 * (U1 * ρ0 * U1ᴴ) * U2ᴴ) ∈ K' := by
    have hk := hK'01 H2 hH2_inv.hermitian
    rw [liftPair_unitaryGen (by decide)] at hk
    rw [← exp_nUnitaryGen_phase hE2 (hconj_herm U1 ρ0 hρ0_herm) (Real.pi / 4)]
    exact hk (Real.pi / 4) _ hstep1
  let ρ2 := U3 * (U2 * (U1 * ρ0 * U1ᴴ) * U2ᴴ) * U3ᴴ
  have hρ2_herm : ρ2.IsHermitian :=
    hconj_herm U3 _ (hconj_herm U2 _ (hconj_herm U1 ρ0 hρ0_herm))
  have hstep3 : nMatrixTable ρ2 ∈ K' := by
    have hk := hK'12 swapMat hSw_inv.hermitian
    rw [liftPair_unitaryGen (by decide)] at hk
    rw [← exp_nUnitaryGen_phase hE3 (hconj_herm U2 _ (hconj_herm U1 ρ0 hρ0_herm)) (Real.pi / 2)]
    exact hk (Real.pi / 2) _ hstep2
  let ε2 : Fin 3 → Bool := ![false, false, true]
  have hstep4 : nMatrixTable (partialTransposeAt ε2 (U4 * partialTransposeAt ε2 ρ2 * U4ᴴ)) ∈ K' := by
    have hk := hK'02 H2 hH2_inv.hermitian
    have hk2 := keeps_flipYAt_image ε2 hk
    rw [flipYAt_conj_liftPair_signedPairGen (by decide)] at hk2
    have hsimp : xor (xor true (ε2 0)) (ε2 2) = false := by decide
    have hback : (if ε2 0 then -H2ᵀ else H2) = H2 := by simp [ε2]
    simp only [hsimp, hback, signedPairGen, Bool.false_eq_true, ↓reduceIte] at hk2
    rw [liftPair_unitaryGen (by decide)] at hk2
    have hpt_mem : nMatrixTable (partialTransposeAt ε2 ρ2) ∈ flipYAt ε2 '' K' := by
      rw [nMatrixTable_partialTransposeAt]
      exact ⟨nMatrixTable ρ2, hstep3, rfl⟩
    have hpt_herm : (partialTransposeAt ε2 ρ2).IsHermitian :=
      partialTransposeAt_isHermitian ε2 hρ2_herm
    have hrot : nMatrixTable (U4 * partialTransposeAt ε2 ρ2 * U4ᴴ) ∈ flipYAt ε2 '' K' := by
      rw [← exp_nUnitaryGen_phase hE4 hpt_herm (Real.pi / 4)]
      exact hk2 (Real.pi / 4) _ hpt_mem
    rcases hrot with ⟨w, hw, heq⟩
    rw [nMatrixTable_partialTransposeAt, ← heq, flipYAt_involutive]
    exact hw
  have hnn := hK'.chance _ hstep4 (fun _ => axis 2) (fun _ => by simp)
  have hval := oddTriangleBad_eval ρ0 U1 U2 U3 U4 (fun _ _ => rfl) rfl rfl rfl rfl
  have hmatch : partialTransposeAt ε2 (U4 * partialTransposeAt ε2 ρ2 * U4ᴴ) =
      partialTransposeAt ![false, false, true]
        (U4 * partialTransposeAt ![false, false, true]
          (U3 * (U2 * (U1 * ρ0 * U1ᴴ) * U2ᴴ) * U3ᴴ) * U4ᴴ) := by
    dsimp only [ε2, ρ2]
  rw [hmatch] at hnn
  rw [hval] at hnn
  norm_num at hnn

private noncomputable def marginalTriple {n : ℕ} (i j k : Fin n) : NTable n →L[ℝ] NTable 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w α => w (fun l => if l = i then α 0 else if l = j then α 1
        else if l = k then α 2 else none)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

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
  let M : NTable n →L[ℝ] NTable 3 := marginalTriple i j k
  let K3 : Set (NTable 3) := closure (M '' K)
  have hM_ev : ∀ (u : Fin 3 → Row (Fin 3)) (w : NTable n),
      evN u (M w) =
        evN (fun l : Fin n => if l = i then u 0 else if l = j then u 1
          else if l = k then u 2 else one) w := by
    intro u w
    simp only [evN_apply]
    let f : (Fin 3 → Option (Fin 3)) → (Fin n → Option (Fin 3)) :=
      fun α l => if l = i then α 0 else if l = j then α 1 else if l = k then α 2 else none
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        rw [← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) _
          (Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩⟩)]
        have hrest : ∏ l ∈ ((Finset.univ.erase i).erase j).erase k,
            (if l = i then u 0 else if l = j then u 1 else if l = k then u 2 else one) (f α l) =
            1 := by
          refine Finset.prod_eq_one fun l hl => ?_
          have hlk : l ≠ k := (Finset.mem_erase.1 hl).1
          have hlj : l ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
          have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).2).1
          simp [f, hli, hlj, hlk, one]
        rw [hrest, mul_one, Fin.prod_univ_three]
        simp [f, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
        ring
      · intro α _ β _ hαβ
        funext r
        fin_cases r
        · simpa [f] using congrFun hαβ i
        · simpa [f, Ne.symm hij] using congrFun hαβ j
        · simpa [f, Ne.symm hik, Ne.symm hjk] using congrFun hαβ k
    · intro β _ hβ
      have hex : ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ β l ≠ none := by
        by_contra hall
        push Not at hall
        apply hβ
        refine Finset.mem_image.2 ⟨![β i, β j, β k], Finset.mem_univ _, ?_⟩
        funext l
        by_cases hli : l = i
        · subst hli; simp [f]
        · by_cases hlj : l = j
          · subst hlj; simp [f, hli]
          · by_cases hlk : l = k
            · subst hlk; simp [f, hli, hlj]
            · simp [f, hli, hlj, hlk, hall l hli hlj hlk]
      obtain ⟨l, hli, hlj, hlk, hlβ⟩ := hex
      have hzero : ∏ m : Fin n,
          (if m = i then u 0 else if m = j then u 1 else if m = k then u 2 else one) (β m) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
        simp only [hli, hlj, hlk, ite_false, one]
        rcases hβl : β l with _ | a
        · exact absurd hβl hlβ
        · rfl
      rw [hzero, zero_mul]
  have hK3 : NChanceTables 3 K3 := by
    refine ⟨isClosed_closure, ?_, ?_, ?_⟩
    · intro x hx
      let x' : Fin n → E 3 := fun l => if l = i then x 0 else if l = j then x 1
        else if l = k then x 2 else 0
      have hx' : ∀ l, ‖x' l‖ ≤ 1 := fun l => by
        dsimp only [x']; split_ifs <;> simp [hx]
      refine subset_closure ⟨tensN (fun l => one + hat (x' l)), hK.product_mem x' hx', ?_⟩
      funext α
      simp only [M, marginalTriple, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, tensN]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      rw [← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) _
        (Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩⟩)]
      have hrest : ∏ l ∈ ((Finset.univ.erase i).erase j).erase k,
          ((one + hat (x' l) : Row (Fin 3))
            (if l = i then α 0 else if l = j then α 1 else if l = k then α 2 else none)) = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        have hlk : l ≠ k := (Finset.mem_erase.1 hl).1
        have hlj : l ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
        have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).2).1
        simp [hli, hlj, hlk, one, hat]
      rw [hrest, mul_one, Fin.prod_univ_three]
      simp [x', Ne.symm hij, Ne.symm hik, Ne.symm hjk]
      ring
    · intro w hw
      have hcl : IsClosed {z : NTable 3 | evN (fun _ => one) z = 1} :=
        isClosed_eq (evN (fun _ => one)).continuous continuous_const
      refine closure_minimal ?_ hcl hw
      rintro _ ⟨v, hv, rfl⟩
      change evN (fun _ => one) (M v) = 1
      rw [hM_ev]
      have heq : (fun l : Fin n => if l = i then (one : Row (Fin 3))
          else if l = j then one else if l = k then one else one) = fun _ => one := by
        funext l; split_ifs <;> rfl
      rw [heq]
      exact hK.total v hv
    · intro w hw u hu
      have hcl : IsClosed {z : NTable 3 | 0 ≤ evN (fun r => one + hat (u r)) z} :=
        isClosed_le continuous_const (evN (fun r => one + hat (u r))).continuous
      refine closure_minimal ?_ hcl hw
      rintro _ ⟨v, hv, rfl⟩
      change 0 ≤ evN (fun r => one + hat (u r)) (M v)
      rw [hM_ev]
      let u0 : Fin n → E 3 := fun l => if l = i then u 0 else if l = j then u 1
        else if l = k then u 2 else axis 0
      have hpos : ∀ (s : Finset (Fin n)) (f : Fin n → E 3), (∀ l, ‖f l‖ = 1) →
          0 ≤ evN (fun l : Fin n => if l ∈ s then one else one + hat (f l)) v := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro f hf
          simpa using hK.chance v hv f hf
        | @insert m s hm ih =>
          intro f hf
          have h1 := ih f hf
          have h2 := ih (Function.update f m (-f m)) (fun l => by
            by_cases hlm : l = m
            · subst hlm; simp [hf l]
            · simp [hlm, hf l])
          have havg : 2 * evN (fun l => if l ∈ insert m s then one else one + hat (f l)) v =
              evN (fun l => if l ∈ s then one else one + hat (f l)) v +
              evN (fun l => if l ∈ s then one else one + hat (Function.update f m (-f m) l)) v := by
            simp only [evN_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← add_mul, ← mul_assoc]
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
            have hr1 : ∏ l ∈ Finset.univ.erase m,
                (if l ∈ insert m s then one else one + hat (f l)) (α l) =
                ∏ l ∈ Finset.univ.erase m, (if l ∈ s then one else one + hat (f l)) (α l) :=
              Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.1 hl).1]
            have hr2 : ∏ l ∈ Finset.univ.erase m,
                (if l ∈ s then one else one + hat (Function.update f m (-f m) l)) (α l) =
                ∏ l ∈ Finset.univ.erase m, (if l ∈ s then one else one + hat (f l)) (α l) :=
              Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.1 hl).1]
            rw [hr1, hr2]
            have hm_add : (one + hat (f m) : Row (Fin 3)) (α m) +
                (one + hat (-f m) : Row (Fin 3)) (α m) = 2 * (one : Row (Fin 3)) (α m) := by
              rcases α m with _ | r
              · simp [one, hat]; norm_num
              · simp [one, hat, map_neg]
            simp only [Finset.mem_insert_self, hm, ite_true, ite_false, Function.update_self]
            linear_combination (∏ l ∈ Finset.univ.erase m,
              (if l ∈ s then one else one + hat (f l)) (α l)) * hm_add.symm
          linarith
      have hall := hpos (((Finset.univ.erase i).erase j).erase k) u0
        (fun l => by dsimp only [u0]; split_ifs <;> simp [hu])
      have hsame : (fun l : Fin n =>
          if l ∈ ((Finset.univ.erase i).erase j).erase k then one else one + hat (u0 l)) =
          fun l => if l = i then one + hat (u 0) else if l = j then one + hat (u 1)
          else if l = k then one + hat (u 2) else one := by
        funext l
        by_cases hli : l = i
        · subst hli; simp [u0, Finset.mem_erase]
        · by_cases hlj : l = j
          · subst hlj; simp [u0, hli, Finset.mem_erase]
          · by_cases hlk : l = k
            · subst hlk; simp [u0, hli, hlj, Finset.mem_erase]
            · simp [hli, hlj, hlk, Finset.mem_erase, Finset.mem_univ]
      rwa [hsame] at hall
  have hM_comm : ∀ (p q : Fin n) (a b : Fin 3) (A : Table (Fin 3) →L[ℝ] Table (Fin 3)),
      p ≠ q → a ≠ b →
      (p = i ∧ a = 0 ∨ p = j ∧ a = 1 ∨ p = k ∧ a = 2) →
      (q = i ∧ b = 0 ∨ q = j ∧ b = 1 ∨ q = k ∧ b = 2) →
      M ∘L liftPair p q A = liftPair a b A ∘L M := by
    intro p q a b A hpq hab hp hq
    ext w α
    change A (slicePair p q (fun l => if l = i then α 0 else if l = j then α 1
        else if l = k then α 2 else none) w)
      ((if p = i then α 0 else if p = j then α 1 else if p = k then α 2 else none),
       (if q = i then α 0 else if q = j then α 1 else if q = k then α 2 else none)) =
      A (slicePair a b α (M w)) (α a, α b)
    have hpt : (if p = i then α 0 else if p = j then α 1 else if p = k then α 2 else none) = α a := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [Ne.symm hij]
      · simp [Ne.symm hik, Ne.symm hjk]
    have hqt : (if q = i then α 0 else if q = j then α 1 else if q = k then α 2 else none) = α b := by
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [Ne.symm hij]
      · simp [Ne.symm hik, Ne.symm hjk]
    have hslice : slicePair p q (fun l => if l = i then α 0 else if l = j then α 1
        else if l = k then α 2 else none) w = slicePair a b α (M w) := by
      let t : Fin 3 → Fin n := ![i, j, k]
      have ht_inj : Function.Injective t := by
        intro r s hrs
        fin_cases r <;> fin_cases s <;>
          simp [t, hij, hjk, hik, Ne.symm hij, Ne.symm hjk, Ne.symm hik] at hrs ⊢
      have hpa : t a = p := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hqb : t b = q := by
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hval : ∀ (β : Fin 3 → Option (Fin 3)) (r : Fin 3),
          (if t r = i then β 0 else if t r = j then β 1 else if t r = k then β 2 else none) =
            β r := fun β r => by
        fin_cases r <;> simp [t, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
      funext ⟨c, d⟩
      simp only [slicePair, M, marginalTriple, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      funext l
      by_cases hlq : l = q
      · subst hlq
        rw [Function.update_self, ← hqb, hval, Function.update_self]
      · by_cases hlp : l = p
        · subst hlp
          rw [Function.update_of_ne hlq, Function.update_self, ← hpa, hval,
            Function.update_of_ne hab, Function.update_self]
        · rw [Function.update_of_ne hlq, Function.update_of_ne hlp]
          by_cases hli : l = i
          · subst hli
            have ha0 : (0 : Fin 3) ≠ a := fun h => hlp (by rw [← hpa, ← h]; rfl)
            have hb0 : (0 : Fin 3) ≠ b := fun h => hlq (by rw [← hqb, ← h]; rfl)
            simp [ha0, hb0]
          · by_cases hlj : l = j
            · subst hlj
              have ha1 : (1 : Fin 3) ≠ a := fun h => hlp (by rw [← hpa, ← h]; rfl)
              have hb1 : (1 : Fin 3) ≠ b := fun h => hlq (by rw [← hqb, ← h]; rfl)
              simp [hli, ha1, hb1]
            · by_cases hlk : l = k
              · subst hlk
                have ha2 : (2 : Fin 3) ≠ a := fun h => hlp (by rw [← hpa, ← h]; rfl)
                have hb2 : (2 : Fin 3) ≠ b := fun h => hlq (by rw [← hqb, ← h]; rfl)
                simp [hli, hlj, ha2, hb2]
              · simp [hli, hlj, hlk]
    rw [hpt, hqt, hslice]
  have hkeep_push : ∀ (X : NTable n →L[ℝ] NTable n) (Y : NTable 3 →L[ℝ] NTable 3),
      M ∘L X = Y ∘L M → Keeps K X → Keeps K3 Y := by
    intro X Y hcomm hKX t
    have hexp : ∀ w : NTable n, M (exp (t • X) w) = exp (t • Y) (M w) := by
      intro w
      let _ : NormedAlgebra ℚ (NTable n →L[ℝ] NTable n) := NormedAlgebra.restrictScalars ℚ ℝ _
      let _ : NormedAlgebra ℚ (NTable 3 →L[ℝ] NTable 3) := NormedAlgebra.restrictScalars ℚ ℝ _
      let g : ℝ → NTable 3 := fun s => M (exp (s • X) w)
      let f : ℝ → NTable 3 := fun s => exp (s • -Y) (g s)
      have hg : ∀ s, HasDerivAt g (Y (g s)) s := fun s => by
        have h1 := M.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_apply X w s)
        refine h1.congr_deriv ?_
        exact congrArg (fun L : NTable n →L[ℝ] NTable 3 => L (exp (s • X) w)) hcomm
      have hf : ∀ s, HasDerivAt f 0 s := fun s => by
        have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y) s
        refine (HasDerivAt.clm_apply h1 (hg s)).congr_deriv ?_
        simp
      have hf0 : f t = f 0 := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
        (fun s => (hf s).deriv) t 0
      have hinv : exp (t • Y) * exp (t • -Y) = 1 := by
        rw [smul_neg, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
      have h3 : exp (t • Y) (f t) = g t := by
        simp only [f]
        rw [← mul_apply_eq_comp, hinv]
        rfl
      rw [hf0] at h3
      simpa [f, g] using h3.symm
    have hmap : Set.MapsTo (exp (t • Y) : NTable 3 →L[ℝ] NTable 3) (M '' K) (M '' K) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨exp (t • X) w, hKX t w hw, hexp w⟩
    exact hmap.closure (exp (t • Y) : NTable 3 →L[ℝ] NTable 3).continuous
  exact no_odd_transposed_triangle hK3 sij sjk sik
    (fun H hH => hkeep_push _ _
      (hM_comm i j 0 1 _ hij (by decide) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (h1 H hH))
    (fun H hH => hkeep_push _ _
      (hM_comm j k 1 2 _ hjk (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      (h2 H hH))
    (fun H hH => hkeep_push _ _
      (hM_comm i k 0 2 _ hik (by decide) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      (h3 H hH))

private theorem ReadByNParts.table_total {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ρ : P.states) :
    R.table ρ (fun _ => none) = 1 := by
  simp only [ReadByNParts.table]
  rw [Finset.sum_eq_single (fun _ : Fin n => false)]
  · have hq : (fun _ : Fin n => choiceQ none false) = fun _ => Question.always (ball 3) := rfl
    simp [choiceCoeff, hq, R.joint_always]
  · intro b _ hb
    have hex : ∃ i : Fin n, b i = true := by
      by_contra hall
      push Not at hall
      exact hb (funext fun i => Bool.eq_false_iff.2 (hall i))
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [choiceCoeff, hi]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ReadByNParts.table_mix {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (ρ₁ ρ₂ : P.states)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    R.table (P.mix ρ₁ ρ₂ a b ha hb hab) = a • R.table ρ₁ + b • R.table ρ₂ := by
  funext α
  simp only [ReadByNParts.table, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Question.yes_mix,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun f _ => by ring

private theorem evN_one_eq {n : ℕ} (w : NTable n) :
    evN (fun _ => one) w = w (fun _ => none) := by
  rw [evN_apply, Finset.sum_eq_single (fun _ : Fin n => (none : Option (Fin 3)))]
  · simp [one]
  · intro α _ hα
    have hex : ∃ i : Fin n, α i ≠ none := by
      by_contra hall; push Not at hall; exact hα (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rcases h : α i with _ | a
          · exact absurd h hi
          · simp [one]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ReadByNParts.nChanceTables {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) :
    NChanceTables n (closure (Set.range R.table)) where
  closed := isClosed_closure
  product_mem x hx := subset_closure
    ⟨R.prod fun i => ⟨x i, mem_closedBall_zero_iff.2 (hx i)⟩, R.table_prod _⟩
  total w hw := by
    have hc : IsClosed {z : NTable n | evN (fun _ => one) z = 1} :=
      isClosed_eq (evN (fun _ => one)).continuous continuous_const
    exact closure_minimal (by rintro _ ⟨ρ, rfl⟩; rw [Set.mem_ofPred_eq, evN_one_eq]; exact R.table_total ρ)
      hc hw
  chance w hw v hv := by
    have hc : IsClosed {w : NTable n | 0 ≤ evN (fun i => one + hat (v i)) w} :=
      isClosed_le continuous_const (evN (fun i => one + hat (v i))).continuous
    refine closure_minimal (fun _ hmem => ?_) hc hw
    rcases hmem with ⟨ρ, rfl⟩
    have hq := (R.joint (fun i => ReadByParts.facing (v i) (hv i))).nonneg ρ
    have hrow : ∀ i ω, (ReadByParts.facing (v i) (hv i)).yes ω =
        dot ((1 / 2 : ℝ) • (one + hat (v i))) (stateRow ω) :=
      fun i => ReadByParts.facing_row (v i) (hv i)
    rw [R.joint_eq ρ _ _ hrow] at hq
    have hscale : evN (fun i => (1 / 2 : ℝ) • (one + hat (v i))) (R.table ρ) =
        (1 / 2 : ℝ) ^ n * evN (fun i => one + hat (v i)) (R.table ρ) := by
      simp only [evN_apply, Finset.mul_sum]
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

private theorem tensN_update_zero {n : ℕ} (ζ : Fin n → Row (Fin 3)) (i : Fin n) :
    tensN (Function.update ζ i 0) = 0 := by
  funext α
  simp only [tensN, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem tensN_update_add {n : ℕ} (ζ : Fin n → Row (Fin 3)) (i : Fin n)
    (x y : Row (Fin 3)) :
    tensN (Function.update ζ i (x + y)) =
      tensN (Function.update ζ i x) + tensN (Function.update ζ i y) := by
  funext α
  simp only [tensN, Pi.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hr : ∀ z : Row (Fin 3),
      ∏ k ∈ Finset.univ.erase i, Function.update ζ i z k (α k) =
        ∏ k ∈ Finset.univ.erase i, ζ k (α k) := fun z =>
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
  simp only [hr, Function.update_self, Pi.add_apply]
  ring

private theorem tensN_update_smul {n : ℕ} (ζ : Fin n → Row (Fin 3)) (i : Fin n)
    (a : ℝ) (x : Row (Fin 3)) :
    tensN (Function.update ζ i (a • x)) = a • tensN (Function.update ζ i x) := by
  funext α
  simp only [tensN, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hr : ∀ z : Row (Fin 3),
      ∏ k ∈ Finset.univ.erase i, Function.update ζ i z k (α k) =
        ∏ k ∈ Finset.univ.erase i, ζ k (α k) := fun z =>
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
  simp only [hr, Function.update_self, Pi.smul_apply, smul_eq_mul]
  ring

private theorem span_tensN_stateRow (n : ℕ) :
    Submodule.span ℝ
      (Set.range fun ωs : Fin n → (ball 3).states => tensN fun i => stateRow (ωs i)) = ⊤ := by
  let S := Submodule.span ℝ
    (Set.range fun ωs : Fin n → (ball 3).states => tensN fun i => stateRow (ωs i))
  have haux : ∀ k : ℕ, k ≤ n → ∀ ζ : Fin n → Row (Fin 3),
      (∀ l : Fin n, k ≤ l.val → ∃ ω : (ball 3).states, ζ l = stateRow ω) →
      tensN ζ ∈ S := by
    intro k
    induction k with
    | zero =>
      intro _ ζ hζ
      choose ωs hωs using fun l : Fin n => hζ l (Nat.zero_le _)
      have heq : tensN ζ = tensN fun l => stateRow (ωs l) := by
        funext α; simp only [tensN]; exact Finset.prod_congr rfl fun l _ => by rw [hωs l]
      rw [heq]
      exact Submodule.subset_span ⟨ωs, rfl⟩
    | succ k ih =>
      intro hk ζ hζ
      let i : Fin n := ⟨k, by omega⟩
      have hζi : ζ i ∈ Submodule.span ℝ (Set.range (stateRow (k := 3))) :=
        (span_stateRow (k := 3)) ▸ Submodule.mem_top
      have hupd : ∀ x ∈ Submodule.span ℝ (Set.range (stateRow (k := 3))),
          tensN (Function.update ζ i x) ∈ S := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨ω, rfl⟩ := hy
          refine ih (by omega) (Function.update ζ i (stateRow ω)) fun l hl => ?_
          by_cases hli : l = i
          · subst hli; exact ⟨ω, by simp⟩
          · rw [Function.update_of_ne hli]
            have hlt : k + 1 ≤ l.val := by
              have hne : l.val ≠ k := fun h => hli (Fin.ext h)
              omega
            exact hζ l hlt
        | zero => rw [tensN_update_zero]; exact Submodule.zero_mem _
        | add y z _ _ hy hz => rw [tensN_update_add]; exact Submodule.add_mem _ hy hz
        | smul a y _ hy => rw [tensN_update_smul]; exact Submodule.smul_mem _ a hy
      have hself := hupd (ζ i) hζi
      rwa [Function.update_eq_self] at hself
  have htens : ∀ ζ : Fin n → Row (Fin 3), tensN ζ ∈ S := fun ζ =>
    haux n le_rfl ζ fun l hl => absurd l.isLt (by omega)
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = ∑ α : Fin n → Option (Fin 3),
      w α • tensN (fun i => Pi.single (α i) (1 : ℝ)) := by
    funext β
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensN]
    rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hαβ
      have hex : ∃ i : Fin n, α i ≠ β i := by
        by_contra hall; push Not at hall; exact hαβ (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ β) h
  rw [hw]
  exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (htens _)

private theorem ext_clm_tensN_stateRow {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : NTable n →L[ℝ] F}
    (h : ∀ ωs : Fin n → (ball 3).states,
      A (tensN fun i => stateRow (ωs i)) = B (tensN fun i => stateRow (ωs i))) :
    A = B := by
  ext w
  have hw : w ∈ Submodule.span ℝ
      (Set.range fun ωs : Fin n → (ball 3).states => tensN fun i => stateRow (ωs i)) :=
    (span_tensN_stateRow n) ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨ωs, rfl⟩ := hx; exact h ωs
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul a x _ hx => simp [map_smul, hx]

private theorem ReadByNParts.span_table {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) :
    Submodule.span ℝ (Set.range R.table) = ⊤ := by
  refine eq_top_iff.2 (le_trans (ge_of_eq (span_tensN_stateRow n)) (Submodule.span_mono ?_))
  rintro _ ⟨ωs, rfl⟩
  exact ⟨R.prod ωs, R.table_prod ωs⟩

private theorem ReadByNParts.exists_functional {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (s : Question P) :
    ∃ L : NTable n →ₗ[ℝ] ℝ, ∀ ρ, s.yes ρ = L (R.table ρ) := by
  have hmem := mem_span_of_separates (S := P) (fun α ρ => R.table ρ α)
    (Submodule.subset_span ⟨fun _ => none, funext fun ρ => R.table_total ρ⟩)
    (fun α => by
      have hfun : (fun ρ => R.table ρ α) =
          ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) •
            (R.joint fun i => choiceQ (α i) (b i)).yes := by
        funext ρ; simp [ReadByNParts.table]
      rw [hfun]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (fun ρ ρ' h => R.table_injective (funext h)) s
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨∑ α, c α • LinearMap.proj α, fun ρ => ?_⟩
  rw [← hc]
  simp

private theorem ReadByNParts.exists_table_generator {n : ℕ} {U : Type*} [AddCommGroup U]
    [Module ℝ U] {P : StateSpace U} (R : ReadByNParts n (ball 3) P) (Φ : Motion P) :
    ∃ X : NTable n →L[ℝ] NTable n,
      (∀ t ρ, R.table (Φ.flow t ρ) = exp (t • X) (R.table ρ)) ∧
        Keeps (closure (Set.range R.table)) X := by
  obtain ⟨X, hX⟩ := exists_generator_of_chart R.table R.span_table Φ.flow Φ.flow_zero Φ.flow_add
    (fun t => by
      have : ∀ α, ∃ L : NTable n →ₗ[ℝ] ℝ, ∀ ρ, R.table (Φ.flow t ρ) α = L (R.table ρ) := by
        intro α
        choose L hL using fun b : Fin n → Bool =>
          R.exists_functional (Φ.pull t (R.joint fun i => choiceQ (α i) (b i)))
        refine ⟨∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) • L b, fun ρ => ?_⟩
        simp only [ReadByNParts.table, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun b _ => by rw [← hL b]; rfl
      choose L hL using this
      exact ⟨LinearMap.pi L, fun ρ => funext fun α => hL α ρ⟩)
    (fun ρ => continuous_pi fun α => by
      simp only [ReadByNParts.table]
      exact continuous_finsetSum _ fun b _ =>
        continuous_const.mul (Φ.continuous_yes _ ρ))
  refine ⟨X, hX, fun t w hw => ?_⟩
  have h : Set.MapsTo (exp (t • X) : NTable n →L[ℝ] NTable n)
      (Set.range R.table) (Set.range R.table) := by
    rintro _ ⟨ρ, rfl⟩
    exact ⟨_, hX t ρ⟩
  exact h.closure (exp (t • X) : NTable n →L[ℝ] NTable n).continuous hw

private noncomputable def turnFirstCLM (Y : Row (Fin 3) →L[ℝ] Row (Fin 3)) :
    Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w p => Y (fun o => w (o, p.2)) p.1
      map_add' := fun w₁ w₂ => funext fun p => by
        change Y ((fun o => w₁ (o, p.2)) + (fun o => w₂ (o, p.2))) p.1 = _
        rw [map_add]; rfl
      map_smul' := fun c w => funext fun p => by
        change Y (c • (fun o => w (o, p.2))) p.1 = _
        rw [map_smul]; rfl }

private noncomputable def turnSecondCLM (Y : Row (Fin 3) →L[ℝ] Row (Fin 3)) :
    Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w p => Y (fun o => w (p.1, o)) p.2
      map_add' := fun w₁ w₂ => funext fun p => by
        change Y ((fun o => w₁ (p.1, o)) + (fun o => w₂ (p.1, o))) p.2 = _
        rw [map_add]; rfl
      map_smul' := fun c w => funext fun p => by
        change Y (c • (fun o => w (p.1, o))) p.2 = _
        rw [map_smul]; rfl }

private theorem turnFirstCLM_tens (Y : Row (Fin 3) →L[ℝ] Row (Fin 3)) (ζ θ : Row (Fin 3)) :
    turnFirstCLM Y (tens ζ θ) = tens (Y ζ) θ := by
  funext ⟨a, b⟩
  have hrow : (fun o => tens ζ θ (o, b)) = θ b • ζ := by
    funext o; simp [tens, mul_comm]
  change Y (fun o => tens ζ θ (o, b)) a = Y ζ a * θ b
  rw [hrow, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem turnSecondCLM_tens (Y : Row (Fin 3) →L[ℝ] Row (Fin 3)) (ζ θ : Row (Fin 3)) :
    turnSecondCLM Y (tens ζ θ) = tens ζ (Y θ) := by
  funext ⟨a, b⟩
  have hrow : (fun o => tens ζ θ (a, o)) = ζ a • θ := by
    funext o; simp [tens]
  change Y (fun o => tens ζ θ (a, o)) b = ζ a * Y θ b
  rw [hrow, map_smul, Pi.smul_apply, smul_eq_mul]

private noncomputable def tensorWithRestCLM {n : ℕ} (i j : Fin n) (r : Fin n → Row (Fin 3)) :
    Table (Fin 3) →L[ℝ] NTable n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w α => w (α i, α j) *
        ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k)
      map_add' := fun w₁ w₂ => funext fun α => by simp [add_mul]
      map_smul' := fun c w => funext fun α => by simp [mul_assoc] }

private noncomputable def pairMarginalCLM {n : ℕ} (i j : Fin n) :
    NTable n →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w p => w (Function.update (Function.update (fun _ => none) i p.1) j p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem filter_ne_eq_erase_erase {n : ℕ} (i j : Fin n) :
    Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j) = (Finset.univ.erase i).erase j := by
  ext k
  simp [and_comm]

private theorem tensorWithRestCLM_tens {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (r : Fin n → Row (Fin 3)) :
    tensorWithRestCLM i j r (tens (r i) (r j)) = tensN r := by
  funext α
  change r i (α i) * r j (α j) *
      ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k) =
    ∏ k : Fin n, r k (α k)
  rw [filter_ne_eq_erase_erase, mul_assoc,
    Finset.mul_prod_erase (Finset.univ.erase i) (fun k => r k (α k))
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.mul_prod_erase Finset.univ (fun k => r k (α k)) (Finset.mem_univ i)]

private theorem liftPair_tensorWithRest {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Table (Fin 3) →L[ℝ] Table (Fin 3)) (r : Fin n → Row (Fin 3)) (w : Table (Fin 3)) :
    liftPair i j A (tensorWithRestCLM i j r w) = tensorWithRestCLM i j r (A w) := by
  funext α
  change A (slicePair i j α (tensorWithRestCLM i j r w)) (α i, α j) =
    A w (α i, α j) * ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k)
  have hsl : slicePair i j α (tensorWithRestCLM i j r w) =
      (∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k)) • w := by
    funext ⟨a, b⟩
    change w (Function.update (Function.update α i a) j b i,
        Function.update (Function.update α i a) j b j) *
        ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          r k (Function.update (Function.update α i a) j b k) =
      (∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k)) * w (a, b)
    rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
    have hp : ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        r k (Function.update (Function.update α i a) j b k) =
        ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne := (Finset.mem_filter.1 hk).2
      rw [Function.update_of_ne hne.2, Function.update_of_ne hne.1]
    rw [hp, mul_comm]
  rw [hsl, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem exp_liftPair_tensorWithRest {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Table (Fin 3) →L[ℝ] Table (Fin 3)) (r : Fin n → Row (Fin 3))
    (t : ℝ) (w : Table (Fin 3)) :
    exp (t • liftPair i j A) (tensorWithRestCLM i j r w) =
      tensorWithRestCLM i j r (exp (t • A) w) := by
  let L := tensorWithRestCLM i j r
  let g : ℝ → NTable n := fun s => exp ((t - s) • liftPair i j A) (L (exp (s • A) w))
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => (exp ((t - u) • liftPair i j A) : NTable n →L[ℝ] NTable n))
        (-(exp ((t - s) • liftPair i j A) * liftPair i j A)) s := by
      have ha : HasDerivAt (fun u : ℝ => t - u) (-1) s := (hasDerivAt_id s).const_sub t
      have he := HasDerivAt.scomp s (hasDerivAt_exp_smul_const (𝕂 := ℝ) (liftPair i j A) (t - s)) ha
      simpa [Function.comp_def, neg_one_smul] using he
    have h2 : HasDerivAt (fun u : ℝ => L (exp (u • A) w)) (L (A (exp (s • A) w))) s := by
      have he := hasDerivAt_exp_apply A w s
      exact L.hasFDerivAt.comp_hasDerivAt s he
    have hclm := h1.clm_apply h2
    have hzero : (-(exp ((t - s) • liftPair i j A) * liftPair i j A)) (L (exp (s • A) w)) +
        exp ((t - s) • liftPair i j A) (L (A (exp (s • A) w))) = 0 := by
      change -(exp ((t - s) • liftPair i j A) (liftPair i j A (L (exp (s • A) w)))) +
        exp ((t - s) • liftPair i j A) (L (A (exp (s • A) w))) = 0
      rw [liftPair_tensorWithRest hij, neg_add_cancel]
    rwa [hzero] at hclm
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  simpa [g, sub_self, zero_smul, exp_zero, sub_zero] using hconst.symm

private theorem liftPair_add {n : ℕ} (i j : Fin n) (A B : Table (Fin 3) →L[ℝ] Table (Fin 3)) :
    liftPair i j (A + B) = liftPair i j A + liftPair i j B := by
  ext w α; rfl

private theorem liftPair_smul {n : ℕ} (i j : Fin n) (c : ℝ) (A : Table (Fin 3) →L[ℝ] Table (Fin 3)) :
    liftPair i j (c • A) = c • liftPair i j A := by
  ext w α; rfl

private theorem liftPair_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Table (Fin 3) →L[ℝ] Table (Fin 3)) :
    liftPair i j (A * B) = liftPair i j A * liftPair i j B := by
  refine ext_clm_tensN_stateRow fun ωs => ?_
  rw [← tensorWithRestCLM_tens hij, mul_apply_eq_comp,
    liftPair_tensorWithRest hij, liftPair_tensorWithRest hij, liftPair_tensorWithRest hij]
  rfl

private theorem liftPair_turnFirstCLM_tensN {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (Y : Row (Fin 3) →L[ℝ] Row (Fin 3)) (r : Fin n → Row (Fin 3)) :
    liftPair i j (turnFirstCLM Y) (tensN r) = tensN (Function.update r i (Y (r i))) := by
  rw [← tensorWithRestCLM_tens hij r, liftPair_tensorWithRest hij, turnFirstCLM_tens]
  funext α
  change Y (r i) (α i) * r j (α j) *
      ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k) =
    ∏ k : Fin n, Function.update r i (Y (r i)) k (α k)
  rw [filter_ne_eq_erase_erase, mul_assoc]
  have h1 : ∏ k ∈ (Finset.univ.erase i).erase j, r k (α k) =
      ∏ k ∈ (Finset.univ.erase i).erase j, Function.update r i (Y (r i)) k (α k) :=
    Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1]
  rw [h1, show r j (α j) = Function.update r i (Y (r i)) j (α j) by
      rw [Function.update_of_ne hij.symm],
    Finset.mul_prod_erase (Finset.univ.erase i) (fun k => Function.update r i (Y (r i)) k (α k))
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    show Y (r i) (α i) = Function.update r i (Y (r i)) i (α i) by simp,
    Finset.mul_prod_erase Finset.univ (fun k => Function.update r i (Y (r i)) k (α k))
      (Finset.mem_univ i)]

private theorem liftPair_turnSecondCLM_tensN {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (Y : Row (Fin 3) →L[ℝ] Row (Fin 3)) (r : Fin n → Row (Fin 3)) :
    liftPair i j (turnSecondCLM Y) (tensN r) = tensN (Function.update r j (Y (r j))) := by
  rw [← tensorWithRestCLM_tens hij r, liftPair_tensorWithRest hij, turnSecondCLM_tens]
  funext α
  change r i (α i) * Y (r j) (α j) *
      ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), r k (α k) =
    ∏ k : Fin n, Function.update r j (Y (r j)) k (α k)
  rw [filter_ne_eq_erase_erase, mul_assoc]
  have h1 : ∏ k ∈ (Finset.univ.erase i).erase j, r k (α k) =
      ∏ k ∈ (Finset.univ.erase i).erase j, Function.update r j (Y (r j)) k (α k) :=
    Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
  rw [h1, show Y (r j) (α j) = Function.update r j (Y (r j)) j (α j) by simp,
    Finset.mul_prod_erase (Finset.univ.erase i) (fun k => Function.update r j (Y (r j)) k (α k))
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    show r i (α i) = Function.update r j (Y (r j)) i (α i) by rw [Function.update_of_ne hij],
    Finset.mul_prod_erase Finset.univ (fun k => Function.update r j (Y (r j)) k (α k))
      (Finset.mem_univ i)]

private theorem ReadByNParts.generator_part {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {i : Fin n}
    {φ : Motion (ball 3)} {Φ : Motion P} (h : R.MovesPart i φ Φ)
    {Y : Row (Fin 3) →L[ℝ] Row (Fin 3)} {A : Module.End ℝ (E 3)} (hY : Turning φ Y A)
    {X : NTable n →L[ℝ] NTable n}
    (hX : ∀ t ρ, R.table (Φ.flow t ρ) = exp (t • X) (R.table ρ))
    (ωs : Fin n → (ball 3).states) :
    X (tensN fun k => stateRow (ωs k)) =
      tensN (Function.update (fun k => stateRow (ωs k)) i (Y (stateRow (ωs i)))) := by
  have hflow : ∀ t, Φ.flow t (R.prod ωs) = R.prod (Function.update ωs i (φ.flow t (ωs i))) :=
    fun t => R.parts_suffice _ _ fun qs => by
      rw [h, R.joint_prod, R.joint_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp [Motion.pull]
      · simp [hk]
  have hcurve : ∀ t : ℝ, exp (t • X) (tensN fun k => stateRow (ωs k)) =
      tensN (Function.update (fun k => stateRow (ωs k)) i (exp (t • Y) (stateRow (ωs i)))) := by
    intro t
    rw [← R.table_prod, ← hX t, hflow, R.table_prod]
    funext α
    simp only [tensN]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hY.flow]
    · simp [hk]
  have hone_N : ∀ v : NTable n, (1 : NTable n →L[ℝ] NTable n) v = v := fun _ => rfl
  have hone_R : ∀ v : Row (Fin 3), (1 : Row (Fin 3) →L[ℝ] Row (Fin 3)) v = v := fun _ => rfl
  have hd1 := hasDerivAt_exp_apply X (tensN fun k => stateRow (ωs k)) 0
  rw [zero_smul, exp_zero, hone_N, funext hcurve] at hd1
  have hd2 : HasDerivAt
      (fun (t : ℝ) => tensN (Function.update (fun k => stateRow (ωs k)) i
        (exp (t • Y) (stateRow (ωs i)))))
      (tensN (Function.update (fun k => stateRow (ωs k)) i (Y (stateRow (ωs i))))) 0 := by
    refine hasDerivAt_pi.2 fun α => ?_
    have heq : (fun (t : ℝ) => tensN (Function.update (fun k => stateRow (ωs k)) i
        (exp (t • Y) (stateRow (ωs i)))) α) =
        fun (t : ℝ) => exp (t • Y) (stateRow (ωs i)) (α i) *
          ∏ k ∈ Finset.univ.erase i, stateRow (ωs k) (α k) := by
      funext t
      simp only [tensN]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
    rw [heq]
    have hval : tensN (Function.update (fun k => stateRow (ωs k)) i (Y (stateRow (ωs i)))) α =
        Y (stateRow (ωs i)) (α i) * ∏ k ∈ Finset.univ.erase i, stateRow (ωs k) (α k) := by
      simp only [tensN]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
    rw [hval]
    have hdy := hasDerivAt_exp_apply Y (stateRow (ωs i)) 0
    rw [zero_smul, exp_zero, hone_R] at hdy
    exact (hasDerivAt_pi.1 hdy (α i)).mul_const _
  exact hd1.unique hd2

private def boolSplitPair {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Fin n → Bool) ≃ (Bool × Bool) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Bool) where
  toFun f := ((f i, f j), fun k => f k.val)
  invFun p k := if h1 : k = i then p.1.1 else if h2 : k = j then p.1.2 else p.2 ⟨k, h1, h2⟩
  left_inv f := funext fun k => by
    dsimp only
    split_ifs with h1 h2
    · exact h1 ▸ rfl
    · exact h2 ▸ rfl
    · rfl
  right_inv p := Prod.ext
    (Prod.ext (by simp) (by simp [hij.symm]))
    (funext fun k => by simp [k.property.1, k.property.2])

private theorem ReadByNParts.pairMarginal_table {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {i j : Fin n} (hij : i ≠ j)
    (ρ : P.states) (a b : Option (Fin 3)) :
    pairMarginalCLM i j (R.table ρ) (a, b) =
      ∑ p : Bool × Bool, choiceCoeff a p.1 * choiceCoeff b p.2 *
        (R.pairJoint i j (choiceQ a p.1) (choiceQ b p.2)).yes ρ := by
  let α : Fin n → Option (Fin 3) := Function.update (Function.update (fun _ => none) i a) j b
  change R.table ρ α = _
  simp only [ReadByNParts.table]
  rw [Fintype.sum_equiv (boolSplitPair hij) _
    (fun q : (Bool × Bool) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Bool) =>
      (∏ k : Fin n, choiceCoeff (α k) ((boolSplitPair hij).symm q k)) *
        (R.joint fun k => choiceQ (α k) ((boolSplitPair hij).symm q k)).yes ρ)
    (fun f => by rw [(boolSplitPair hij).symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (fun _ => false)]
  · have hprod : ∏ k : Fin n,
        choiceCoeff (α k) ((boolSplitPair hij).symm (p, fun _ => false) k) =
        choiceCoeff a p.1 * choiceCoeff b p.2 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      have hr : ∏ k ∈ (Finset.univ.erase i).erase j,
          choiceCoeff (α k) ((boolSplitPair hij).symm (p, fun _ => false) k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj := (Finset.mem_erase.1 hk).1
        have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [α, boolSplitPair, hki, hkj, choiceCoeff]
      rw [hr, mul_one]
      simp [α, boolSplitPair, hij, hij.symm]
    have hq : (fun k => choiceQ (α k) ((boolSplitPair hij).symm (p, fun _ => false) k)) =
        fun k => if k = i then choiceQ a p.1 else if k = j then choiceQ b p.2
          else Question.always (ball 3) := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [α, boolSplitPair, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [α, boolSplitPair, hki]
        · simp [α, boolSplitPair, hki, hkj, choiceQ]
    rw [hprod, hq]
    rfl
  · intro g _ hg
    have hex : ∃ k : {k : Fin n // k ≠ i ∧ k ≠ j}, g k = true := by
      by_contra hall
      push Not at hall
      exact hg (funext fun k => Bool.eq_false_iff.2 (hall k))
    obtain ⟨⟨k, hki, hkj⟩, hk⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
      simp [α, boolSplitPair, hki, hkj, hk, choiceCoeff]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ReadByNParts.table_movesOnlyPair {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {i j : Fin n} (hij : i ≠ j)
    {Φ : Motion P} (honly : R.MovesOnlyPair i j Φ) (t : ℝ) (ωs : Fin n → (ball 3).states) :
    R.table (Φ.flow t (R.prod ωs)) =
      tensorWithRestCLM i j (fun k => stateRow (ωs k))
        (pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs)))) := by
  funext α
  change R.table (Φ.flow t (R.prod ωs)) α =
    pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs))) (α i, α j) *
      ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), stateRow (ωs k) (α k)
  rw [R.pairMarginal_table hij]
  simp only [ReadByNParts.table]
  rw [Fintype.sum_equiv (boolSplitPair hij) _
    (fun q : (Bool × Bool) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Bool) =>
      (∏ k : Fin n, choiceCoeff (α k) ((boolSplitPair hij).symm q k)) *
        (R.joint fun k => choiceQ (α k) ((boolSplitPair hij).symm q k)).yes
          (Φ.flow t (R.prod ωs)))
    (fun f => by rw [(boolSplitPair hij).symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hterm : ∀ g : {k : Fin n // k ≠ i ∧ k ≠ j} → Bool,
      (∏ k : Fin n, choiceCoeff (α k) ((boolSplitPair hij).symm (p, g) k)) *
        (R.joint fun k => choiceQ (α k) ((boolSplitPair hij).symm (p, g) k)).yes
          (Φ.flow t (R.prod ωs)) =
      (choiceCoeff (α i) p.1 * choiceCoeff (α j) p.2 *
        (R.pairJoint i j (choiceQ (α i) p.1) (choiceQ (α j) p.2)).yes (Φ.flow t (R.prod ωs))) *
      ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j},
        (choiceCoeff (α k.val) (g k) * (choiceQ (α k.val) (g k)).yes (ωs k.val)) := fun g => by
    rw [honly t ωs]
    have hp1 : (fun k => if k = i ∨ k = j then
          choiceQ (α k) ((boolSplitPair hij).symm (p, g) k) else Question.always (ball 3)) =
        fun k => if k = i then choiceQ (α i) p.1 else if k = j then choiceQ (α j) p.2
          else Question.always (ball 3) := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [boolSplitPair]
      · by_cases hkj : k = j
        · subst hkj; simp [boolSplitPair, hki]
        · simp [hki, hkj]
    have hcoeff : ∏ k : Fin n, choiceCoeff (α k) ((boolSplitPair hij).symm (p, g) k) =
        (choiceCoeff (α i) p.1 * choiceCoeff (α j) p.2) *
          ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, choiceCoeff (α k.val) (g k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      have heq1 : choiceCoeff (α i) ((boolSplitPair hij).symm (p, g) i) = choiceCoeff (α i) p.1 := by
        simp [boolSplitPair]
      have heq2 : choiceCoeff (α j) ((boolSplitPair hij).symm (p, g) j) = choiceCoeff (α j) p.2 := by
        simp [boolSplitPair, hij.symm]
      rw [heq1, heq2, ← mul_assoc]
      congr 1
      rw [← filter_ne_eq_erase_erase,
        Finset.prod_subtype (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)
          (p := fun k => k ≠ i ∧ k ≠ j) (fun k => by simp)]
      exact Finset.prod_congr rfl fun k _ => by simp [boolSplitPair, k.property.1, k.property.2]
    have hrest : ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          (choiceQ (α k) ((boolSplitPair hij).symm (p, g) k)).yes (ωs k) =
        ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, (choiceQ (α k.val) (g k)).yes (ωs k.val) := by
      rw [Finset.prod_subtype (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)
        (p := fun k => k ≠ i ∧ k ≠ j) (fun k => by simp)]
      exact Finset.prod_congr rfl fun k _ => by simp [boolSplitPair, k.property.1, k.property.2]
    rw [hp1, hcoeff, hrest, Finset.prod_mul_distrib]
    change (choiceCoeff (α i) p.1 * choiceCoeff (α j) p.2 *
        ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, choiceCoeff (α k.val) (g k)) *
      ((R.pairJoint i j (choiceQ (α i) p.1) (choiceQ (α j) p.2)).yes (Φ.flow t (R.prod ωs)) *
        ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, (choiceQ (α k.val) (g k)).yes (ωs k.val)) = _
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (k : {k : Fin n // k ≠ i ∧ k ≠ j}) (b : Bool) =>
      choiceCoeff (α k.val) b * (choiceQ (α k.val) b).yes (ωs k.val))]
  simp_rw [choice_stateRow_sum]
  congr 1
  rw [Finset.prod_subtype (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)
    (p := fun k => k ≠ i ∧ k ≠ j) (fun k => by simp)]

private theorem ReadByNParts.generator_onlyPair {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {i j : Fin n} (hij : i ≠ j)
    {Φ : Motion P} (honly : R.MovesOnlyPair i j Φ)
    {X : NTable n →L[ℝ] NTable n}
    (hX : ∀ t ρ, R.table (Φ.flow t ρ) = exp (t • X) (R.table ρ)) :
    ∃ A : Table (Fin 3) →L[ℝ] Table (Fin 3), X = liftPair i j A := by
  have hindep_step : ∀ (t : ℝ) (ωs : Fin n → (ball 3).states) (k : Fin n),
      k ≠ i → k ≠ j → ∀ ν₁ ν₂ : (ball 3).states,
      pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs k ν₁)))) =
        pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs k ν₂)))) := by
    intro t ωs k hki hkj ν₁ ν₂
    by_cases hν : ν₁ = ν₂
    · subst hν; rfl
    have hex : ∃ m : Fin 3, stateRow ν₁ (some m) ≠ stateRow ν₂ (some m) := by
      by_contra hall
      push Not at hall
      apply hν
      apply Subtype.ext
      ext m
      simpa [stateRow, one, hat] using hall m
    obtain ⟨m, hm⟩ := hex
    let νm : (ball 3).states :=
      (ball 3).mix ν₁ ν₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hrowm : stateRow νm = (1 / 2 : ℝ) • stateRow ν₁ + (1 / 2 : ℝ) • stateRow ν₂ := by
      funext o
      rcases o with _ | a
      · simp [stateRow, one, hat]; norm_num
      · simp [stateRow, one, hat, νm, StateSpace.mix]
    have htab_m : R.table (Φ.flow t (R.prod (Function.update ωs k νm))) =
        (1 / 2 : ℝ) • R.table (Φ.flow t (R.prod (Function.update ωs k ν₁))) +
        (1 / 2 : ℝ) • R.table (Φ.flow t (R.prod (Function.update ωs k ν₂))) := by
      rw [hX, hX, hX, R.table_prod, R.table_prod, R.table_prod]
      have ht : (tensN fun l => stateRow (Function.update ωs k νm l)) =
          (1 / 2 : ℝ) • (tensN fun l => stateRow (Function.update ωs k ν₁ l)) +
          (1 / 2 : ℝ) • (tensN fun l => stateRow (Function.update ωs k ν₂ l)) := by
        have h1 : ∀ ν : (ball 3).states,
            (fun l => stateRow (Function.update ωs k ν l)) =
              Function.update (fun l => stateRow (ωs l)) k (stateRow ν) := fun ν => by
          funext l
          by_cases hlk : l = k
          · subst hlk; simp
          · simp [hlk]
        rw [h1 νm, h1 ν₁, h1 ν₂, hrowm, tensN_update_add, tensN_update_smul, tensN_update_smul]
      rw [ht, map_add, map_smul, map_smul]
    funext ⟨a, b⟩
    have h0 : pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs k νm)))) (a, b) =
        (1 / 2 : ℝ) * pairMarginalCLM i j
          (R.table (Φ.flow t (R.prod (Function.update ωs k ν₁)))) (a, b) +
        (1 / 2 : ℝ) * pairMarginalCLM i j
          (R.table (Φ.flow t (R.prod (Function.update ωs k ν₂)))) (a, b) := by
      have hc := congrFun (congrArg (pairMarginalCLM i j) htab_m) (a, b)
      simpa [map_add, map_smul] using hc
    let α1 : Fin n → Option (Fin 3) :=
      Function.update (Function.update (Function.update (fun _ => none) i a) j b) k (some m)
    have heval : ∀ ν : (ball 3).states,
        R.table (Φ.flow t (R.prod (Function.update ωs k ν))) α1 =
          pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs k ν)))) (a, b) *
            stateRow ν (some m) := fun ν => by
      conv_lhs => rw [R.table_movesOnlyPair hij honly]
      change pairMarginalCLM i j _ (α1 i, α1 j) *
          ∏ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
            stateRow (Function.update ωs k ν l) (α1 l) = _
      have hi1 : α1 i = a := by simp [α1, hki.symm, hij]
      have hj1 : α1 j = b := by simp [α1, hkj.symm]
      rw [hi1, hj1]
      congr 1
      rw [Finset.prod_eq_single k]
      · simp [α1]
      · intro l hl hlk
        have hne := (Finset.mem_filter.1 hl).2
        have hαl : α1 l = none := by simp [α1, hlk, hne.1, hne.2]
        rw [hαl]
        simp [stateRow, one, hat]
      · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hki, hkj⟩) h
    have h1 := congrFun htab_m α1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heval] at h1
    have hrowm_m : stateRow νm (some m) =
        (1 / 2 : ℝ) * stateRow ν₁ (some m) + (1 / 2 : ℝ) * stateRow ν₂ (some m) := by
      simpa using congrFun hrowm (some m)
    rw [h0, hrowm_m] at h1
    have hprod0 :
        (pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs k ν₁)))) (a, b) -
          pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs k ν₂)))) (a, b)) *
        (stateRow ν₁ (some m) - stateRow ν₂ (some m)) = 0 := by linarith
    rcases mul_eq_zero.1 hprod0 with hdiff | hne
    · linarith
    · exact absurd (sub_eq_zero.1 hne) hm
  have hindep : ∀ (t : ℝ) (ωs₁ ωs₂ : Fin n → (ball 3).states),
      ωs₁ i = ωs₂ i → ωs₁ j = ωs₂ j →
      pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs₁))) =
        pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs₂))) := by
    intro t ωs₁ ωs₂
    have haux : ∀ s : Finset (Fin n), ∀ ωs₁ ωs₂ : Fin n → (ball 3).states,
        (∀ k : Fin n, k ∉ s → ωs₁ k = ωs₂ k) →
        (∀ k ∈ s, k ≠ i ∧ k ≠ j) →
        pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs₁))) =
          pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs₂))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro ωs₁ ωs₂ heq _
        rw [show ωs₁ = ωs₂ from funext fun k => heq k (Finset.notMem_empty k)]
      | @insert k s hks ih =>
        intro ωs₁ ωs₂ heq hne
        have hkne := hne k (Finset.mem_insert_self k s)
        calc pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs₁)))
            = pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs₁ k (ωs₁ k))))) := by
              rw [Function.update_eq_self]
          _ = pairMarginalCLM i j (R.table (Φ.flow t (R.prod (Function.update ωs₁ k (ωs₂ k))))) :=
              hindep_step t ωs₁ k hkne.1 hkne.2 (ωs₁ k) (ωs₂ k)
          _ = pairMarginalCLM i j (R.table (Φ.flow t (R.prod ωs₂))) := by
              refine ih (Function.update ωs₁ k (ωs₂ k)) ωs₂ (fun l hl => ?_)
                (fun l hl => hne l (Finset.mem_insert_of_mem hl))
              by_cases hlk : l = k
              · subst hlk; simp
              · rw [Function.update_of_ne hlk]
                exact heq l (fun hm => by
                  rcases Finset.mem_insert.1 hm with rfl | hms
                  · exact hlk rfl
                  · exact hl hms)
    intro hi hj
    refine haux (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j) ωs₁ ωs₂ (fun k hk => ?_)
      (fun k hk => (Finset.mem_filter.1 hk).2)
    by_cases hki : k = i
    · subst hki; exact hi
    · by_cases hkj : k = j
      · subst hkj; exact hj
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hki, hkj⟩) hk
  let c₀ : (ball 3).states := ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩
  have hc₀ : stateRow c₀ = one := by
    funext o; rcases o with _ | k <;> simp [stateRow, c₀, one, hat]
  let A : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
    (pairMarginalCLM i j).comp (X.comp (tensorWithRestCLM i j (fun _ => one)))
  refine ⟨A, ext_clm_tensN_stateRow fun ωs => ?_⟩
  let ωs₀ : Fin n → (ball 3).states := Function.update (Function.update (fun _ => c₀) i (ωs i)) j (ωs j)
  have hωs₀_tab : R.table (R.prod ωs₀) =
      tensorWithRestCLM i j (fun _ => one) (tens (stateRow (ωs i)) (stateRow (ωs j))) := by
    rw [R.table_prod]
    funext α
    change ∏ k : Fin n, stateRow (ωs₀ k) (α k) =
      stateRow (ωs i) (α i) * stateRow (ωs j) (α j) *
        ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), one (α k)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      ← filter_ne_eq_erase_erase, ← mul_assoc]
    have h1 : ωs₀ i = ωs i := by simp [ωs₀, hij]
    have h2 : ωs₀ j = ωs j := by simp [ωs₀]
    rw [h1, h2]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne := (Finset.mem_filter.1 hk).2
    simp [ωs₀, hne.1, hne.2, hc₀]
  have hcurve : ∀ t : ℝ, exp (t • X) (tensN fun k => stateRow (ωs k)) =
      tensorWithRestCLM i j (fun k => stateRow (ωs k))
        (pairMarginalCLM i j (exp (t • X)
          (tensorWithRestCLM i j (fun _ => one) (tens (stateRow (ωs i)) (stateRow (ωs j)))))) := by
    intro t
    rw [← R.table_prod, ← hX t, R.table_movesOnlyPair hij honly,
      hindep t ωs ωs₀ (by simp [ωs₀, hij]) (by simp [ωs₀]), hX t, hωs₀_tab]
  have hone_N : ∀ v : NTable n, (1 : NTable n →L[ℝ] NTable n) v = v := fun _ => rfl
  have hd1 := hasDerivAt_exp_apply X (tensN fun k => stateRow (ωs k)) 0
  rw [zero_smul, exp_zero, hone_N, funext hcurve] at hd1
  let L_all : NTable n →L[ℝ] NTable n :=
    (tensorWithRestCLM i j (fun k => stateRow (ωs k))).comp (pairMarginalCLM i j)
  have hd2 := L_all.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_apply X
      (tensorWithRestCLM i j (fun _ => one) (tens (stateRow (ωs i)) (stateRow (ωs j)))) 0)
  rw [zero_smul, exp_zero, hone_N] at hd2
  have heq := hd1.unique hd2
  rw [heq]
  conv_rhs => rw [← tensorWithRestCLM_tens hij (fun k => stateRow (ωs k))]
  rw [liftPair_tensorWithRest hij]
  rfl

private noncomputable def cross3L (a b : E 3) : E 3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private noncomputable def crossMapL (a : E 3) : Module.End ℝ (E 3) where
  toFun x := cross3L a x
  map_add' x y := by ext i; fin_cases i <;> (simp [cross3L]; ring)
  map_smul' c x := by ext i; fin_cases i <;> (simp [cross3L]; ring)

private noncomputable def skewVecL (A : Module.End ℝ (E 3)) : E 3 :=
  WithLp.toLp 2 ![inner ℝ (axis 2) (A (axis 1)), inner ℝ (axis 0) (A (axis 2)),
    inner ℝ (axis 1) (A (axis 0))]

private theorem skew_eq_crossMapL (A : Module.End ℝ (E 3))
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) : A = crossMapL (skewVecL A) := by
  have hdiag : ∀ x, inner ℝ x (A x) = 0 := fun x => by
    linarith [hA x x, real_inner_comm (A x) x]
  have hba : ∀ j : Fin 3, A (axis j) = crossMapL (skewVecL A) (axis j) := fun j => by
    refine ext_inner_left ℝ fun u => ?_
    have hcomp : ∀ i : Fin 3,
        inner ℝ (A (axis j)) (axis i) = inner ℝ (crossMapL (skewVecL A) (axis j)) (axis i) := by
      intro i
      rw [real_inner_comm (axis i), real_inner_comm (axis i)]
      have h01 : inner ℝ (axis 0) (A (axis 1)) = -inner ℝ (axis 1) (A (axis 0)) := by
        rw [real_inner_comm (A (axis 1)), hA, real_inner_comm]
      have h12 : inner ℝ (axis 1) (A (axis 2)) = -inner ℝ (axis 2) (A (axis 1)) := by
        rw [real_inner_comm (A (axis 2)), hA, real_inner_comm]
      have h20 : inner ℝ (axis 2) (A (axis 0)) = -inner ℝ (axis 0) (A (axis 2)) := by
        rw [real_inner_comm (A (axis 0)), hA, real_inner_comm]
      fin_cases j <;> fin_cases i
      · simp [hdiag, crossMapL, cross3L, inner_axis]
      · simp [crossMapL, cross3L, skewVecL, inner_axis]
      · simp [h20, crossMapL, cross3L, skewVecL, inner_axis]
      · simp [h01, crossMapL, cross3L, skewVecL, inner_axis]
      · simp [hdiag, crossMapL, cross3L, inner_axis]
      · simp [crossMapL, cross3L, skewVecL, inner_axis]
      · simp [crossMapL, cross3L, skewVecL, inner_axis]
      · simp [h12, crossMapL, cross3L, skewVecL, inner_axis]
      · simp [hdiag, crossMapL, cross3L, inner_axis]
    rw [real_inner_comm (A (axis j)) u, real_inner_comm (crossMapL (skewVecL A) (axis j)) u]
    have e1 := sum_axis (innerSL ℝ (A (axis j))).toLinearMap u
    have e2 := sum_axis (innerSL ℝ (crossMapL (skewVecL A) (axis j))).toLinearMap u
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at e1 e2
    rw [← e1, ← e2]
    exact Finset.sum_congr rfl fun i _ => by rw [hcomp i]
  refine LinearMap.ext fun x => ?_
  rw [← sum_axis A x, ← sum_axis (crossMapL (skewVecL A)) x]
  exact Finset.sum_congr rfl fun j _ => by rw [hba j]

private noncomputable def hatCrossCLM (v : E 3) : Row (Fin 3) →L[ℝ] Row (Fin 3) :=
  LinearMap.toContinuousLinearMap (hat ∘ₗ crossMapL v ∘ₗ space)

private theorem hatCrossCLM_apply (v : E 3) (ξ : Row (Fin 3)) (o : Option (Fin 3)) :
    hatCrossCLM v ξ o = hat (cross3L v (space ξ)) o := rfl

private theorem clm_finset_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (f : ι → E →L[ℝ] F) (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (f a x + ·) ih

private theorem kronecker_sub_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, sub_mul]

private theorem kronecker_sub_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem form_injectiveL {X Y : Table (Fin 3) →L[ℝ] Table (Fin 3)}
    (h : form X = form Y) : X = Y := by
  ext w p
  have hev : ∀ ξ η, ev ξ η (X w) = ev ξ η (Y w) := fun ξ η => by
    conv_lhs => rw [table_eq w]
    conv_rhs => rw [table_eq w]
    simp only [map_add, map_sum, map_smul, ← form_apply, h]
  rw [table_eq (X w), table_eq (Y w)]
  simp only [hev]

private theorem form_add (X Y : Table (Fin 3) →L[ℝ] Table (Fin 3)) (ξ η ζ θ : Row (Fin 3)) :
    form (X + Y) ξ η ζ θ = form X ξ η ζ θ + form Y ξ η ζ θ := by
  simp [form_apply]

private theorem form_smul (c : ℝ) (X : Table (Fin 3) →L[ℝ] Table (Fin 3))
    (ξ η ζ θ : Row (Fin 3)) :
    form (c • X) ξ η ζ θ = c * form X ξ η ζ θ := by
  simp [form_apply]

private theorem form_sum {ι : Type*} (s : Finset ι)
    (f : ι → Table (Fin 3) →L[ℝ] Table (Fin 3)) (ξ η ζ θ : Row (Fin 3)) :
    form (∑ i ∈ s, f i) ξ η ζ θ = ∑ i ∈ s, form (f i) ξ η ζ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form_apply]
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, form_add, ih]

private theorem kronecker_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [Matrix.kroneckerMap_apply, Finset.sum_mul]

private theorem re_I_mul_two (z : ℂ) :
    (Complex.I * ((2 : ℂ) * z)).re = 2 * (Complex.I * z).re := by
  rw [← mul_assoc, mul_comm Complex.I (2 : ℂ), mul_assoc, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem flipSecondY_involutiveL (w : Table (Fin 3)) :
    flipSecondY (flipSecondY w) = w := by
  funext ⟨a, b⟩
  by_cases hb : b = some 1 <;> simp [flipSecondY, hb]

private theorem chanceTables_flipSecondY_L {K : Set (Table (Fin 3))} (hK : ChanceTables K) :
    ChanceTables (flipSecondY '' K) := by
  have himg : flipSecondY '' K = flipSecondYOp ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change flipSecondY (flipSecondY z) ∈ K
      rwa [flipSecondY_involutiveL]
    · intro hw
      exact ⟨flipSecondY w, hw, flipSecondY_involutiveL w⟩
  have href : ∀ x : E 3,
      flipRowYAt true (one + hat x) = one + hat (reflectYVec x) := fun x => by
    funext o
    rcases o with _ | k
    · simp [flipRowYAt, one, hat]
    · fin_cases k <;> simp [flipRowYAt, one, hat, reflectYVec]
  have hnorm : ∀ x : E 3, ‖reflectYVec x‖ = ‖x‖ := fun x => by
    have hsq : ‖reflectYVec x‖ ^ 2 = ‖x‖ ^ 2 := by simp [norm_sq_three, reflectYVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hev_fl : ∀ (ξ η : Row (Fin 3)) (w : Table (Fin 3)),
      ev ξ η (flipSecondY w) = ev ξ (flipRowYAt true η) w := fun ξ η w => by
    simp only [ev_apply, flipSecondY, flipRowYAt]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    by_cases hb : b = some 1 <;> simp [hb] <;> ring
  refine ⟨himg ▸ hK.closed.preimage flipSecondYOp.continuous, ?_, ?_, ?_⟩
  · intro x y hx hy
    refine ⟨tens (one + hat x) (one + hat (reflectYVec y)),
      hK.product_mem x (reflectYVec y) hx (by rwa [hnorm]), ?_⟩
    funext ⟨a, b⟩
    rcases b with _ | k
    · simp [flipSecondY, tens, one, hat, reflectYVec]
    · fin_cases k <;> (simp [flipSecondY, tens, one, hat, reflectYVec]; try ring)
  · rintro _ ⟨w, hw, rfl⟩
    rw [hev_fl, show flipRowYAt true (one : Row (Fin 3)) = one by
      funext o; rcases o with _ | k <;> simp [flipRowYAt, one]]
    exact hK.total w hw
  · rintro _ ⟨w, hw, rfl⟩ u v hu hv
    rw [hev_fl, href v]
    exact hK.chance w hw u (reflectYVec v) hu (by rwa [hnorm])

private theorem pauli_comm_trace (u a r : Option (Fin 3)) :
    (Complex.I * ((pauli u * pauli a * pauli r).trace -
      (pauli u * pauli r * pauli a).trace)).re =
    match u, a, r with
    | some c, some a', some d => (-4 : ℝ) * inner ℝ (axis c) (cross3L (axis a') (axis d))
    | _, _, _ => 0 := by
  rcases u with _ | c <;> rcases a with _ | a' <;> rcases r with _ | d
  · simp [pauli]
  · simp [pauli]
  · simp [pauli]
  · rw [show pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl, Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_mul_comm (pauli (some a')), sub_self, mul_zero, Complex.zero_re]
  · simp [pauli]
  · simp [pauli]
  · simp [pauli]
  · fin_cases c <;> fin_cases a' <;> fin_cases d <;>
      simp [pauli, cross3L, inner_axis, Matrix.trace_fin_two] <;> norm_num

private theorem unitaryGen_pauli_apply (p q r s u v : Option (Fin 3)) :
    unitaryGen (pauli p ⊗ₖ pauli q) (tens (Pi.single r 1) (Pi.single s 1)) (u, v) =
      (1 / 4 : ℝ) * (Complex.I *
        ((pauli u * pauli p * pauli r).trace * (pauli v * pauli q * pauli s).trace -
          (pauli u * pauli r * pauli p).trace * (pauli v * pauli s * pauli q).trace)).re := by
  have htm : tableMatrix (tens (Pi.single r 1) (Pi.single s 1)) =
      ((1 / 4 : ℝ) : ℂ) • (pauli r ⊗ₖ pauli s) := by
    simp only [tableMatrix]
    rw [Finset.sum_eq_single (r, s)]
    · simp [tens]
    · rintro ⟨a, b⟩ _ hne
      have h0 : tens (Pi.single r (1 : ℝ)) (Pi.single s 1) (a, b) = 0 := by
        simp only [tens, Pi.single_apply]
        by_cases ha : a = r
        · subst ha
          have hb : b ≠ s := fun hb => hne (Prod.ext rfl hb)
          simp [hb]
        · simp [ha]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  change matrixTable (Complex.I • ((pauli p ⊗ₖ pauli q) *
      tableMatrix (tens (Pi.single r 1) (Pi.single s 1)) -
      tableMatrix (tens (Pi.single r 1) (Pi.single s 1)) * (pauli p ⊗ₖ pauli q))) (u, v) = _
  rw [htm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm Complex.I ((1 / 4 : ℝ) : ℂ)]
  simp only [matrixTable, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.trace_kronecker]

private theorem unitaryGen_pauli_left_eq (a : Fin 3) :
    unitaryGen (pauli (some a) ⊗ₖ pauli none) = turnFirstCLM (hatCrossCLM ((-2 : ℝ) • axis a)) := by
  have hbasis : ∀ (r s : Option (Fin 3)),
      unitaryGen (pauli (some a) ⊗ₖ pauli none) (tens (Pi.single r 1) (Pi.single s 1)) =
        turnFirstCLM (hatCrossCLM ((-2 : ℝ) • axis a)) (tens (Pi.single r 1) (Pi.single s 1)) := by
    intro r s
    funext ⟨u, v⟩
    rw [unitaryGen_pauli_apply, turnFirstCLM_tens]
    have hnone : pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    simp only [hnone, Matrix.mul_one, Matrix.one_mul]
    rw [← sub_mul, mul_comm _ (pauli v * pauli s).trace, ← mul_assoc, pauli_mul_tr v s]
    by_cases hvs : v = s
    · subst hvs
      simp only [↓reduceIte]
      rw [mul_assoc Complex.I, re_I_mul_two, ← mul_assoc, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
        pauli_comm_trace]
      rcases u with _ | c <;> rcases r with _ | d
      · simp [tens, hatCrossCLM_apply, hat]
      · simp [tens, hatCrossCLM_apply, hat]
      · have hs0 : space (Pi.single (none : Option (Fin 3)) (1 : ℝ)) = 0 := by
          ext k; simp [space_apply]
        have hc0 : cross3L ((-2 : ℝ) • axis a) 0 = 0 := by ext k; fin_cases k <;> simp [cross3L]
        rw [tens_apply, hatCrossCLM_apply, hs0, hc0]
        simp [hat]
      · have hsd : space (Pi.single (some d) (1 : ℝ)) = axis d := by
          ext k; simp [space_apply, Pi.single_apply, axis, PiLp.single_apply]
        have hcross : ∀ (c : ℝ) (u v : E 3), cross3L (c • u) v = c • cross3L u v := fun c u v => by
          ext k; fin_cases k <;> (simp [cross3L]; ring)
        rw [tens_apply, hatCrossCLM_apply, hsd, hcross]
        simp only [hat, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ↓reduceIte, mul_one,
          Option.elim, PiLp.smul_apply, smul_eq_mul, inner_axis]
        ring
    · simp [hvs, tens]
  ext w p
  have hw : w = ∑ q : Option (Fin 3) × Option (Fin 3),
      w q • tens (Pi.single q.1 1) (Pi.single q.2 1) := by
    funext ⟨u, v⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens]
    rw [Finset.sum_eq_single (u, v)]
    · simp
    · rintro ⟨a', b'⟩ _ hne
      by_cases ha : u = a'
      · subst ha
        have hb : v ≠ b' := fun hb => hne (Prod.ext rfl hb.symm)
        simp [hb]
      · simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hbasis]

private theorem unitaryGen_pauli_right_eq (b : Fin 3) :
    unitaryGen (pauli none ⊗ₖ pauli (some b)) = turnSecondCLM (hatCrossCLM ((-2 : ℝ) • axis b)) := by
  have hbasis : ∀ (r s : Option (Fin 3)),
      unitaryGen (pauli none ⊗ₖ pauli (some b)) (tens (Pi.single r 1) (Pi.single s 1)) =
        turnSecondCLM (hatCrossCLM ((-2 : ℝ) • axis b)) (tens (Pi.single r 1) (Pi.single s 1)) := by
    intro r s
    funext ⟨u, v⟩
    rw [unitaryGen_pauli_apply, turnSecondCLM_tens]
    have hnone : pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    simp only [hnone, Matrix.mul_one, Matrix.one_mul]
    rw [← mul_sub, pauli_mul_tr u r]
    by_cases hur : u = r
    · subst hur
      simp only [↓reduceIte]
      rw [re_I_mul_two, ← mul_assoc, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, pauli_comm_trace]
      rcases v with _ | c <;> rcases s with _ | d
      · simp [tens, hatCrossCLM_apply, hat]
      · simp [tens, hatCrossCLM_apply, hat]
      · have hs0 : space (Pi.single (none : Option (Fin 3)) (1 : ℝ)) = 0 := by
          ext k; simp [space_apply]
        have hc0 : cross3L ((-2 : ℝ) • axis b) 0 = 0 := by ext k; fin_cases k <;> simp [cross3L]
        rw [tens_apply, hatCrossCLM_apply, hs0, hc0]
        simp [hat]
      · have hsd : space (Pi.single (some d) (1 : ℝ)) = axis d := by
          ext k; simp [space_apply, Pi.single_apply, axis, PiLp.single_apply]
        have hcross : ∀ (c : ℝ) (u v : E 3), cross3L (c • u) v = c • cross3L u v := fun c u v => by
          ext k; fin_cases k <;> (simp [cross3L]; ring)
        rw [tens_apply, hatCrossCLM_apply, hsd, hcross]
        simp only [hat, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ↓reduceIte, one_mul,
          Option.elim, PiLp.smul_apply, smul_eq_mul, inner_axis]
        ring
    · simp [hur, tens]
  ext w p
  have hw : w = ∑ q : Option (Fin 3) × Option (Fin 3),
      w q • tens (Pi.single q.1 1) (Pi.single q.2 1) := by
    funext ⟨u, v⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens]
    rw [Finset.sum_eq_single (u, v)]
    · simp
    · rintro ⟨a', b'⟩ _ hne
      by_cases ha : u = a'
      · subst ha
        have hb : v ≠ b' := fun hb => hne (Prod.ext rfl hb.symm)
        simp [hb]
      · simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hbasis]

private theorem form_unitaryGen_pair_blocks (a b : Fin 3) :
    (∀ u x : E 3, form (unitaryGen (pauli (some a) ⊗ₖ pauli (some b))) (hat u) one (hat x) one = 0) ∧
    (∀ v y : E 3, form (unitaryGen (pauli (some a) ⊗ₖ pauli (some b))) one (hat v) one (hat y) = 0) ∧
    (∀ u x y : E 3, form (unitaryGen (pauli (some a) ⊗ₖ pauli (some b))) (hat u) one (hat x) (hat y) =
      (-2 : ℝ) * inner ℝ (axis b) y * inner ℝ u (cross3L (axis a) x)) := by
  have hhat_eq : ∀ x : E 3, hat x = ∑ d : Fin 3, x d • Pi.single (some d) (1 : ℝ) := fun x => by
    funext o
    rcases o with _ | c
    · simp [hat, Pi.single_apply]
    · simp [hat, Pi.single_apply]
  have hone_eq : (one : Row (Fin 3)) = Pi.single none 1 := by
    funext o; rcases o with _ | c <;> simp [one, Pi.single_apply]
  have hev_single : ∀ (u v : Option (Fin 3)) (w : Table (Fin 3)),
      ev (Pi.single u 1) (Pi.single v 1) w = w (u, v) := fun u v w => by
    rw [ev_apply, Finset.sum_eq_single (u, v)]
    · simp [Pi.single_apply]
    · rintro ⟨a', b'⟩ _ hne
      by_cases ha : a' = u
      · subst ha
        have hb : b' ≠ v := fun hb => hne (Prod.ext rfl hb)
        simp [Pi.single_apply, hb]
      · simp [Pi.single_apply, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun u x => ?_, fun v y => ?_, fun u x y => ?_⟩
  · rw [hhat_eq u, hhat_eq x, hone_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_apply, hev_single, unitaryGen_pauli_apply]
    refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => ?_)
    have htr1 : (pauli none * pauli (some b) * pauli none).trace = 0 := by
      have h := pauli_mul_tr none (some b)
      simpa [show pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl] using h
    have htr2 : (pauli none * pauli none * pauli (some b)).trace = 0 := by
      have h := pauli_mul_tr none (some b)
      simpa [show pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl] using h
    simp [htr1, htr2]
  · rw [hhat_eq v, hhat_eq y, hone_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_apply, hev_single, unitaryGen_pauli_apply]
    refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => ?_)
    have htr1 : (pauli none * pauli (some a) * pauli none).trace = 0 := by
      have h := pauli_mul_tr none (some a)
      simpa [show pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl] using h
    have htr2 : (pauli none * pauli none * pauli (some a)).trace = 0 := by
      have h := pauli_mul_tr none (some a)
      simpa [show pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl] using h
    simp [htr1, htr2]
  · rw [hhat_eq u, hhat_eq x, hhat_eq y, hone_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_apply, hev_single, unitaryGen_pauli_apply]
    have hterm : ∀ c d e : Fin 3,
        (1 / 4 : ℝ) * (Complex.I *
          ((pauli (some c) * pauli (some a) * pauli (some d)).trace *
              (pauli none * pauli (some b) * pauli (some e)).trace -
            (pauli (some c) * pauli (some d) * pauli (some a)).trace *
              (pauli none * pauli (some e) * pauli (some b)).trace)).re =
        if b = e then (-2 : ℝ) * inner ℝ (axis c) (cross3L (axis a) (axis d)) else 0 := by
      intro c d e
      have h1 : (pauli none * pauli (some b) * pauli (some e)).trace = if b = e then 2 else 0 := by
        simpa [show pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl] using
          pauli_mul_tr (some b) (some e)
      have h2 : (pauli none * pauli (some e) * pauli (some b)).trace = if b = e then 2 else 0 := by
        rw [show pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl, Matrix.one_mul,
          Matrix.trace_mul_comm]
        simpa using pauli_mul_tr (some b) (some e)
      rw [h1, h2]
      by_cases hbe : b = e
      · subst hbe
        simp only [↓reduceIte, ← sub_mul]
        have hre : (Complex.I * (((pauli (some c) * pauli (some a) * pauli (some d)).trace -
            (pauli (some c) * pauli (some d) * pauli (some a)).trace) * (2 : ℂ))).re =
            (2 : ℝ) * (Complex.I * ((pauli (some c) * pauli (some a) * pauli (some d)).trace -
              (pauli (some c) * pauli (some d) * pauli (some a)).trace)).re := by
          rw [mul_comm _ (2 : ℂ), ← mul_assoc, mul_comm Complex.I (2 : ℂ), mul_assoc,
            show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        rw [hre, pauli_comm_trace]
        ring
      · simp [hbe]
    simp_rw [hterm]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      have hinner_u : inner ℝ u (cross3L (axis a) x) =
          ∑ d : Fin 3, x d * ∑ c : Fin 3, u c * inner ℝ (axis c) (cross3L (axis a) (axis d)) := by
        have hx : cross3L (axis a) x = ∑ d : Fin 3, x d • cross3L (axis a) (axis d) := by
          have h := sum_axis (crossMapL (axis a)) x
          simpa [crossMapL] using h.symm
        rw [hx, inner_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [inner_smul_right, PiLp.inner_apply]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [inner_axis]; ring
      rw [hinner_u, inner_axis, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · intro e _ heb
      simp [heb.symm]
    · intro h; exact absurd (Finset.mem_univ b) h

private theorem unitaryGen_add
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    unitaryGen (A + B) = unitaryGen A + unitaryGen B := by
  ext w p
  change matrixTable (Complex.I • ((A + B) * tableMatrix w - tableMatrix w * (A + B))) p =
    matrixTable (Complex.I • (A * tableMatrix w - tableMatrix w * A)) p +
      matrixTable (Complex.I • (B * tableMatrix w - tableMatrix w * B)) p
  have hadd : ∀ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      matrixTable X p + matrixTable Y p = matrixTable (X + Y) p := fun X Y => by
    simp [matrixTable, Matrix.mul_add, trace_add]
  rw [hadd]
  refine congrArg (fun M => matrixTable M p) ?_
  rw [Matrix.add_mul, Matrix.mul_add, ← smul_add]
  refine congrArg (Complex.I • ·) ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

private theorem unitaryGen_smul_real (c : ℝ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    unitaryGen ((c : ℂ) • A) = c • unitaryGen A := by
  ext w p
  change matrixTable (Complex.I • (((c : ℂ) • A) * tableMatrix w -
      tableMatrix w * ((c : ℂ) • A))) p =
    c * matrixTable (Complex.I • (A * tableMatrix w - tableMatrix w * A)) p
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm Complex.I (c : ℂ)]
  simp only [matrixTable, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem unitaryGen_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    unitaryGen (∑ i ∈ s, f i) = ∑ i ∈ s, unitaryGen (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext w p
    change matrixTable (Complex.I • (0 * tableMatrix w - tableMatrix w * 0)) p = 0
    simp [matrixTable]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, unitaryGen_add, ih]

private theorem unitaryGen_pauli_00 :
    unitaryGen (pauli none ⊗ₖ pauli none) = 0 := by
  ext w p
  have h1 : (pauli none ⊗ₖ pauli none : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [pauli, Matrix.kroneckerMap_apply]
  change matrixTable (Complex.I • ((pauli none ⊗ₖ pauli none) * tableMatrix w -
    tableMatrix w * (pauli none ⊗ₖ pauli none))) p = 0
  rw [h1, Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero]
  simp [matrixTable]

private theorem unitaryGen_comm
    {A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    unitaryGen A * unitaryGen B - unitaryGen B * unitaryGen A =
      unitaryGen (Complex.I • (A * B - B * A)) := by
  have hjac : ∀ X Y Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Complex.I • (X * (Complex.I • (Y * Z - Z * Y)) - (Complex.I • (Y * Z - Z * Y)) * X) -
      Complex.I • (Y * (Complex.I • (X * Z - Z * X)) - (Complex.I • (X * Z - Z * X)) * Y) =
      Complex.I • ((Complex.I • (X * Y - Y * X)) * Z - Z * (Complex.I • (X * Y - Y * X))) := by
    intro X Y Z
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    noncomm_ring
  ext w p
  have hM : (tableMatrix w).IsHermitian := tableMatrix_isHermitian w
  have hI : ∀ {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      X.IsHermitian → Y.IsHermitian → (Complex.I • (X * Y - Y * X)).IsHermitian := by
    intro X Y hX hY
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      hX.eq, hY.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  change matrixTable (Complex.I • (A * tableMatrix (matrixTable (Complex.I • (B * tableMatrix w -
      tableMatrix w * B))) -
      tableMatrix (matrixTable (Complex.I • (B * tableMatrix w - tableMatrix w * B))) * A)) p -
    matrixTable (Complex.I • (B * tableMatrix (matrixTable (Complex.I • (A * tableMatrix w -
      tableMatrix w * A))) -
      tableMatrix (matrixTable (Complex.I • (A * tableMatrix w - tableMatrix w * A))) * B)) p =
    matrixTable (Complex.I • ((Complex.I • (A * B - B * A)) * tableMatrix w -
      tableMatrix w * (Complex.I • (A * B - B * A)))) p
  rw [tableMatrix_matrixTable (hI hB hM), tableMatrix_matrixTable (hI hA hM)]
  have hsub : ∀ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      matrixTable X p - matrixTable Y p = matrixTable (X - Y) p := fun X Y => by
    simp [matrixTable, Matrix.mul_sub, trace_sub]
  rw [hsub, hjac A B (tableMatrix w)]

private theorem flipSecondYOp_conj_left (a : Fin 3) :
    flipSecondYOp * unitaryGen (pauli (some a) ⊗ₖ pauli none) * flipSecondYOp =
      unitaryGen (pauli (some a) ⊗ₖ pauli none) := by
  rw [unitaryGen_pauli_left_eq]
  ext w ⟨p, q⟩
  simp only [mul_apply_eq_comp]
  change flipSecondY (turnFirstCLM (hatCrossCLM ((-2 : ℝ) • axis a)) (flipSecondY w)) (p, q) =
    hatCrossCLM ((-2 : ℝ) • axis a) (fun o => w (o, q)) p
  by_cases hq : q = some 1
  · subst hq
    have hrow : (fun o => flipSecondY w (o, some 1)) = -(fun o => w (o, some 1)) := by
      funext o; simp [flipSecondY]
    change -(hatCrossCLM ((-2 : ℝ) • axis a) (fun o => flipSecondY w (o, some 1)) p) = _
    rw [hrow, map_neg, Pi.neg_apply, neg_neg]
  · have hrow : (fun o => flipSecondY w (o, q)) = fun o => w (o, q) := by
      funext o; simp [flipSecondY, hq]
    simp only [flipSecondY, hq, ↓reduceIte]
    change hatCrossCLM ((-2 : ℝ) • axis a) (fun o => flipSecondY w (o, q)) p = _
    rw [hrow]

private theorem flipSecondYOp_conj_right (b : Fin 3) :
    flipSecondYOp * unitaryGen (pauli none ⊗ₖ pauli (some b)) * flipSecondYOp =
      (if b = 1 then (1 : ℝ) else -1) • unitaryGen (pauli none ⊗ₖ pauli (some b)) := by
  rw [unitaryGen_pauli_right_eq]
  ext w ⟨p, q⟩
  simp only [mul_apply_eq_comp]
  change flipSecondY (turnSecondCLM (hatCrossCLM ((-2 : ℝ) • axis b)) (flipSecondY w)) (p, q) =
    (if b = 1 then (1 : ℝ) else -1) *
      hatCrossCLM ((-2 : ℝ) • axis b) (fun o => w (p, o)) q
  rcases q with _ | c
  · simp [flipSecondY, turnSecondCLM, hatCrossCLM_apply, hat]
  · fin_cases b <;> fin_cases c <;>
      simp [flipSecondY, turnSecondCLM, hatCrossCLM_apply, cross3L, hat, space_apply, axis,
        PiLp.single_apply]

private theorem unitaryGen_local_of_no_pair_coeff
    {H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH₀ : H₀.IsHermitian)
    (h0 : ∀ a b : Fin 3, matrixTable H₀ (some a, some b) = 0) :
    unitaryGen H₀ =
      (∑ a : Fin 3, ((1 / 4 : ℝ) * matrixTable H₀ (some a, none)) •
        unitaryGen (pauli (some a) ⊗ₖ pauli none)) +
      (∑ b : Fin 3, ((1 / 4 : ℝ) * matrixTable H₀ (none, some b)) •
        unitaryGen (pauli none ⊗ₖ pauli (some b))) := by
  have hHeq : H₀ = ∑ p : Option (Fin 3) × Option (Fin 3),
      (((1 / 4 : ℝ) * matrixTable H₀ p : ℝ) : ℂ) • (pauli p.1 ⊗ₖ pauli p.2) := by
    conv_lhs => rw [← tableMatrix_matrixTable hH₀]
    simp only [tableMatrix, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  conv_lhs => rw [hHeq, unitaryGen_sum]
  simp only [unitaryGen_smul_real, Fintype.sum_prod_type, Fintype.sum_option,
    unitaryGen_pauli_00, smul_zero, zero_add, h0, mul_zero, zero_smul, Finset.sum_const_zero,
    add_zero]
  rw [add_comm]

private theorem keeps_twoQubitTables_unitaryGen :
    ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps twoQubitTables (unitaryGen H) := by
  have hcl : closure (Set.range twoQubitPair.table) = twoQubitTables :=
    twoQubitPair_witness.2.2.2.2.1
  have hK := twoQubitPair.chanceTables
  have hl := twoQubitPair.adjoin_first (by decide) twoQubitPair_witness.1
  have hr := twoQubitPair.adjoin_second (by decide) twoQubitPair_witness.2.1
  have hint := twoQubitPair.coupling_of_interacts twoQubitPair_witness.2.2.1
  rw [hcl] at hK hl hr hint
  rcases keeps_unitaryGen_or_partialTranspose hK hl hr hint with hU | hU
  · exact hU
  · exfalso
    have hK' : ChanceTables (flipSecondY '' twoQubitTables) := chanceTables_flipSecondY_L hK
    have hconv' : Convex ℝ (flipSecondY '' twoQubitTables) := by
      have hconv2 : Convex ℝ twoQubitTables := by
        rw [← range_twoQubitPair_table]
        rintro _ ⟨ρ₁, rfl⟩ _ ⟨ρ₂, rfl⟩ a b ha hb hab
        refine ⟨(quantum (Fin 2 × Fin 2)).mix ρ₁ ρ₂ a b ha hb hab, ?_⟩
        rw [twoQubitPair_table_eq, twoQubitPair_table_eq, twoQubitPair_table_eq]
        funext ⟨p, q⟩
        simp only [matrixTable, StateSpace.mix, Matrix.mul_add, Matrix.mul_smul, trace_add,
          trace_smul, Complex.add_re, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1 <;> simp [Complex.real_smul]
      exact hconv2.linear_image flipSecondYOp.toLinearMap
    have heq : flipSecondY '' twoQubitTables = twoQubitTables :=
      Set.Subset.antisymm (subset_twoQubitTables_of_keeps_unitaryGen hK' hU)
        (twoQubitTables_subset_of_keeps_unitaryGen hK' hconv' hU)
    rw [← partialTransposeTables_eq_image_flipSecondY] at heq
    exact twoQubitTables_ne_partialTransposeTables heq.symm

private theorem keeps_twoQubitTables_exists_unitaryGen
    {A : Table (Fin 3) →L[ℝ] Table (Fin 3)} (hA : Keeps twoQubitTables A) :
    ∃ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian ∧ A = unitaryGen H := by
  have hK : ChanceTables twoQubitTables := by
    have h := twoQubitPair.chanceTables
    rwa [twoQubitPair_witness.2.2.2.2.1] at h
  have hG : FlowAlgebra (ChanceTables.generators twoQubitTables) := hK.flowAlgebra
  have hqA : form A ∈ ChanceTables.generators twoQubitTables := ⟨A, hA, rfl⟩
  obtain ⟨q₂, hch⟩ := hG.chances (form A) hqA
  let Lrot : Module.End ℝ (E 3) :=
    { toFun := fun x => WithLp.toLp 2 fun i => form A (hat (axis i)) one (hat x) one
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  have hLskew : ∀ x y : E 3, inner ℝ (Lrot x) y = -inner ℝ x (Lrot y) := fun x y => by
    have h1 : ∀ u v : E 3, inner ℝ u (Lrot v) = form A (hat u) one (hat v) one := fun u v => by
      rw [← FlowAlgebra.sum_first (form A) one (hat v) one u, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [Lrot]
    rw [real_inner_comm, h1 y x, h1 x y, hch.alt_left]
  let vL : E 3 := skewVecL Lrot
  have hLrot : ∀ u x : E 3, form A (hat u) one (hat x) one = inner ℝ u (cross3L vL x) := fun u x => by
    have h1 : inner ℝ u (Lrot x) = form A (hat u) one (hat x) one := by
      rw [← FlowAlgebra.sum_first (form A) one (hat x) one u, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [Lrot]
    rw [← h1, skew_eq_crossMapL Lrot hLskew]
    rfl
  let Rrot : Module.End ℝ (E 3) :=
    { toFun := fun y => WithLp.toLp 2 fun i => form A one (hat (axis i)) one (hat y)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  have hRskew : ∀ x y : E 3, inner ℝ (Rrot x) y = -inner ℝ x (Rrot y) := fun x y => by
    have h1 : ∀ u v : E 3, inner ℝ u (Rrot v) = form A one (hat u) one (hat v) := fun u v => by
      have hs := FlowAlgebra.sum_first (form A).swap one (hat v) one u
      simp only [FourForm.swap_apply] at hs
      rw [← hs, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [Rrot]
    rw [real_inner_comm, h1 y x, h1 x y, hch.alt_right]
  let vR : E 3 := skewVecL Rrot
  have hRrot : ∀ v y : E 3, form A one (hat v) one (hat y) = inner ℝ v (cross3L vR y) := fun v y => by
    have h1 : inner ℝ v (Rrot y) = form A one (hat v) one (hat y) := by
      have hs := FlowAlgebra.sum_first (form A).swap one (hat y) one v
      simp only [FourForm.swap_apply] at hs
      rw [← hs, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [Rrot]
    rw [← h1, skew_eq_crossMapL Rrot hRskew]
    rfl
  let mC : Fin 3 → E 3 := fun b => skewVecL (FlowAlgebra.turnOf (form A) (axis b))
  have hmC : ∀ (b : Fin 3) (u x : E 3),
      form A (hat u) one (hat x) (hat (axis b)) = inner ℝ u (cross3L (mC b) x) := fun b u x => by
    have hsk : ∀ y z, inner ℝ (FlowAlgebra.turnOf (form A) (axis b) y) z =
        -inner ℝ y (FlowAlgebra.turnOf (form A) (axis b) z) := fun y z => by
      have h := hG.alt_turnOf hqA (axis b) y z
      linarith
    rw [← FlowAlgebra.inner_turnOf (form A) (axis b) u x, skew_eq_crossMapL _ hsk]
    rfl
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (∑ a : Fin 3, ((-vL a / 2 : ℝ) : ℂ) • (pauli (some a) ⊗ₖ pauli none)) +
    (∑ b : Fin 3, ((-vR b / 2 : ℝ) : ℂ) • (pauli none ⊗ₖ pauli (some b))) +
    (∑ a : Fin 3, ∑ b : Fin 3, ((-mC b a / 2 : ℝ) : ℂ) • (pauli (some a) ⊗ₖ pauli (some b)))
  have hH : H.IsHermitian := by
    have hp_herm : ∀ p q : Option (Fin 3), (pauli p ⊗ₖ pauli q).IsHermitian := fun p q => by
      rw [IsHermitian, conjTranspose_kronecker, (pauli_herm p).eq, (pauli_herm q).eq]
    have hsm : ∀ (c : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        M.IsHermitian → ((c : ℂ) • M).IsHermitian := fun c M hM => by
      rw [IsHermitian, conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]
    have hsum3 : ∀ (f : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        (∀ i : Fin 3, (f i).IsHermitian) → (∑ i : Fin 3, f i).IsHermitian := fun f hf => by
      rw [IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (hf i).eq
    refine IsHermitian.add (IsHermitian.add ?_ ?_) ?_
    · exact hsum3 _ fun a => hsm _ _ (hp_herm _ _)
    · exact hsum3 _ fun b => hsm _ _ (hp_herm _ _)
    · exact hsum3 _ fun a => hsum3 _ fun b => hsm _ _ (hp_herm _ _)
  have hgenH : unitaryGen H =
      (∑ a : Fin 3, (-vL a / 2 : ℝ) • unitaryGen (pauli (some a) ⊗ₖ pauli none)) +
      (∑ b : Fin 3, (-vR b / 2 : ℝ) • unitaryGen (pauli none ⊗ₖ pauli (some b))) +
      (∑ a : Fin 3, ∑ b : Fin 3, (-mC b a / 2 : ℝ) • unitaryGen (pauli (some a) ⊗ₖ pauli (some b))) := by
    simp only [H, unitaryGen_add, unitaryGen_sum, unitaryGen_smul_real]
  let W : Table (Fin 3) →L[ℝ] Table (Fin 3) := A - unitaryGen H
  have hW : Keeps twoQubitTables W := by
    have hneg : Keeps twoQubitTables (-unitaryGen H) := by
      simpa [neg_one_smul] using (keeps_twoQubitTables_unitaryGen H hH).smul (-1 : ℝ)
    simpa [W, sub_eq_add_neg] using hA.add isClosed_twoQubitTables hneg
  have hqW : form W ∈ ChanceTables.generators twoQubitTables := ⟨W, hW, rfl⟩
  have hform_sub : ∀ ξ η ζ θ, form W ξ η ζ θ = form A ξ η ζ θ - form (unitaryGen H) ξ η ζ θ :=
    fun ξ η ζ θ => by simp [W, form_apply]
  have hform_left : ∀ (a : Fin 3) (ξ η ζ θ : Row (Fin 3)),
      form (unitaryGen (pauli (some a) ⊗ₖ pauli none)) ξ η ζ θ =
        dot ξ (hatCrossCLM ((-2 : ℝ) • axis a) ζ) * dot η θ := fun a ξ η ζ θ => by
    rw [form_apply, unitaryGen_pauli_left_eq, turnFirstCLM_tens, ev_tens]
  have hform_right : ∀ (b : Fin 3) (ξ η ζ θ : Row (Fin 3)),
      form (unitaryGen (pauli none ⊗ₖ pauli (some b))) ξ η ζ θ =
        dot ξ ζ * dot η (hatCrossCLM ((-2 : ℝ) • axis b) θ) := fun b ξ η ζ θ => by
    rw [form_apply, unitaryGen_pauli_right_eq, turnSecondCLM_tens, ev_tens]
  have hdot_hc : ∀ (u v x : E 3), dot (hat u) (hatCrossCLM v (hat x)) = inner ℝ u (cross3L v x) :=
    fun u v x => by
      have h1 : hatCrossCLM v (hat x) = hat (cross3L v x) := by
        funext o; rw [hatCrossCLM_apply, space_hat]
      rw [h1, dot_hat, space_hat]
  have hdot_hc_one : ∀ (v : E 3), hatCrossCLM v (one : Row (Fin 3)) = 0 := fun v => by
    have h0 : cross3L v 0 = 0 := by ext i; fin_cases i <;> simp [cross3L]
    funext o; rw [hatCrossCLM_apply, space_one, h0]; rcases o with _ | a <;> simp [hat]
  have hdot_one_one : dot (one : Row (Fin 3)) one = 1 := by simp [dot_one, one]
  have hdot_one_hat : ∀ x : E 3, dot (one : Row (Fin 3)) (hat x) = 0 := fun x => by
    simp [dot_one, hat]
  have hdot_hat_one : ∀ x : E 3, dot (hat x) (one : Row (Fin 3)) = 0 := fun x => by
    simp [dot_hat, space_one]
  have hdot_zero : ∀ ξ : Row (Fin 3), dot ξ 0 = 0 := fun ξ => by simp [dot]
  have hdot_one_hc : ∀ (v z : E 3), dot (one : Row (Fin 3)) (hatCrossCLM v (hat z)) = 0 :=
    fun v z => by
      have h1 : hatCrossCLM v (hat z) = hat (cross3L v z) := by
        funext o; rw [hatCrossCLM_apply, space_hat]
      rw [h1, hdot_one_hat]
  have hcross_scale : ∀ (a : Fin 3) (x : E 3),
      cross3L ((-2 : ℝ) • axis a) x = (-2 : ℝ) • cross3L (axis a) x := fun a x => by
    ext i; fin_cases a <;> fin_cases i <;> simp [cross3L, axis]
  have hcross_lin : ∀ (u v x : E 3),
      ∑ a : Fin 3, (-v a / 2 : ℝ) * inner ℝ u (cross3L ((-2 : ℝ) • axis a) x) =
        inner ℝ u (cross3L v x) := by
    intro u v x
    have hsum_c : cross3L v x = ∑ a : Fin 3, v a • cross3L (axis a) x := by
      ext i; fin_cases i <;> (simp [cross3L, axis, PiLp.single_apply, Fin.sum_univ_three]; ring)
    rw [hsum_c, inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcross_scale, inner_smul_right, inner_smul_right]
    ring
  have hWLrot : ∀ u x : E 3, form W (hat u) one (hat x) one = 0 := fun u x => by
    rw [hform_sub, hLrot, hgenH]
    simp only [form_add, form_sum, form_smul, hform_left, hform_right,
      (form_unitaryGen_pair_blocks _ _).1, hdot_hc, hdot_hc_one, hdot_zero, hdot_one_one,
      hdot_hat_one, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hcross_lin u vL x, sub_self]
  have hWRrot : ∀ v y : E 3, form W one (hat v) one (hat y) = 0 := fun v y => by
    rw [hform_sub, hRrot, hgenH]
    simp only [form_add, form_sum, form_smul, hform_left, hform_right,
      (form_unitaryGen_pair_blocks _ _).2.1, hdot_hc, hdot_hc_one, hdot_zero, hdot_one_one,
      hdot_one_hat, hdot_hat_one, one_mul, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero]
    rw [hcross_lin v vR y, sub_self]
  have hWLcoup : ∀ u x y : E 3, form W (hat u) one (hat x) (hat y) = 0 := fun u x y => by
    have hy : y = ∑ b : Fin 3, y b • axis b := (sum_axis LinearMap.id y).symm
    have hA_y : form A (hat u) one (hat x) (hat y) =
        ∑ b : Fin 3, y b * inner ℝ u (cross3L (mC b) x) := by
      conv_lhs => rw [hy]
      rw [map_sum]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [hmC]
    rw [hform_sub, hA_y, hgenH]
    simp only [form_add, form_sum, form_smul, hform_left, hform_right,
      (form_unitaryGen_pair_blocks _ _).2.2, hdot_hc, hdot_hc_one, hdot_one_hc, hdot_zero,
      hdot_one_one, hdot_one_hat, hdot_hat_one, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_comm]
    have hpair : ∑ b : Fin 3, ∑ a : Fin 3,
        (-mC b a / 2) * (-2 * inner ℝ (axis b) y * inner ℝ u (cross3L (axis a) x)) =
        ∑ b : Fin 3, y b * inner ℝ u (cross3L (mC b) x) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_axis, ← hcross_lin u (mC b) x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcross_scale, inner_smul_right]
      ring
    rw [hpair, sub_self]
  have hWRcoup : ∀ v x y : E 3, form W one (hat v) (hat x) (hat y) = 0 := fun v x y => by
    have h := hG.swap.first_eq_zero (q := (form W).swap) (by simpa [swap_swap] using hqW)
      (fun u a b => by simpa [FourForm.swap_apply] using hWLcoup u b a) v y x
    simpa [FourForm.swap_apply] using h
  have hformW0 : form W = 0 := by
    refine LinearMap.ext fun ξ => LinearMap.ext fun η =>
      LinearMap.ext fun ζ => LinearMap.ext fun θ => ?_
    rw [ReadByParts.eq_parts hG hqW hWLcoup hWRcoup,
      ReadByParts.dot_firstPart, ReadByParts.dot_firstPart, FourForm.swap_apply,
      hWLrot, hWRrot]
    simp
  have hW0 : W = 0 := form_injectiveL (by rw [hformW0]; ext; simp [form])
  exact ⟨H, hH, sub_eq_zero.1 hW0⟩

private theorem su4_local_turns_of_adjoin {L : Set (Table (Fin 3) →L[ℝ] Table (Fin 3))}
    (hadd : ∀ A ∈ L, ∀ B ∈ L, A + B ∈ L) (hsmul : ∀ (c : ℝ), ∀ A ∈ L, c • A ∈ L)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L)
    (hturns : ∀ ω ω' : (ball 3).states, ‖(ω : E 3)‖ = 1 → ‖(ω' : E 3)‖ = 1 →
      ∃ (φ : Motion (ball 3)) (Y : Row (Fin 3) →L[ℝ] Row (Fin 3)) (t : ℝ) (A : Module.End ℝ (E 3)),
        turnFirstCLM Y ∈ L ∧ Turning φ Y A ∧ φ.flow t ω = ω') :
    ∀ a : Fin 3, unitaryGen (pauli (some a) ⊗ₖ pauli none) ∈ L := by
  let S : Submodule ℝ (E 3) :=
    { carrier := {v : E 3 | ∑ a : Fin 3, v a • unitaryGen (pauli (some a) ⊗ₖ pauli none) ∈ L}
      add_mem' := fun {u v} hu hv => by
        have h : ∑ a : Fin 3, (u + v) a • unitaryGen (pauli (some a) ⊗ₖ pauli none) =
            (∑ a : Fin 3, u a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) +
            (∑ a : Fin 3, v a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by simp [add_smul]
        rw [Set.mem_ofPred_eq, h]
        exact hadd _ hu _ hv
      zero_mem' := by
        have h : ∑ a : Fin 3, (0 : E 3) a • unitaryGen (pauli (some a) ⊗ₖ pauli none) = 0 := by
          simp
        rw [Set.mem_ofPred_eq, h]
        obtain ⟨φ, Y, t, A, hYL, -, -⟩ := hturns ⟨axis 0, mem_closedBall_zero_iff.2 (by simp)⟩
          ⟨axis 0, mem_closedBall_zero_iff.2 (by simp)⟩ (by simp) (by simp)
        simpa using hsmul 0 _ hYL
      smul_mem' := fun c v hv => by
        have h : ∑ a : Fin 3, (c • v) a • unitaryGen (pauli (some a) ⊗ₖ pauli none) =
            c • ∑ a : Fin 3, v a • unitaryGen (pauli (some a) ⊗ₖ pauli none) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => by simp [smul_smul]
        rw [Set.mem_ofPred_eq, h]
        exact hsmul c _ hv }
  have hturn_eq : ∀ {Y : Row (Fin 3) →L[ℝ] Row (Fin 3)} {A : Module.End ℝ (E 3)},
      Y one = 0 → (∀ x, Y (hat x) = hat (A x)) →
      (∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) →
      turnFirstCLM Y =
        ∑ a : Fin 3, (-skewVecL A a / 2 : ℝ) • unitaryGen (pauli (some a) ⊗ₖ pauli none) := by
    intro Y A h1 hh hsk
    have hY_eq : Y = hatCrossCLM (skewVecL A) := by
      ext ξ o
      have hc0 : cross3L (skewVecL A) 0 = 0 := by ext i; fin_cases i <;> simp [cross3L]
      conv_lhs => rw [row_eq ξ, map_add, map_smul, h1, hh, skew_eq_crossMapL A hsk]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add,
        hatCrossCLM_apply]
      rfl
    have hcomb : hatCrossCLM (skewVecL A) =
        ∑ a : Fin 3, (-skewVecL A a / 2 : ℝ) • hatCrossCLM ((-2 : ℝ) • axis a) := by
      ext ξ o
      rw [hatCrossCLM_apply, clm_finset_sum_apply, Finset.sum_apply]
      have hterm : ∀ a : Fin 3,
          (((-skewVecL A a / 2 : ℝ) • hatCrossCLM ((-2 : ℝ) • axis a)) ξ) o =
            (-skewVecL A a / 2 : ℝ) * hat (cross3L ((-2 : ℝ) • axis a) (space ξ)) o :=
        fun _ => rfl
      simp_rw [hterm]
      rcases o with _ | i
      · simp [hat]
      · simp only [hat, Option.elim, cross3L, Fin.sum_univ_three]
        fin_cases i <;> (simp [axis, PiLp.single_apply]; ring)
    rw [hY_eq, hcomb]
    ext w p
    change (∑ a : Fin 3, (-skewVecL A a / 2 : ℝ) • hatCrossCLM ((-2 : ℝ) • axis a))
        (fun o => w (o, p.2)) p.1 =
      (∑ a : Fin 3, (-skewVecL A a / 2 : ℝ) • unitaryGen (pauli (some a) ⊗ₖ pauli none)) w p
    rw [clm_finset_sum_apply, clm_finset_sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (-skewVecL A a / 2 : ℝ) * hatCrossCLM ((-2 : ℝ) • axis a) (fun o => w (o, p.2)) p.1 =
      (-skewVecL A a / 2 : ℝ) * unitaryGen (pauli (some a) ⊗ₖ pauli none) w p
    rw [unitaryGen_pauli_left_eq]
    rfl
  have hS_cross : ∀ u ∈ S, ∀ v ∈ S, cross3L u v ∈ S := by
    intro u hu v hv
    have hpauli_comm2 : ∀ a b : Fin 3,
        Complex.I • (pauli (some a) * pauli (some b) - pauli (some b) * pauli (some a)) =
          ∑ c : Fin 3, (((-2 : ℝ) * cross3L (axis a) (axis b) c : ℝ) : ℂ) • pauli (some c) := by
      intro a b
      fin_cases a <;> fin_cases b <;> (
        ext x y
        fin_cases x <;> fin_cases y <;>
          (apply Complex.ext <;>
            simp [pauli, cross3L, axis, PiLp.single_apply, Fin.sum_univ_three] <;>
            try norm_num))
    have hcomm_uv :
        (∑ a : Fin 3, u a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) *
          (∑ b : Fin 3, v b • unitaryGen (pauli (some b) ⊗ₖ pauli none)) -
        (∑ b : Fin 3, v b • unitaryGen (pauli (some b) ⊗ₖ pauli none)) *
          (∑ a : Fin 3, u a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) =
        (-2 : ℝ) • ∑ c : Fin 3, (cross3L u v c) • unitaryGen (pauli (some c) ⊗ₖ pauli none) := by
      have hpauli_comm : ∀ a b : Fin 3,
          unitaryGen (pauli (some a) ⊗ₖ pauli none) * unitaryGen (pauli (some b) ⊗ₖ pauli none) -
          unitaryGen (pauli (some b) ⊗ₖ pauli none) * unitaryGen (pauli (some a) ⊗ₖ pauli none) =
          (-2 : ℝ) • ∑ c : Fin 3,
            (cross3L (axis a) (axis b) c) • unitaryGen (pauli (some c) ⊗ₖ pauli none) := by
        intro a b
        have hh : ∀ k : Fin 3, (pauli (some k) ⊗ₖ pauli none).IsHermitian := fun k => by
          rw [IsHermitian, conjTranspose_kronecker, (pauli_herm _).eq, (pauli_herm _).eq]
        rw [unitaryGen_comm (hh a) (hh b)]
        have hmat : Complex.I • ((pauli (some a) ⊗ₖ pauli none) * (pauli (some b) ⊗ₖ pauli none) -
            (pauli (some b) ⊗ₖ pauli none) * (pauli (some a) ⊗ₖ pauli none)) =
            ∑ c : Fin 3, (((-2 : ℝ) * cross3L (axis a) (axis b) c : ℝ) : ℂ) •
              (pauli (some c) ⊗ₖ pauli none) := by
          have hnone : pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hnone, Matrix.mul_one,
            ← kronecker_sub_left, ← Matrix.smul_kronecker, hpauli_comm2 a b,
            kronecker_sum_left]
          refine Finset.sum_congr rfl fun c _ => Matrix.smul_kronecker _ _ _
        rw [hmat, unitaryGen_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [unitaryGen_smul_real, smul_smul]
      have hlin : (∑ a : Fin 3, u a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) *
            (∑ b : Fin 3, v b • unitaryGen (pauli (some b) ⊗ₖ pauli none)) -
          (∑ b : Fin 3, v b • unitaryGen (pauli (some b) ⊗ₖ pauli none)) *
            (∑ a : Fin 3, u a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) =
          ∑ a : Fin 3, ∑ b : Fin 3, (u a * v b) •
            (unitaryGen (pauli (some a) ⊗ₖ pauli none) * unitaryGen (pauli (some b) ⊗ₖ pauli none) -
             unitaryGen (pauli (some b) ⊗ₖ pauli none) * unitaryGen (pauli (some a) ⊗ₖ pauli none)) := by
        have h1 : (∑ a : Fin 3, u a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) *
            (∑ b : Fin 3, v b • unitaryGen (pauli (some b) ⊗ₖ pauli none)) =
            ∑ a : Fin 3, ∑ b : Fin 3, (u a * v b) •
              (unitaryGen (pauli (some a) ⊗ₖ pauli none) * unitaryGen (pauli (some b) ⊗ₖ pauli none)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        have h2 : (∑ b : Fin 3, v b • unitaryGen (pauli (some b) ⊗ₖ pauli none)) *
            (∑ a : Fin 3, u a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) =
            ∑ a : Fin 3, ∑ b : Fin 3, (u a * v b) •
              (unitaryGen (pauli (some b) ⊗ₖ pauli none) * unitaryGen (pauli (some a) ⊗ₖ pauli none)) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => (smul_sub _ _ _).symm
      rw [hlin]
      simp_rw [hpauli_comm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hswap : (∑ b : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3,
            (u a * v b * (-2 * cross3L (axis a) (axis b) c)) •
              unitaryGen (pauli (some c) ⊗ₖ pauli none)) =
          ∑ c : Fin 3, (∑ b : Fin 3, ∑ a : Fin 3, u a * v b * (-2 * cross3L (axis a) (axis b) c)) •
            unitaryGen (pauli (some c) ⊗ₖ pauli none) := by
        have hinner : ∀ b : Fin 3, (∑ a : Fin 3, ∑ c : Fin 3,
              (u a * v b * (-2 * cross3L (axis a) (axis b) c)) •
                unitaryGen (pauli (some c) ⊗ₖ pauli none)) =
            ∑ c : Fin 3, (∑ a : Fin 3, u a * v b * (-2 * cross3L (axis a) (axis b) c)) •
              unitaryGen (pauli (some c) ⊗ₖ pauli none) := fun b => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
      rw [hswap]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcoeff : ∑ b : Fin 3, ∑ a : Fin 3, u a * v b * (-2 * cross3L (axis a) (axis b) c) =
          (-2 : ℝ) * cross3L u v c := by
        fin_cases c <;> (simp [cross3L, axis, PiLp.single_apply, Fin.sum_univ_three]; ring)
      rw [hcoeff]
    have hc := hcomm _ hu _ hv
    rw [hcomm_uv] at hc
    have hres := hsmul (-1 / 2 : ℝ) _ hc
    rw [smul_smul, show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, one_smul] at hres
    exact hres
  have hadj : Algebra.adjoin ℝ (crossMapL '' (S : Set (E 3))) = ⊤ := by
    refine eq_top_iff.2 (le_trans (ge_of_eq ?_) (Algebra.adjoin_mono (s := crossMapL '' (S : Set (E 3)))
      (fun _ h => h)))
    refine adjoin_turnings_eq_top (by decide : Odd 3) (crossMapL '' (S : Set (E 3)))
      (by rintro _ ⟨v, -, rfl⟩ x y
          simp [crossMapL, PiLp.inner_apply, Fin.sum_univ_three, cross3L]
          ring)
      (fun ω ω' hω hω' => ?_)
    obtain ⟨φ, Y, t, A, hYL, hY, ht⟩ := hturns ω ω' hω hω'
    have hv : (-1 / 2 : ℝ) • skewVecL A ∈ S := by
      change ∑ a : Fin 3, ((-1 / 2 : ℝ) • skewVecL A) a •
        unitaryGen (pauli (some a) ⊗ₖ pauli none) ∈ L
      have heq := hturn_eq hY.one hY.hat hY.skew
      have hsimp : (∑ a : Fin 3, ((-1 / 2 : ℝ) • skewVecL A) a •
          unitaryGen (pauli (some a) ⊗ₖ pauli none)) = turnFirstCLM Y := by
        rw [heq]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; simp; ring
      rwa [hsimp]
    have hsv : skewVecL A ∈ S := by
      have := S.smul_mem (-2 : ℝ) hv
      rwa [smul_smul, show (-2 : ℝ) * (-1 / 2 : ℝ) = 1 by norm_num, one_smul] at this
    exact ⟨φ, Y, t, A, ⟨skewVecL A, hsv, (skew_eq_crossMapL A hY.skew).symm⟩, hY, ht⟩
  have hStop : S = ⊤ := by
    by_contra hne
    have hne_bot : S ≠ ⊥ := by
      intro hbot
      have hzero : crossMapL '' (S : Set (E 3)) ⊆ {0} := by
        rintro _ ⟨v, hv, rfl⟩
        have hv0 : v = 0 := (Submodule.mem_bot ℝ).1 (hbot ▸ hv)
        subst hv0
        exact Set.mem_singleton_iff.2 (LinearMap.ext fun x => by
          ext i; fin_cases i <;> simp [crossMapL, cross3L])
      let scal : Subalgebra ℝ (Module.End ℝ (E 3)) :=
        { carrier := {T | ∃ c : ℝ, T = c • 1}
          mul_mem' := by
            rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
            exact ⟨c * d, LinearMap.ext fun x => by simp [smul_smul, mul_comm]⟩
          one_mem' := ⟨1, by simp⟩
          add_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, by simp [add_smul]⟩
          zero_mem' := ⟨0, by simp⟩
          algebraMap_mem' := fun c => ⟨c, LinearMap.ext fun x => by simp [Module.algebraMap_end_apply]⟩ }
      have hle : Algebra.adjoin ℝ (crossMapL '' (S : Set (E 3))) ≤ scal :=
        Algebra.adjoin_le (Set.Subset.trans hzero (by rintro _ rfl; exact ⟨0, by simp⟩))
      rw [hadj] at hle
      have hmem : ((innerSL ℝ (axis 0)).toLinearMap.smulRight (axis 1)) ∈ scal := hle trivial
      rcases hmem with ⟨c, hc⟩
      have h0 := congrArg (fun T : Module.End ℝ (E 3) => (T (axis 0)) 0) hc
      have h1 := congrArg (fun T : Module.End ℝ (E 3) => (T (axis 0)) 1) hc
      simp [inner_axis, axis, PiLp.single_apply] at h0 h1
    obtain ⟨v₁, hv₁S, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    by_cases hcol : ∀ v ∈ S, ∃ c : ℝ, v = c • v₁
    · let stab : Subalgebra ℝ (Module.End ℝ (E 3)) :=
        { carrier := {T | ∃ c : ℝ, T v₁ = c • v₁}
          mul_mem' := by
            rintro T₁ T₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
            exact ⟨c₁ * c₂, by
              rw [mul_apply_eq_comp, h₂, map_smul, h₁, smul_smul, mul_comm]⟩
          one_mem' := ⟨1, by simp⟩
          add_mem' := by rintro T₁ T₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨c₁ + c₂, by simp [h₁, h₂, add_smul]⟩
          zero_mem' := ⟨0, by simp⟩
          algebraMap_mem' := fun c => ⟨c, by simp [Module.algebraMap_end_apply]⟩ }
      have hle : Algebra.adjoin ℝ (crossMapL '' (S : Set (E 3))) ≤ stab := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨c, rfl⟩ := hcol v hv
        refine ⟨0, ?_⟩
        ext i; fin_cases i <;> (simp [crossMapL, cross3L]; ring)
      rw [hadj] at hle
      obtain ⟨w, hw0, hvw⟩ := exists_orthogonal_one v₁
      have hmem : ((innerSL ℝ v₁).toLinearMap.smulRight w) ∈ stab := hle trivial
      rcases hmem with ⟨c, hc⟩
      have h1 : inner ℝ w (((innerSL ℝ v₁).toLinearMap.smulRight w) v₁) =
          inner ℝ w (c • v₁) := congrArg (inner ℝ w) hc
      simp only [LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_smul_right, real_inner_self_eq_norm_sq] at h1
      rw [real_inner_comm v₁ w, hvw, mul_zero] at h1
      have hpos : 0 < ‖v₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₁0)
      have hposw : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw0)
      nlinarith
    · push Not at hcol
      obtain ⟨v₂, hv₂S, hv₂nc⟩ := hcol
      let v₃ := cross3L v₁ v₂
      have hv₃S : v₃ ∈ S := hS_cross v₁ hv₁S v₂ hv₂S
      have hv₃0 : v₃ ≠ 0 := by
        intro h0
        have hnsq : ‖v₃‖ ^ 2 = ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - inner ℝ v₁ v₂ ^ 2 := by
          simp [norm_sq_three, PiLp.inner_apply, Fin.sum_univ_three, v₃, cross3L]
          ring
        rw [h0, norm_zero, zero_pow two_ne_zero] at hnsq
        let c : ℝ := inner ℝ v₁ v₂ / ‖v₁‖ ^ 2
        have hsub : ‖v₂ - c • v₁‖ ^ 2 = 0 := by
          have hnv : ‖v₁‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 hv₁0)).ne'
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have h1 : inner ℝ v₂ v₁ = inner ℝ v₁ v₂ := real_inner_comm _ _
          rw [h1]
          dsimp only [c]
          field_simp
          linarith
        have heq : v₂ = c • v₁ := sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsub))
        exact hv₂nc c heq
      let w₂ := cross3L v₃ v₁
      have hw₂S : w₂ ∈ S := hS_cross v₃ hv₃S v₁ hv₁S
      have h13 : inner ℝ v₁ v₃ = 0 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, v₃, cross3L]
        ring
      have h12 : inner ℝ v₁ w₂ = 0 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, w₂, cross3L]
        ring
      have h32 : inner ℝ v₃ w₂ = 0 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, w₂, cross3L]
        ring
      have hw₂0 : w₂ ≠ 0 := by
        intro h0
        have hnsq : ‖w₂‖ ^ 2 = ‖v₃‖ ^ 2 * ‖v₁‖ ^ 2 - inner ℝ v₃ v₁ ^ 2 := by
          simp [norm_sq_three, PiLp.inner_apply, Fin.sum_univ_three, w₂, cross3L]
          ring
        rw [h0, norm_zero, zero_pow two_ne_zero] at hnsq
        rw [real_inner_comm v₁ v₃, h13, zero_pow two_ne_zero, sub_zero] at hnsq
        have hpos : 0 < ‖v₃‖ ^ 2 * ‖v₁‖ ^ 2 :=
          mul_pos (sq_pos_of_pos (norm_pos_iff.2 hv₃0)) (sq_pos_of_pos (norm_pos_iff.2 hv₁0))
        linarith
      have hli : LinearIndependent ℝ ![v₁, w₂, v₃] := by
        refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) ?_ ?_
        · simp [Fin.forall_fin_succ, hv₁0, hw₂0, hv₃0]
        · intro a b hab
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · exact h12
          · exact h13
          · rw [real_inner_comm]; exact h12
          · exact absurd rfl hab
          · rw [real_inner_comm]; exact h32
          · rw [real_inner_comm]; exact h13
          · exact h32
          · exact absurd rfl hab
      have hspan_le : Submodule.span ℝ (Set.range ![v₁, w₂, v₃]) ≤ S := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨idx, rfl⟩
        fin_cases idx
        · exact hv₁S
        · exact hw₂S
        · exact hv₃S
      have hrank : Module.finrank ℝ S = Module.finrank ℝ (E 3) := by
        have hle := Submodule.finrank_le S
        have hge : 3 ≤ Module.finrank ℝ S := by
          have h1 := Submodule.finrank_mono hspan_le
          have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v₁, w₂, v₃])) = 3 := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]
          omega
        have h3 : Module.finrank ℝ (E 3) = 3 := by simp [E]
        omega
      exact hne (Submodule.eq_top_of_finrank_eq hrank)
  intro a
  have ha : axis a ∈ S := hStop ▸ Submodule.mem_top
  change ∑ k : Fin 3, (axis a k) • unitaryGen (pauli (some k) ⊗ₖ pauli none) ∈ L at ha
  have heq : ∑ k : Fin 3, (axis a k) • unitaryGen (pauli (some k) ⊗ₖ pauli none) =
      unitaryGen (pauli (some a) ⊗ₖ pauli none) := by
    rw [Finset.sum_eq_single a]
    · simp [axis, PiLp.single_apply]
    · intro k _ hka; simp [axis, PiLp.single_apply, hka]
    · intro h; exact absurd (Finset.mem_univ a) h
  rwa [heq] at ha

private theorem su4_full_of_local_and_coupling
    {L : Set (Table (Fin 3) →L[ℝ] Table (Fin 3))}
    (hadd : ∀ A ∈ L, ∀ B ∈ L, A + B ∈ L) (hsmul : ∀ (c : ℝ), ∀ A ∈ L, c • A ∈ L)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L)
    (hL : ∀ a : Fin 3, unitaryGen (pauli (some a) ⊗ₖ pauli none) ∈ L)
    (hR : ∀ b : Fin 3, unitaryGen (pauli none ⊗ₖ pauli (some b)) ∈ L)
    {H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH₀ : H₀.IsHermitian)
    (hH₀L : unitaryGen H₀ ∈ L)
    {a₀ b₀ : Fin 3} (hne : matrixTable H₀ (some a₀, some b₀) ≠ 0) :
    ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → unitaryGen H ∈ L := by
  have hzero : (0 : Table (Fin 3) →L[ℝ] Table (Fin 3)) ∈ L := by
    simpa using hsmul 0 _ (hL 0)
  have hsub : ∀ A ∈ L, ∀ B ∈ L, A - B ∈ L := fun A hA B hB => by
    rw [sub_eq_add_neg]; exact hadd A hA (-B) (by simpa using hsmul (-1 : ℝ) B hB)
  have hsumL : ∀ {ι : Type} (s : Finset ι) (f : ι → Table (Fin 3) →L[ℝ] Table (Fin 3)),
      (∀ i ∈ s, f i ∈ L) → (∑ i ∈ s, f i) ∈ L := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact hadd _ (hf x (Finset.mem_insert_self x s)) _
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hpauli_herm : ∀ p q : Option (Fin 3), (pauli p ⊗ₖ pauli q).IsHermitian := fun p q => by
    rw [IsHermitian, conjTranspose_kronecker, (pauli_herm p).eq, (pauli_herm q).eq]
  let c : Option (Fin 3) × Option (Fin 3) → ℝ := fun p => (1 / 4 : ℝ) * matrixTable H₀ p
  have hH₀_decomp : H₀ = ∑ p : Option (Fin 3) × Option (Fin 3),
      (c p : ℂ) • (pauli p.1 ⊗ₖ pauli p.2) := by
    conv_lhs => rw [← tableMatrix_matrixTable hH₀]
    simp only [tableMatrix, Finset.smul_sum, smul_smul, c, Complex.ofReal_mul]
  let H₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ a : Fin 3, ∑ b : Fin 3, (c (some a, some b) : ℂ) • (pauli (some a) ⊗ₖ pauli (some b))
  have hH₁_herm : H₁.IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_smul, (hpauli_herm _ _).eq, Complex.star_def, Complex.conj_ofReal]
  have hH₁L : unitaryGen H₁ ∈ L := by
    have hsplit : unitaryGen H₀ =
        (∑ a : Fin 3, c (some a, none) • unitaryGen (pauli (some a) ⊗ₖ pauli none)) +
        (∑ b : Fin 3, c (none, some b) • unitaryGen (pauli none ⊗ₖ pauli (some b))) +
        unitaryGen H₁ := by
      conv_lhs => rw [hH₀_decomp, unitaryGen_sum]
      simp only [unitaryGen_smul_real, Fintype.sum_prod_type, Fintype.sum_option,
        unitaryGen_pauli_00, smul_zero, zero_add, unitaryGen_sum, H₁]
      rw [Finset.sum_add_distrib]
      abel
    have hLsum : (∑ a : Fin 3, c (some a, none) • unitaryGen (pauli (some a) ⊗ₖ pauli none)) ∈ L :=
      hsumL _ _ fun a _ => hsmul _ _ (hL a)
    have hRsum : (∑ b : Fin 3, c (none, some b) • unitaryGen (pauli none ⊗ₖ pauli (some b))) ∈ L :=
      hsumL _ _ fun b _ => hsmul _ _ (hR b)
    have hdiff := hsub _ hH₀L _ (hadd _ hLsum _ hRsum)
    rwa [hsplit, add_sub_cancel_left] at hdiff
  have had2_pauli : ∀ a k : Fin 3,
      Complex.I • (pauli (some a) * (Complex.I • (pauli (some a) * pauli (some k) -
        pauli (some k) * pauli (some a))) -
      (Complex.I • (pauli (some a) * pauli (some k) -
        pauli (some k) * pauli (some a))) * pauli (some a)) =
      if k = a then 0 else (-4 : ℂ) • pauli (some k) := by
    intro a k
    fin_cases a <;> fin_cases k <;> (
      ext x y
      fin_cases x <;> fin_cases y <;>
        (apply Complex.ext <;>
          simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
          try norm_num))
  have had2_left : ∀ (a : Fin 3) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      M.IsHermitian →
      let G := unitaryGen (pauli (some a) ⊗ₖ pauli none)
      G * (G * unitaryGen M - unitaryGen M * G) - (G * unitaryGen M - unitaryGen M * G) * G =
        unitaryGen (Complex.I • ((pauli (some a) ⊗ₖ pauli none) *
          (Complex.I • ((pauli (some a) ⊗ₖ pauli none) * M - M * (pauli (some a) ⊗ₖ pauli none))) -
          (Complex.I • ((pauli (some a) ⊗ₖ pauli none) * M - M * (pauli (some a) ⊗ₖ pauli none))) *
            (pauli (some a) ⊗ₖ pauli none))) := by
    intro a M hM
    have hI : ∀ {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
        X.IsHermitian → Y.IsHermitian → (Complex.I • (X * Y - Y * X)).IsHermitian := by
      intro X Y hX hY
      rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
        hX.eq, hY.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    dsimp only
    rw [unitaryGen_comm (hpauli_herm _ _) hM,
      unitaryGen_comm (hpauli_herm _ _) (hI (hpauli_herm _ _) hM)]
  have had2_right : ∀ (b : Fin 3) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      M.IsHermitian →
      let G := unitaryGen (pauli none ⊗ₖ pauli (some b))
      G * (G * unitaryGen M - unitaryGen M * G) - (G * unitaryGen M - unitaryGen M * G) * G =
        unitaryGen (Complex.I • ((pauli none ⊗ₖ pauli (some b)) *
          (Complex.I • ((pauli none ⊗ₖ pauli (some b)) * M - M * (pauli none ⊗ₖ pauli (some b)))) -
          (Complex.I • ((pauli none ⊗ₖ pauli (some b)) * M - M * (pauli none ⊗ₖ pauli (some b)))) *
            (pauli none ⊗ₖ pauli (some b)))) := by
    intro b M hM
    have hI : ∀ {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
        X.IsHermitian → Y.IsHermitian → (Complex.I • (X * Y - Y * X)).IsHermitian := by
      intro X Y hX hY
      rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
        hX.eq, hY.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    dsimp only
    rw [unitaryGen_comm (hpauli_herm _ _) hM,
      unitaryGen_comm (hpauli_herm _ _) (hI (hpauli_herm _ _) hM)]
  let H₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ b : Fin 3, (c (some a₀, some b) : ℂ) • (pauli (some a₀) ⊗ₖ pauli (some b))
  have hH₂_herm : H₂.IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_smul, (hpauli_herm _ _).eq, Complex.star_def, Complex.conj_ofReal]
  have hH₂L : unitaryGen H₂ ∈ L := by
    let G := unitaryGen (pauli (some a₀) ⊗ₖ pauli none)
    have hprojL : unitaryGen H₁ +
        (1 / 4 : ℝ) • (G * (G * unitaryGen H₁ - unitaryGen H₁ * G) -
          (G * unitaryGen H₁ - unitaryGen H₁ * G) * G) ∈ L :=
      hadd _ hH₁L _ (hsmul _ _ (hcomm _ (hL a₀) _ (hcomm _ (hL a₀) _ hH₁L)))
    have hproj_eq : unitaryGen H₁ +
        (1 / 4 : ℝ) • (G * (G * unitaryGen H₁ - unitaryGen H₁ * G) -
          (G * unitaryGen H₁ - unitaryGen H₁ * G) * G) = unitaryGen H₂ := by
      rw [had2_left a₀ H₁ hH₁_herm, ← unitaryGen_smul_real, ← unitaryGen_add]
      refine congrArg unitaryGen ?_
      have hkron_ad2 : ∀ a b : Fin 3,
          Complex.I • ((pauli (some a₀) ⊗ₖ pauli none) *
            (Complex.I • ((pauli (some a₀) ⊗ₖ pauli none) * (pauli (some a) ⊗ₖ pauli (some b)) -
              (pauli (some a) ⊗ₖ pauli (some b)) * (pauli (some a₀) ⊗ₖ pauli none))) -
            (Complex.I • ((pauli (some a₀) ⊗ₖ pauli none) * (pauli (some a) ⊗ₖ pauli (some b)) -
              (pauli (some a) ⊗ₖ pauli (some b)) * (pauli (some a₀) ⊗ₖ pauli none))) *
            (pauli (some a₀) ⊗ₖ pauli none)) =
          if a = a₀ then 0 else (-4 : ℂ) • (pauli (some a) ⊗ₖ pauli (some b)) := fun a b => by
        have hnone : pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
        simp only [← Matrix.mul_kronecker_mul, hnone, Matrix.one_mul, Matrix.mul_one,
          ← kronecker_sub_left, ← Matrix.smul_kronecker]
        rw [had2_pauli a₀ a]
        split_ifs
        · simp
        · simp [Matrix.smul_kronecker]
      have hlin : Complex.I • ((pauli (some a₀) ⊗ₖ pauli none) *
            (Complex.I • ((pauli (some a₀) ⊗ₖ pauli none) * H₁ -
              H₁ * (pauli (some a₀) ⊗ₖ pauli none))) -
            (Complex.I • ((pauli (some a₀) ⊗ₖ pauli none) * H₁ -
              H₁ * (pauli (some a₀) ⊗ₖ pauli none))) * (pauli (some a₀) ⊗ₖ pauli none)) =
          ∑ a : Fin 3, ∑ b : Fin 3, (c (some a, some b) : ℂ) •
            (if a = a₀ then 0 else (-4 : ℂ) • (pauli (some a) ⊗ₖ pauli (some b))) := by
        simp only [H₁, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
          Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← hkron_ad2 a b]
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
        congr 1; ring
      rw [hlin, Finset.smul_sum]
      simp_rw [Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single a₀]
      · simp only [↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
        rfl
      · intro a _ ha
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp only [ha, ↓reduceIte, smul_smul]
        have hcalc : (c (some a, some b) : ℂ) +
            ((1 / 4 : ℝ) : ℂ) * ((c (some a, some b) : ℂ) * (-4 : ℂ)) = 0 := by
          push_cast; ring
        rw [← add_smul, hcalc, zero_smul]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rwa [hproj_eq] at hprojL
  have hbase_ab : unitaryGen (pauli (some a₀) ⊗ₖ pauli (some b₀)) ∈ L := by
    let G := unitaryGen (pauli none ⊗ₖ pauli (some b₀))
    have hprojL : unitaryGen H₂ +
        (1 / 4 : ℝ) • (G * (G * unitaryGen H₂ - unitaryGen H₂ * G) -
          (G * unitaryGen H₂ - unitaryGen H₂ * G) * G) ∈ L :=
      hadd _ hH₂L _ (hsmul _ _ (hcomm _ (hR b₀) _ (hcomm _ (hR b₀) _ hH₂L)))
    have hproj_eq : unitaryGen H₂ +
        (1 / 4 : ℝ) • (G * (G * unitaryGen H₂ - unitaryGen H₂ * G) -
          (G * unitaryGen H₂ - unitaryGen H₂ * G) * G) =
        c (some a₀, some b₀) • unitaryGen (pauli (some a₀) ⊗ₖ pauli (some b₀)) := by
      rw [had2_right b₀ H₂ hH₂_herm, ← unitaryGen_smul_real, ← unitaryGen_add,
        ← unitaryGen_smul_real]
      refine congrArg unitaryGen ?_
      have hkron_ad2 : ∀ b : Fin 3,
          Complex.I • ((pauli none ⊗ₖ pauli (some b₀)) *
            (Complex.I • ((pauli none ⊗ₖ pauli (some b₀)) * (pauli (some a₀) ⊗ₖ pauli (some b)) -
              (pauli (some a₀) ⊗ₖ pauli (some b)) * (pauli none ⊗ₖ pauli (some b₀)))) -
            (Complex.I • ((pauli none ⊗ₖ pauli (some b₀)) * (pauli (some a₀) ⊗ₖ pauli (some b)) -
              (pauli (some a₀) ⊗ₖ pauli (some b)) * (pauli none ⊗ₖ pauli (some b₀)))) *
            (pauli none ⊗ₖ pauli (some b₀))) =
          if b = b₀ then 0 else (-4 : ℂ) • (pauli (some a₀) ⊗ₖ pauli (some b)) := fun b => by
        have hnone : pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
        simp only [← Matrix.mul_kronecker_mul, hnone, Matrix.one_mul, Matrix.mul_one,
          ← kronecker_sub_right, ← Matrix.kronecker_smul]
        rw [had2_pauli b₀ b]
        split_ifs
        · simp
        · simp [Matrix.kronecker_smul]
      have hlin : Complex.I • ((pauli none ⊗ₖ pauli (some b₀)) *
            (Complex.I • ((pauli none ⊗ₖ pauli (some b₀)) * H₂ -
              H₂ * (pauli none ⊗ₖ pauli (some b₀)))) -
            (Complex.I • ((pauli none ⊗ₖ pauli (some b₀)) * H₂ -
              H₂ * (pauli none ⊗ₖ pauli (some b₀)))) * (pauli none ⊗ₖ pauli (some b₀))) =
          ∑ b : Fin 3, (c (some a₀, some b) : ℂ) •
            (if b = b₀ then 0 else (-4 : ℂ) • (pauli (some a₀) ⊗ₖ pauli (some b))) := by
        simp only [H₂, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
          Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hkron_ad2 b]
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
        congr 1; ring
      rw [hlin, Finset.smul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb
        simp only [hb, ↓reduceIte, smul_smul]
        have hcalc : (c (some a₀, some b) : ℂ) +
            ((1 / 4 : ℝ) : ℂ) * ((c (some a₀, some b) : ℂ) * (-4 : ℂ)) = 0 := by
          push_cast; ring
        rw [← add_smul, hcalc, zero_smul]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    rw [hproj_eq] at hprojL
    have hc_ne : c (some a₀, some b₀) ≠ 0 := mul_ne_zero (by norm_num) hne
    have hres := hsmul (c (some a₀, some b₀))⁻¹ _ hprojL
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hres
  have hpauli_step : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, ∃ s : ℝ, s ≠ 0 ∧
      Complex.I • (pauli (some z) * pauli (some x) - pauli (some x) * pauli (some z)) =
        (s : ℂ) • pauli (some y) := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · refine ⟨2, -2, by norm_num, ?_⟩
      ext r t; fin_cases r <;> fin_cases t <;>
        (apply Complex.ext <;> simp [pauli] <;> try norm_num)
    · refine ⟨1, 2, by norm_num, ?_⟩
      ext r t; fin_cases r <;> fin_cases t <;>
        (apply Complex.ext <;> simp [pauli] <;> try norm_num)
    · refine ⟨2, 2, by norm_num, ?_⟩
      ext r t; fin_cases r <;> fin_cases t <;>
        (apply Complex.ext <;> simp [pauli] <;> try norm_num)
    · exact absurd rfl hxy
    · refine ⟨0, -2, by norm_num, ?_⟩
      ext r t; fin_cases r <;> fin_cases t <;>
        (apply Complex.ext <;> simp [pauli] <;> try norm_num)
    · refine ⟨1, -2, by norm_num, ?_⟩
      ext r t; fin_cases r <;> fin_cases t <;>
        (apply Complex.ext <;> simp [pauli] <;> try norm_num)
    · refine ⟨0, 2, by norm_num, ?_⟩
      ext r t; fin_cases r <;> fin_cases t <;>
        (apply Complex.ext <;> simp [pauli] <;> try norm_num)
    · exact absurd rfl hxy
  have hpair_a : ∀ a : Fin 3, unitaryGen (pauli (some a) ⊗ₖ pauli (some b₀)) ∈ L := fun a => by
    by_cases ha : a₀ = a
    · subst ha; exact hbase_ab
    · obtain ⟨z, s, hs, hzs⟩ := hpauli_step a₀ a ha
      have hcm := hcomm _ (hL z) _ hbase_ab
      rw [unitaryGen_comm (hpauli_herm _ _) (hpauli_herm _ _)] at hcm
      have hnone : pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      have hmk : Complex.I • ((pauli (some z) ⊗ₖ pauli none) * (pauli (some a₀) ⊗ₖ pauli (some b₀)) -
          (pauli (some a₀) ⊗ₖ pauli (some b₀)) * (pauli (some z) ⊗ₖ pauli none)) =
          (s : ℂ) • (pauli (some a) ⊗ₖ pauli (some b₀)) := by
        simp only [← Matrix.mul_kronecker_mul, hnone, Matrix.one_mul, Matrix.mul_one,
          ← kronecker_sub_left, ← Matrix.smul_kronecker, hzs]
      rw [hmk, unitaryGen_smul_real] at hcm
      have hres := hsmul s⁻¹ _ hcm
      rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at hres
  have hpair_all : ∀ a b : Fin 3, unitaryGen (pauli (some a) ⊗ₖ pauli (some b)) ∈ L := fun a b => by
    by_cases hb : b₀ = b
    · subst hb; exact hpair_a a
    · obtain ⟨z, s, hs, hzs⟩ := hpauli_step b₀ b hb
      have hcm := hcomm _ (hR z) _ (hpair_a a)
      rw [unitaryGen_comm (hpauli_herm _ _) (hpauli_herm _ _)] at hcm
      have hnone : pauli none = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      have hmk : Complex.I • ((pauli none ⊗ₖ pauli (some z)) * (pauli (some a) ⊗ₖ pauli (some b₀)) -
          (pauli (some a) ⊗ₖ pauli (some b₀)) * (pauli none ⊗ₖ pauli (some z))) =
          (s : ℂ) • (pauli (some a) ⊗ₖ pauli (some b)) := by
        simp only [← Matrix.mul_kronecker_mul, hnone, Matrix.one_mul, Matrix.mul_one,
          ← kronecker_sub_right, ← Matrix.kronecker_smul, hzs]
      rw [hmk, unitaryGen_smul_real] at hcm
      have hres := hsmul s⁻¹ _ hcm
      rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at hres
  intro H hH
  have hdecomp : unitaryGen H = ∑ p : Option (Fin 3) × Option (Fin 3),
      ((1 / 4 : ℝ) * matrixTable H p) • unitaryGen (pauli p.1 ⊗ₖ pauli p.2) := by
    have hHeq : H = ∑ p : Option (Fin 3) × Option (Fin 3),
        (((1 / 4 : ℝ) * matrixTable H p : ℝ) : ℂ) • (pauli p.1 ⊗ₖ pauli p.2) := by
      conv_lhs => rw [← tableMatrix_matrixTable hH]
      simp only [tableMatrix, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    conv_lhs => rw [hHeq, unitaryGen_sum]
    refine Finset.sum_congr rfl fun p _ => unitaryGen_smul_real _ _
  rw [hdecomp]
  refine hsumL Finset.univ _ fun p _ => hsmul _ _ ?_
  rcases p with ⟨_ | a, _ | b⟩
  · rw [unitaryGen_pauli_00]; exact hzero
  · exact hR b
  · exact hL a
  · exact hpair_all a b

theorem exists_pair_signedGen_of_interacts {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {i j : Fin n} (hij : i ≠ j)
    (hi : R.TurnsPart i) (hj : R.TurnsPart j) (hint : R.PairInteracts i j) :
    ∃ s : Bool, ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps (closure (Set.range R.table)) (liftPair i j (signedPairGen s H)) := by
  let K : Set (NTable n) := closure (Set.range R.table)
  have hK : NChanceTables n K := R.nChanceTables
  have hKconv : Convex ℝ K := by
    have hcr : Convex ℝ (Set.range R.table) := by
      rintro _ ⟨ρ₁, rfl⟩ _ ⟨ρ₂, rfl⟩ a b ha hb hab
      exact ⟨P.mix ρ₁ ρ₂ a b ha hb hab, R.table_mix ρ₁ ρ₂ a b ha hb hab⟩
    exact hcr.closure
  let S : Set (Table (Fin 3)) :=
    {w | ∀ ωs : Fin n → (ball 3).states, tensorWithRestCLM i j (fun k => stateRow (ωs k)) w ∈ K}
  let c₀ : (ball 3).states := ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩
  have hc₀ : stateRow c₀ = one := by
    funext o; rcases o with _ | k <;> simp [stateRow, c₀, one, hat]
  have hS : ChanceTables S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : S = ⋂ ωs : Fin n → (ball 3).states,
          (tensorWithRestCLM i j (fun k => stateRow (ωs k))) ⁻¹' K := by
        ext w; simp [S]
      rw [heq]
      exact isClosed_iInter fun ωs => isClosed_closure.preimage (tensorWithRestCLM _ _ _).continuous
    · intro x y hx hy ωs
      let ωs' : Fin n → (ball 3).states :=
        Function.update (Function.update ωs i ⟨x, mem_closedBall_zero_iff.2 hx⟩)
          j ⟨y, mem_closedBall_zero_iff.2 hy⟩
      have heq : tensorWithRestCLM i j (fun k => stateRow (ωs k)) (tens (one + hat x) (one + hat y)) =
          R.table (R.prod ωs') := by
        rw [R.table_prod]
        funext α
        change ((one + hat x : Row (Fin 3)) (α i)) * ((one + hat y : Row (Fin 3)) (α j)) *
            ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), stateRow (ωs k) (α k) =
          ∏ k : Fin n, stateRow (ωs' k) (α k)
        rw [filter_ne_eq_erase_erase, mul_assoc]
        have hr : ∏ k ∈ (Finset.univ.erase i).erase j, stateRow (ωs k) (α k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, stateRow (ωs' k) (α k) :=
          Finset.prod_congr rfl fun k hk => by
            have hkj := (Finset.mem_erase.1 hk).1
            have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            simp [ωs', hki, hkj]
        have h1 : stateRow (ωs' i) = one + hat x := by simp [ωs', hij, stateRow]
        have h2 : stateRow (ωs' j) = one + hat y := by simp [ωs', stateRow]
        rw [hr, ← h1, ← h2,
          Finset.mul_prod_erase (Finset.univ.erase i) (fun k => stateRow (ωs' k) (α k))
            (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.mul_prod_erase Finset.univ (fun k => stateRow (ωs' k) (α k)) (Finset.mem_univ i)]
      rw [heq]
      exact subset_closure ⟨R.prod ωs', rfl⟩
    · intro w hw
      have htot := hK.total _ (hw fun _ => c₀)
      rw [evN_one_eq] at htot
      have hev : ev one one w = w (none, none) := by
        rw [ev_apply, Finset.sum_eq_single (none, none)]
        · simp [one]
        · rintro ⟨a, b⟩ _ hne
          rcases a with _ | _ <;> rcases b with _ | _
          · exact absurd rfl hne
          · simp [one]
          · simp [one]
          · simp [one]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hev]
      simpa [tensorWithRestCLM, hc₀, one] using htot
    · intro w hw u v hu hv
      let vec : Fin n → E 3 := fun k => if k = i then u else if k = j then v else (axis 0)
      have hvn : ∀ k : Fin n, ‖vec k‖ = 1 := fun k => by
        dsimp only [vec]; split_ifs <;> simp [hu, hv]
      have hch1 := hK.chance _ (hw fun _ => c₀) vec hvn
      have hev_eq : evN (fun k => one + hat (vec k))
          (tensorWithRestCLM i j (fun _ => stateRow c₀) w) =
          ev (one + hat u) (one + hat v) w := by
        rw [evN_apply, ev_apply]
        let emb : Option (Fin 3) × Option (Fin 3) → (Fin n → Option (Fin 3)) :=
          fun p => Function.update (Function.update (fun _ => none) i p.1) j p.2
        have hinj : Function.Injective emb := fun p q h => by
          have h1 := congrFun h i
          have h2 := congrFun h j
          simp only [emb, Function.update_of_ne hij, Function.update_self] at h1 h2
          exact Prod.ext h1 h2
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
          have hprod1 : ∏ k : Fin n, ((one + hat (vec k) : Row (Fin 3)) (emb (a, b) k)) =
              ((one + hat u : Row (Fin 3)) a) * ((one + hat v : Row (Fin 3)) b) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) _
                (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
            have hr : ∏ k ∈ (Finset.univ.erase i).erase j,
                ((one + hat (vec k) : Row (Fin 3)) (emb (a, b) k)) = 1 :=
              Finset.prod_eq_one fun k hk => by
                have hkj := (Finset.mem_erase.1 hk).1
                have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
                simp [emb, hki, hkj, one, hat]
            rw [hr, mul_one]
            simp [emb, vec, hij, hij.symm]
          have hval : tensorWithRestCLM i j (fun _ => stateRow c₀) w (emb (a, b)) = w (a, b) := by
            change w (emb (a, b) i, emb (a, b) j) *
                ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), stateRow c₀ (emb (a, b) k) =
              w (a, b)
            have hr : ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
                stateRow c₀ (emb (a, b) k) = 1 :=
              Finset.prod_eq_one fun k hk => by
                have hne := (Finset.mem_filter.1 hk).2
                simp [emb, hne.1, hne.2, hc₀, one]
            rw [hr, mul_one]
            simp [emb, hij]
          rw [hprod1, hval]
        · intro α _ hα
          have hex : ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ α k ≠ none := by
            by_contra hall
            push Not at hall
            apply hα
            refine Finset.mem_image.2 ⟨(α i, α j), Finset.mem_univ _, funext fun k => ?_⟩
            by_cases hkj : k = j
            · subst hkj; simp [emb]
            · by_cases hki : k = i
              · subst hki; simp [emb, hij]
              · simp [emb, hki, hkj, (hall k hki hkj).symm]
          obtain ⟨k, hki, hkj, hk⟩ := hex
          have hzero : tensorWithRestCLM i j (fun _ => stateRow c₀) w α = 0 := by
            change w (α i, α j) *
                ∏ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j), stateRow c₀ (α l) = 0
            rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ k, hki, hkj⟩)
              (by rcases h : α k with _ | m
                  · exact absurd h hk
                  · simp [hc₀, one]), mul_zero]
          rw [hzero, mul_zero]
      rwa [hev_eq] at hch1
  have hSconv : Convex ℝ S := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ωs => by
    rw [map_add, map_smul, map_smul]
    exact hKconv (hw₁ ωs) (hw₂ ωs) ha hb hab
  let L : Set (Table (Fin 3) →L[ℝ] Table (Fin 3)) := {A | Keeps K (liftPair i j A)}
  have hL_keepsS : ∀ A ∈ L, Keeps S A := fun A hA t w hw ωs => by
    rw [← exp_liftPair_tensorWithRest hij]
    exact hA t _ (hw ωs)
  have hL_add : ∀ A ∈ L, ∀ B ∈ L, A + B ∈ L := fun A hA B hB => by
    change Keeps K (liftPair i j (A + B))
    rw [liftPair_add]
    exact hA.add isClosed_closure hB
  have hL_smul : ∀ (c : ℝ), ∀ A ∈ L, c • A ∈ L := fun c A hA => by
    change Keeps K (liftPair i j (c • A))
    rw [liftPair_smul]
    exact hA.smul c
  have hL_comm : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L := fun A hA B hB => by
    change Keeps K (liftPair i j (A * B - B * A))
    have hsub : liftPair i j (A * B - B * A) =
        liftPair i j A * liftPair i j B - liftPair i j B * liftPair i j A := by
      rw [sub_eq_add_neg, liftPair_add, ← neg_one_smul ℝ (B * A), liftPair_smul,
        liftPair_mul hij, liftPair_mul hij, neg_one_smul, ← sub_eq_add_neg]
    rw [hsub]
    exact hA.commutator isClosed_closure hB
  have hL_left : ∀ a : Fin 3, unitaryGen (pauli (some a) ⊗ₖ pauli none) ∈ L :=
    su4_local_turns_of_adjoin hL_add hL_smul hL_comm fun ω ω' hω hω' => by
      obtain ⟨φ, Φ, t, ht, hm⟩ := hi ω ω' (ball_pure hω) (ball_pure hω')
      obtain ⟨Y, A, hY⟩ := exists_turning φ
      obtain ⟨X, hX, hXK⟩ := R.exists_table_generator Φ
      have hXeq : X = liftPair i j (turnFirstCLM Y) :=
        ext_clm_tensN_stateRow fun ωs => by
          rw [R.generator_part hm hY hX, liftPair_turnFirstCLM_tensN hij]
      exact ⟨φ, Y, t, A, by change Keeps K (liftPair i j (turnFirstCLM Y)); rwa [← hXeq], hY, ht⟩
  let swapT : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w p => w (p.2, p.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hswapT_sq : swapT * swapT = 1 := by ext w ⟨a, b⟩; rfl
  let Lswap : Set (Table (Fin 3) →L[ℝ] Table (Fin 3)) := {B | swapT * B * swapT ∈ L}
  have hLswap_right : ∀ b : Fin 3, unitaryGen (pauli none ⊗ₖ pauli (some b)) ∈ L := by
    have hall := su4_local_turns_of_adjoin (L := Lswap)
      (fun A hA B hB => by
        change swapT * (A + B) * swapT ∈ L
        simpa [mul_add, add_mul] using hL_add _ hA _ hB)
      (fun c A hA => by
        change swapT * (c • A) * swapT ∈ L
        simpa [mul_smul_comm, smul_mul_assoc] using hL_smul c _ hA)
      (fun A hA B hB => by
        change swapT * (A * B - B * A) * swapT ∈ L
        have heq : swapT * (A * B - B * A) * swapT =
            (swapT * A * swapT) * (swapT * B * swapT) -
            (swapT * B * swapT) * (swapT * A * swapT) := by
          have h1 : ∀ X Y : Table (Fin 3) →L[ℝ] Table (Fin 3),
              (swapT * X * swapT) * (swapT * Y * swapT) = swapT * (X * Y) * swapT := fun X Y => by
            calc (swapT * X * swapT) * (swapT * Y * swapT)
                = swapT * X * (swapT * swapT) * Y * swapT := by simp [mul_assoc]
              _ = swapT * (X * Y) * swapT := by rw [hswapT_sq]; simp [mul_assoc]
          rw [h1, h1, mul_sub, sub_mul]
        rw [heq]
        exact hL_comm _ hA _ hB)
      (fun ω ω' hω hω' => by
        obtain ⟨φ, Φ, t, ht, hm⟩ := hj ω ω' (ball_pure hω) (ball_pure hω')
        obtain ⟨Y, A, hY⟩ := exists_turning φ
        obtain ⟨X, hX, hXK⟩ := R.exists_table_generator Φ
        have hXeq : X = liftPair i j (turnSecondCLM Y) :=
          ext_clm_tensN_stateRow fun ωs => by
            rw [R.generator_part hm hY hX, liftPair_turnSecondCLM_tensN hij]
        have hsw : swapT * turnFirstCLM Y * swapT = turnSecondCLM Y := by
          ext w ⟨a, b⟩; rfl
        exact ⟨φ, Y, t, A, by
          change swapT * turnFirstCLM Y * swapT ∈ L
          rw [hsw]
          change Keeps K (liftPair i j (turnSecondCLM Y))
          rwa [← hXeq], hY, ht⟩)
    intro b
    have hb : swapT * unitaryGen (pauli (some b) ⊗ₖ pauli none) * swapT ∈ L := hall b
    have hsw : swapT * unitaryGen (pauli (some b) ⊗ₖ pauli none) * swapT =
        unitaryGen (pauli none ⊗ₖ pauli (some b)) := by
      rw [unitaryGen_pauli_left_eq, unitaryGen_pauli_right_eq]
      ext w ⟨a, c⟩; rfl
    rwa [hsw] at hb
  obtain ⟨Φ₀, t₀, ωs₀, honly₀, hcorr₀⟩ := hint
  obtain ⟨X₀, hX₀, hX₀K⟩ := R.exists_table_generator Φ₀
  obtain ⟨A₀, rfl⟩ := R.generator_onlyPair hij honly₀ hX₀
  have hA₀L : A₀ ∈ L := hX₀K
  have hA₀_coup : ∃ w x y : E 3,
      form A₀ (hat w) one (hat x) (hat y) ≠ 0 ∨ form A₀ one (hat w) (hat x) (hat y) ≠ 0 := by
    by_contra hne
    push Not at hne
    refine hcorr₀ fun q r => ?_
    have hqA₀ : form A₀ ∈ ChanceTables.generators S := ⟨A₀, hL_keepsS A₀ hA₀L, rfl⟩
    have h1 : ∀ ζ θ, A₀ (tens ζ θ) =
        tens (ReadByParts.firstPart (form A₀) ζ) θ +
        tens ζ (ReadByParts.firstPart (form A₀).swap θ) := fun ζ θ => by
      have h2 : ∀ ξ η, ev ξ η (A₀ (tens ζ θ)) =
          ev ξ η (tens (ReadByParts.firstPart (form A₀) ζ) θ +
            tens ζ (ReadByParts.firstPart (form A₀).swap θ)) := fun ξ η => by
        rw [map_add, ev_tens, ev_tens, ← form_apply]
        exact ReadByParts.eq_parts hS.flowAlgebra hqA₀ (fun w x y => (hne w x y).1)
          (fun w x y => (hne w x y).2) ξ η ζ θ
      rw [table_eq (A₀ (tens ζ θ)), table_eq (tens (ReadByParts.firstPart (form A₀) ζ) θ + _)]
      simp only [h2]
    have hexp := exp_tens A₀ (ReadByParts.firstPart (form A₀))
      (ReadByParts.firstPart (form A₀).swap) h1 t₀ (stateRow (ωs₀ i)) (stateRow (ωs₀ j))
    let ζ' := exp (t₀ • ReadByParts.firstPart (form A₀)) (stateRow (ωs₀ i))
    let θ' := exp (t₀ • ReadByParts.firstPart (form A₀).swap) (stateRow (ωs₀ j))
    have htab : R.table (Φ₀.flow t₀ (R.prod ωs₀)) =
        tensorWithRestCLM i j (fun k => stateRow (ωs₀ k)) (tens ζ' θ') := by
      rw [hX₀, R.table_prod, ← tensorWithRestCLM_tens hij, exp_liftPair_tensorWithRest hij, hexp]
    have hev_pair : ∀ (q₁ q₂ : Question (ball 3)) {ξ η : Row (Fin 3)},
        (∀ ω, q₁.yes ω = dot ξ (stateRow ω)) → (∀ ω, q₂.yes ω = dot η (stateRow ω)) →
        (R.pairJoint i j q₁ q₂).yes (Φ₀.flow t₀ (R.prod ωs₀)) = dot ξ ζ' * dot η θ' := by
      intro q₁ q₂ ξ η hξ hη
      let qs : Fin n → Question (ball 3) :=
        fun k => if k = i then q₁ else if k = j then q₂ else Question.always (ball 3)
      let rows : Fin n → Row (Fin 3) := fun k => if k = i then ξ else if k = j then η else one
      have hrows : ∀ k ω, (qs k).yes ω = dot (rows k) (stateRow ω) := fun k ω => by
        dsimp only [qs, rows]
        split_ifs
        · exact hξ ω
        · exact hη ω
        · exact ReadByParts.always_row ω
      change (R.joint qs).yes (Φ₀.flow t₀ (R.prod ωs₀)) = _
      rw [R.joint_eq _ qs rows hrows, htab]
      have htr : tensorWithRestCLM i j (fun k => stateRow (ωs₀ k)) (tens ζ' θ') =
          tensN (Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ') := by
        funext α
        change ζ' (α i) * θ' (α j) *
            ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), stateRow (ωs₀ k) (α k) =
          ∏ k : Fin n, Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ' k (α k)
        rw [filter_ne_eq_erase_erase, mul_assoc]
        have hr : ∏ k ∈ (Finset.univ.erase i).erase j, stateRow (ωs₀ k) (α k) =
            ∏ k ∈ (Finset.univ.erase i).erase j,
              Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ' k (α k) :=
          Finset.prod_congr rfl fun k hk => by
            have hkj := (Finset.mem_erase.1 hk).1
            have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            simp [hki, hkj]
        rw [hr,
          show θ' (α j) =
            Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ' j (α j) by simp,
          Finset.mul_prod_erase (Finset.univ.erase i)
            (fun k => Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ' k (α k))
            (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
          show ζ' (α i) =
            Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ' i (α i) by
              simp [hij],
          Finset.mul_prod_erase Finset.univ
            (fun k => Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ' k (α k))
            (Finset.mem_univ i)]
      rw [htr, evN_tensN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      have hr : ∏ k ∈ (Finset.univ.erase i).erase j,
          dot (rows k)
            (Function.update (Function.update (fun k => stateRow (ωs₀ k)) i ζ') j θ' k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkj := (Finset.mem_erase.1 hk).1
          have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [rows, hki, hkj, dot_one, stateRow, one, hat]
      rw [hr, mul_one]
      simp [rows, hij, hij.symm]
    obtain ⟨ξ, hξ⟩ := exists_row q
    obtain ⟨η, hη⟩ := exists_row r
    have htot := hev_pair (Question.always _) (Question.always _)
      ReadByParts.always_row ReadByParts.always_row
    have halw : (R.pairJoint i j (Question.always (ball 3)) (Question.always (ball 3))).yes
        (Φ₀.flow t₀ (R.prod ωs₀)) = 1 := by
      have hq : (fun k : Fin n => if k = i then Question.always (ball 3) else
          if k = j then Question.always (ball 3) else Question.always (ball 3)) =
          fun _ => Question.always (ball 3) := funext fun k => by split_ifs <;> rfl
      change (R.joint _).yes _ = 1
      rw [hq]
      exact R.joint_always _
    rw [halw] at htot
    rw [hev_pair q r hξ hη, hev_pair q (Question.always _) hξ ReadByParts.always_row,
      hev_pair (Question.always _) r ReadByParts.always_row hη]
    linear_combination -(dot ξ ζ' * dot η θ') * htot.symm
  have hlt_S : Algebra.adjoin ℝ (leftTurns (ChanceTables.generators S)) = ⊤ := by
    refine eq_top_iff.2 (le_trans (ge_of_eq ?_) (Algebra.adjoin_mono
      (s := {A : Module.End ℝ (E 3) | A ∈ leftTurns (ChanceTables.generators S) ∧
        ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)}) (fun A hA => hA.1)))
    refine adjoin_turnings_eq_top (by decide : Odd 3) _ (fun _ hA => hA.2) fun ω ω' hω hω' => ?_
    obtain ⟨φ, Φ, t, ht, hm⟩ := hi ω ω' (ball_pure hω) (ball_pure hω')
    obtain ⟨Y, A, hY⟩ := exists_turning φ
    obtain ⟨X, hX, hXK⟩ := R.exists_table_generator Φ
    have hXeq : X = liftPair i j (turnFirstCLM Y) :=
      ext_clm_tensN_stateRow fun ωs => by
        rw [R.generator_part hm hY hX, liftPair_turnFirstCLM_tensN hij]
    refine ⟨φ, Y, t, A, ⟨⟨form (turnFirstCLM Y),
      ⟨turnFirstCLM Y, hL_keepsS _ (by change Keeps K (liftPair i j (turnFirstCLM Y)); rwa [← hXeq]),
        rfl⟩,
      ReadByParts.turnsLeft_of hY fun ξ η ζ θ => by
        rw [form_apply, turnFirstCLM_tens, ev_tens]⟩, hY.skew⟩, hY, ht⟩
  have hrt_S : Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹' ChanceTables.generators S)) = ⊤ := by
    refine eq_top_iff.2 (le_trans (ge_of_eq ?_) (Algebra.adjoin_mono
      (s := {A : Module.End ℝ (E 3) | A ∈ leftTurns (FourForm.swap ⁻¹' ChanceTables.generators S) ∧
        ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)}) (fun A hA => hA.1)))
    refine adjoin_turnings_eq_top (by decide : Odd 3) _ (fun _ hA => hA.2) fun ω ω' hω hω' => ?_
    obtain ⟨φ, Φ, t, ht, hm⟩ := hj ω ω' (ball_pure hω) (ball_pure hω')
    obtain ⟨Y, A, hY⟩ := exists_turning φ
    obtain ⟨X, hX, hXK⟩ := R.exists_table_generator Φ
    have hXeq : X = liftPair i j (turnSecondCLM Y) :=
      ext_clm_tensN_stateRow fun ωs => by
        rw [R.generator_part hm hY hX, liftPair_turnSecondCLM_tensN hij]
    refine ⟨φ, Y, t, A, ⟨⟨(form (turnSecondCLM Y)).swap,
      ⟨turnSecondCLM Y,
        hL_keepsS _ (by change Keeps K (liftPair i j (turnSecondCLM Y)); rwa [← hXeq]),
        (swap_swap _).symm⟩,
      ReadByParts.turnsLeft_of hY fun ξ η ζ θ => by
        rw [FourForm.swap_apply, form_apply, turnSecondCLM_tens, ev_tens, mul_comm]⟩, hY.skew⟩,
      hY, ht⟩
  have hSeq : S = twoQubitTables ∨ S = partialTransposeTables := by
    rcases keeps_unitaryGen_or_partialTranspose hS hlt_S hrt_S
        ⟨form A₀, ⟨A₀, hL_keepsS A₀ hA₀L, rfl⟩, hA₀_coup⟩ with hU | hU
    · left
      exact Set.Subset.antisymm (subset_twoQubitTables_of_keeps_unitaryGen hS hU)
        (twoQubitTables_subset_of_keeps_unitaryGen hS hSconv hU)
    · right
      have hK' : ChanceTables (flipSecondY '' S) := chanceTables_flipSecondY_L hS
      have hconv' : Convex ℝ (flipSecondY '' S) := hSconv.linear_image flipSecondYOp.toLinearMap
      have heq : flipSecondY '' S = twoQubitTables :=
        Set.Subset.antisymm (subset_twoQubitTables_of_keeps_unitaryGen hK' hU)
          (twoQubitTables_subset_of_keeps_unitaryGen hK' hconv' hU)
      have hinv : flipSecondY '' (flipSecondY '' S) = S := by
        ext w
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          rwa [flipSecondY_involutiveL]
        · intro hw
          exact ⟨flipSecondY w, ⟨w, hw, rfl⟩, flipSecondY_involutiveL w⟩
      rw [← hinv, heq, partialTransposeTables_eq_image_flipSecondY]
  have hno_coup_local : ∀ (cL cR : Fin 3 → ℝ),
      let B := (∑ a : Fin 3, cL a • unitaryGen (pauli (some a) ⊗ₖ pauli none)) +
        (∑ b : Fin 3, cR b • unitaryGen (pauli none ⊗ₖ pauli (some b)))
      ∀ u x y : E 3, form B (hat u) one (hat x) (hat y) = 0 ∧
        form B one (hat u) (hat x) (hat y) = 0 := by
    intro cL cR B u x y
    have hd1 : ∀ v : E 3, dot (one : Row (Fin 3)) (hat v) = 0 := fun v => by simp [dot_one, hat]
    have hd4 : ∀ (v z : E 3), dot (one : Row (Fin 3)) (hatCrossCLM v (hat z)) = 0 := fun v z => by
      have h1 : hatCrossCLM v (hat z) = hat (cross3L v z) := by
        funext o; rw [hatCrossCLM_apply, space_hat]
      rw [h1, hd1]
    constructor
    · simp only [B, form_add, form_sum, form_smul]
      simp only [form_apply, unitaryGen_pauli_left_eq, unitaryGen_pauli_right_eq,
        turnFirstCLM_tens, turnSecondCLM_tens, ev_tens, hd1, hd4, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    · simp only [B, form_add, form_sum, form_smul]
      simp only [form_apply, unitaryGen_pauli_left_eq, unitaryGen_pauli_right_eq,
        turnFirstCLM_tens, turnSecondCLM_tens, ev_tens, hd1, hd4, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  rcases hSeq with hS2 | hSpt
  · refine ⟨false, ?_⟩
    obtain ⟨H₀, hH₀, hA₀_eq⟩ := keeps_twoQubitTables_exists_unitaryGen
      (hS2 ▸ hL_keepsS A₀ hA₀L)
    have hex_ne : ∃ a₀ b₀ : Fin 3, matrixTable H₀ (some a₀, some b₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hH₀_loc := unitaryGen_local_of_no_pair_coeff hH₀ hall
      obtain ⟨w, x, y, hne⟩ := hA₀_coup
      rw [hA₀_eq, hH₀_loc] at hne
      have h0 := hno_coup_local (fun a => (1 / 4 : ℝ) * matrixTable H₀ (some a, none))
        (fun b => (1 / 4 : ℝ) * matrixTable H₀ (none, some b)) w x y
      rcases hne with h1 | h2
      · exact h1 h0.1
      · exact h2 h0.2
    obtain ⟨a₀, b₀, hne⟩ := hex_ne
    intro H hH
    have hmem : unitaryGen H ∈ L :=
      su4_full_of_local_and_coupling hL_add hL_smul hL_comm hL_left hLswap_right
        hH₀ (hA₀_eq ▸ hA₀L) hne H hH
    exact hmem
  · refine ⟨true, ?_⟩
    let L' : Set (Table (Fin 3) →L[ℝ] Table (Fin 3)) :=
      {B | flipSecondYOp * B * flipSecondYOp ∈ L}
    have hL'_add : ∀ A ∈ L', ∀ B ∈ L', A + B ∈ L' := fun A hA B hB => by
      change flipSecondYOp * (A + B) * flipSecondYOp ∈ L
      simpa [mul_add, add_mul] using hL_add _ hA _ hB
    have hL'_smul : ∀ (c : ℝ), ∀ A ∈ L', c • A ∈ L' := fun c A hA => by
      change flipSecondYOp * (c • A) * flipSecondYOp ∈ L
      simpa [mul_smul_comm, smul_mul_assoc] using hL_smul c _ hA
    have hL'_comm : ∀ A ∈ L', ∀ B ∈ L', A * B - B * A ∈ L' := fun A hA B hB => by
      change flipSecondYOp * (A * B - B * A) * flipSecondYOp ∈ L
      have h1 : ∀ X Y : Table (Fin 3) →L[ℝ] Table (Fin 3),
          (flipSecondYOp * X * flipSecondYOp) * (flipSecondYOp * Y * flipSecondYOp) =
            flipSecondYOp * (X * Y) * flipSecondYOp := fun X Y => by
        calc (flipSecondYOp * X * flipSecondYOp) * (flipSecondYOp * Y * flipSecondYOp)
            = flipSecondYOp * X * (flipSecondYOp * flipSecondYOp) * Y * flipSecondYOp := by
              simp [mul_assoc]
          _ = flipSecondYOp * (X * Y) * flipSecondYOp := by
              rw [flipSecondYOp_mul_self]; simp [mul_assoc]
      rw [mul_sub, sub_mul, ← h1, ← h1]
      exact hL_comm _ hA _ hB
    have hL'_left : ∀ a : Fin 3, unitaryGen (pauli (some a) ⊗ₖ pauli none) ∈ L' := fun a => by
      change flipSecondYOp * unitaryGen (pauli (some a) ⊗ₖ pauli none) * flipSecondYOp ∈ L
      rw [flipSecondYOp_conj_left]
      exact hL_left a
    have hL'_right : ∀ b : Fin 3, unitaryGen (pauli none ⊗ₖ pauli (some b)) ∈ L' := fun b => by
      change flipSecondYOp * unitaryGen (pauli none ⊗ₖ pauli (some b)) * flipSecondYOp ∈ L
      rw [flipSecondYOp_conj_right]
      exact hL_smul _ _ (hLswap_right b)
    let B₀ := flipSecondYOp * A₀ * flipSecondYOp
    have hB₀L' : B₀ ∈ L' := by
      change flipSecondYOp * (flipSecondYOp * A₀ * flipSecondYOp) * flipSecondYOp ∈ L
      have heq : flipSecondYOp * (flipSecondYOp * A₀ * flipSecondYOp) * flipSecondYOp = A₀ := by
        calc flipSecondYOp * (flipSecondYOp * A₀ * flipSecondYOp) * flipSecondYOp
            = (flipSecondYOp * flipSecondYOp) * A₀ * (flipSecondYOp * flipSecondYOp) := by
              simp [mul_assoc]
          _ = A₀ := by rw [flipSecondYOp_mul_self]; simp
      rwa [heq]
    have hB₀_keeps2 : Keeps twoQubitTables B₀ := by
      have hA₀S : Keeps partialTransposeTables A₀ := hSpt ▸ hL_keepsS A₀ hA₀L
      intro t w hw
      have hfw : flipSecondYOp w ∈ partialTransposeTables := by
        rw [partialTransposeTables_eq_image_flipSecondY]
        exact ⟨w, hw, rfl⟩
      have hexp : exp (t • B₀) w = flipSecondYOp (exp (t • A₀) (flipSecondYOp w)) := by
        let _ : NormedAlgebra ℚ (Table (Fin 3) →L[ℝ] Table (Fin 3)) :=
          NormedAlgebra.restrictScalars ℚ ℝ _
        let u : (Table (Fin 3) →L[ℝ] Table (Fin 3))ˣ :=
          ⟨flipSecondYOp, flipSecondYOp, flipSecondYOp_mul_self, flipSecondYOp_mul_self⟩
        have hsm : t • B₀ = u * (t • A₀) * ↑u⁻¹ := by
          simp [B₀, u, mul_assoc]
        rw [hsm, exp_units_conj]
        rfl
      rw [hexp]
      have hmem := hA₀S t _ hfw
      rw [partialTransposeTables_eq_image_flipSecondY] at hmem
      rcases hmem with ⟨z, hz, hzeq⟩
      rw [← hzeq]
      change flipSecondY (flipSecondY z) ∈ twoQubitTables
      rwa [flipSecondY_involutiveL]
    obtain ⟨H₀, hH₀, hB₀_eq⟩ := keeps_twoQubitTables_exists_unitaryGen hB₀_keeps2
    have hA₀_from_B₀ : A₀ = flipSecondYOp * B₀ * flipSecondYOp := (by
      calc flipSecondYOp * B₀ * flipSecondYOp
          = (flipSecondYOp * flipSecondYOp) * A₀ * (flipSecondYOp * flipSecondYOp) := by
            simp [B₀, mul_assoc]
        _ = A₀ := by rw [flipSecondYOp_mul_self]; simp : flipSecondYOp * B₀ * flipSecondYOp = A₀).symm
    have hex_ne : ∃ a₀ b₀ : Fin 3, matrixTable H₀ (some a₀, some b₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hH₀_loc : B₀ =
          (∑ a : Fin 3, ((1 / 4 : ℝ) * matrixTable H₀ (some a, none)) •
            unitaryGen (pauli (some a) ⊗ₖ pauli none)) +
          (∑ b : Fin 3, ((1 / 4 : ℝ) * matrixTable H₀ (none, some b)) •
            unitaryGen (pauli none ⊗ₖ pauli (some b))) :=
        hB₀_eq.trans (unitaryGen_local_of_no_pair_coeff hH₀ hall)
      have hA₀_loc : A₀ =
          (∑ a : Fin 3, ((1 / 4 : ℝ) * matrixTable H₀ (some a, none)) •
            unitaryGen (pauli (some a) ⊗ₖ pauli none)) +
          (∑ b : Fin 3, ((1 / 4 : ℝ) * matrixTable H₀ (none, some b) *
            (if b = 1 then (1 : ℝ) else -1)) •
            unitaryGen (pauli none ⊗ₖ pauli (some b))) := by
        rw [hA₀_from_B₀, hH₀_loc, mul_add, add_mul]
        refine congrArg₂ (· + ·) ?_ ?_
        · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [flipSecondYOp_conj_left]
        · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [flipSecondYOp_conj_right, smul_smul]
      obtain ⟨w, x, y, hne⟩ := hA₀_coup
      rw [hA₀_loc] at hne
      have h0 := hno_coup_local (fun a => (1 / 4 : ℝ) * matrixTable H₀ (some a, none))
        (fun b => (1 / 4 : ℝ) * matrixTable H₀ (none, some b) * (if b = 1 then (1 : ℝ) else -1))
        w x y
      rcases hne with h1 | h2
      · exact h1 h0.1
      · exact h2 h0.2
    obtain ⟨a₀, b₀, hne⟩ := hex_ne
    intro H hH
    have hmem : flipSecondYOp * unitaryGen H * flipSecondYOp ∈ L :=
      su4_full_of_local_and_coupling hL'_add hL'_smul hL'_comm hL'_left hL'_right
        hH₀ (hB₀_eq ▸ hB₀L') hne H hH
    exact hmem

private theorem nMatrixTable_sub {n : ℕ}
    (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nMatrixTable (A - B) = nMatrixTable A - nMatrixTable B := by
  funext α
  simp [nMatrixTable, Matrix.mul_sub, trace_sub]

private theorem nMatrixTable_zero {n : ℕ} :
    nMatrixTable (0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 0 := by
  funext α
  simp [nMatrixTable]

private theorem nUnitaryGen_add {n : ℕ}
    (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nUnitaryGen (A + B) = nUnitaryGen A + nUnitaryGen B := by
  ext w α
  change nMatrixTable (Complex.I • ((A + B) * nTableMatrix w - nTableMatrix w * (A + B))) α =
    nMatrixTable (Complex.I • (A * nTableMatrix w - nTableMatrix w * A)) α +
      nMatrixTable (Complex.I • (B * nTableMatrix w - nTableMatrix w * B)) α
  rw [← Pi.add_apply, ← nMatrixTable_add]
  congr 1
  rw [Matrix.add_mul, Matrix.mul_add, ← smul_add]
  congr 1
  abel

private theorem nUnitaryGen_smul_real {n : ℕ} (c : ℝ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    nUnitaryGen ((c : ℂ) • A) = c • nUnitaryGen A := by
  ext w α
  change nMatrixTable (Complex.I • (((c : ℂ) • A) * nTableMatrix w -
      nTableMatrix w * ((c : ℂ) • A))) α =
    c * nMatrixTable (Complex.I • (A * nTableMatrix w - nTableMatrix w * A)) α
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm Complex.I (c : ℂ),
    nMatrixTable_smul_real, Pi.smul_apply, smul_eq_mul]

private theorem nUnitaryGen_one {n : ℕ} :
    nUnitaryGen (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 0 := by
  ext w α
  change nMatrixTable (Complex.I • (1 * nTableMatrix w - nTableMatrix w * 1)) α = 0
  rw [Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero, nMatrixTable_zero, Pi.zero_apply]

private theorem isHermitian_I_comm {n : ℕ}
    {A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • (A * B - B * A)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hA.eq, hB.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

private theorem nUnitaryGen_comm {n : ℕ}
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
  rw [nTableMatrix_nMatrixTable (isHermitian_I_comm hB hM),
    nTableMatrix_nMatrixTable (isHermitian_I_comm hA hM),
    ← Pi.sub_apply, ← nMatrixTable_sub]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  noncomm_ring

private theorem pauli_comm_cyclic (a : Fin 3) :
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

private theorem pauliProd_eq_embedPairMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (α : Fin n → Option (Fin 3)) (hrest : ∀ k : Fin n, k ≠ i → k ≠ j → α k = none) :
    pauliProd α = embedPairMatrix i j (pauli (α i) ⊗ₖ pauli (α j)) := by
  ext x y
  simp only [pauliProd, embedPairMatrix, Matrix.kroneckerMap_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
    (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  by_cases hxy : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
  · rw [ite_eq_left hxy]
    have h1 : ∏ k ∈ (Finset.univ.erase i).erase j, pauli (α k) (x k) (y k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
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

theorem keeps_nUnitaryGen_of_pairs {n : ℕ} {K : Set (NTable n)} (hKcl : IsClosed K)
    (hPair : ∀ i j : Fin n, i ≠ j →
      ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
        Keeps K (liftPair i j (unitaryGen H)))
    (hSingle : ∀ i : Fin n, ∀ a : Fin 3,
      Keeps K (nUnitaryGen (pauliProd (Function.update (fun _ => none) i (some a))))) :
    ∀ H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, H.IsHermitian →
      Keeps K (nUnitaryGen H) := by
  have hkeeps_zero : Keeps K (0 : NTable n →L[ℝ] NTable n) := fun t w hw => by
    simpa [smul_zero, exp_zero] using hw
  have hpauli_pair : ∀ (i j : Fin n), i ≠ j → ∀ (α : Fin n → Option (Fin 3)),
      (∀ k : Fin n, k ≠ i → k ≠ j → α k = none) →
      Keeps K (nUnitaryGen (pauliProd α)) := fun i j hij α hrest => by
    rw [pauliProd_eq_embedPairMatrix hij α hrest, ← liftPair_unitaryGen hij]
    refine hPair i j hij (pauli (α i) ⊗ₖ pauli (α j)) ?_
    rw [IsHermitian, conjTranspose_kronecker, (pauli_herm (α i)).eq, (pauli_herm (α j)).eq]
  have hpauli_wt : ∀ m : ℕ, ∀ α : Fin n → Option (Fin 3),
      (Finset.univ.filter fun i : Fin n => (α i).isSome).card = m →
      Keeps K (nUnitaryGen (pauliProd α)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro α hm
      let s := Finset.univ.filter fun i : Fin n => (α i).isSome
      have hs : s.card = m := hm
      match m with
      | 0 =>
        have hnone : ∀ i : Fin n, α i = none := fun i => by
          by_contra hne
          have hmem : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ i, Option.isSome_iff_ne_none.2 hne⟩
          have hpos : 0 < s.card := Finset.card_pos.2 ⟨i, hmem⟩
          omega
        have h1 : pauliProd α = 1 := by
          ext x y
          simp only [pauliProd, hnone, Matrix.one_apply]
          by_cases hxy : x = y
          · subst hxy; simp [pauli]
          · rw [ite_eq_right hxy]
            have hex : ∃ i : Fin n, x i ≠ y i := by
              by_contra hall; push Not at hall; exact hxy (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauli, hi])
        rw [h1, nUnitaryGen_one]
        exact hkeeps_zero
      | 1 =>
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hs
        have hmem : i ∈ s := by rw [hi]; simp
        have his : (α i).isSome := (Finset.mem_filter.1 hmem).2
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 his
        have heq : α = Function.update (fun _ => none) i (some a) := by
          funext k
          by_cases hki : k = i
          · subst hki; simp [ha]
          · rw [Function.update_of_ne hki]
            by_contra hne
            have hkmem : k ∈ s := Finset.mem_filter.2
              ⟨Finset.mem_univ k, Option.isSome_iff_ne_none.2 hne⟩
            rw [hi, Finset.mem_singleton] at hkmem
            exact hki hkmem
        rw [heq]
        exact hSingle i a
      | 2 =>
        obtain ⟨i, j, hij, hs2⟩ := Finset.card_eq_two.1 hs
        refine hpauli_pair i j hij α fun k hki hkj => ?_
        by_contra hne
        have hkmem : k ∈ s := Finset.mem_filter.2
          ⟨Finset.mem_univ k, Option.isSome_iff_ne_none.2 hne⟩
        rw [hs2] at hkmem
        simp [hki, hkj] at hkmem
      | k + 3 =>
        have h1lt : 1 < s.card := by omega
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h1lt
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hi).2
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hj).2
        obtain ⟨c, d, hcd⟩ := pauli_comm_cyclic a
        let β : Fin n → Option (Fin 3) := Function.update (Function.update α i (some c)) j none
        let γ : Fin n → Option (Fin 3) :=
          Function.update (Function.update (fun _ => none) i (some d)) j (some b)
        have hβ_filt : (Finset.univ.filter fun l : Fin n => (β l).isSome) = s.erase j := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s]
          by_cases hlj : l = j
          · subst hlj; simp [β]
          · by_cases hli : l = i
            · subst hli; simp [β, hij, ha]
            · simp [β, hli, hlj]
        have hβ_card : (Finset.univ.filter fun l : Fin n => (β l).isSome).card = k + 2 := by
          rw [hβ_filt, Finset.card_erase_of_mem hj, hs]
          omega
        have hKβ : Keeps K (nUnitaryGen (pauliProd β)) := ih (k + 2) (by omega) β hβ_card
        have hKγ : Keeps K (nUnitaryGen (pauliProd γ)) :=
          hpauli_pair i j hij γ fun l hli hlj => by simp [γ, hli, hlj]
        have hcomm_eq : Complex.I • (pauliProd β * pauliProd γ - pauliProd γ * pauliProd β) =
            (-2 : ℂ) • pauliProd α := by
          ext x z
          simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, pauliProd_mul]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hβi : β i = some c := by simp [β, hij]
          have hγi : γ i = some d := by simp [γ, hij]
          have hrest_βγ : ∏ l ∈ Finset.univ.erase i, (pauli (β l) * pauli (γ l)) (x l) (z l) =
              ∏ l ∈ Finset.univ.erase i, pauli (α l) (x l) (z l) := by
            refine Finset.prod_congr rfl fun l hl => ?_
            have hli : l ≠ i := (Finset.mem_erase.1 hl).1
            by_cases hlj : l = j
            · subst hlj; simp [β, γ, hb, show pauli none = 1 from rfl]
            · simp [β, γ, hli, hlj, show pauli none = 1 from rfl]
          have hrest_γβ : ∏ l ∈ Finset.univ.erase i, (pauli (γ l) * pauli (β l)) (x l) (z l) =
              ∏ l ∈ Finset.univ.erase i, pauli (α l) (x l) (z l) := by
            refine Finset.prod_congr rfl fun l hl => ?_
            have hli : l ≠ i := (Finset.mem_erase.1 hl).1
            by_cases hlj : l = j
            · subst hlj; simp [β, γ, hb, show pauli none = 1 from rfl]
            · simp [β, γ, hli, hlj, show pauli none = 1 from rfl]
          rw [hβi, hγi, hrest_βγ, hrest_γβ, ← sub_mul, ← mul_assoc]
          have hci := congrFun (congrFun hcd (x i)) (z i)
          simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hci
          rw [hci, pauliProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ha]
          ring
        have hKcomm := hKβ.commutator hKcl hKγ
        rw [nUnitaryGen_comm (pauliProd_isHermitian β) (pauliProd_isHermitian γ), hcomm_eq,
          show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, nUnitaryGen_smul_real] at hKcomm
        have hres := hKcomm.smul (-1 / 2 : ℝ)
        rwa [smul_smul, show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, one_smul] at hres
  intro H hH
  have hH_eq : H = ∑ α : Fin n → Option (Fin 3),
      (((1 / (2 ^ n : ℝ) * nMatrixTable H α : ℝ) : ℂ)) • pauliProd α := by
    conv_lhs => rw [← nTableMatrix_nMatrixTable hH]
    simp only [nTableMatrix, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.ofReal_mul]
  have hgen_sum : ∀ (s : Finset (Fin n → Option (Fin 3))) (c : (Fin n → Option (Fin 3)) → ℝ),
      Keeps K (nUnitaryGen (∑ α ∈ s, (c α : ℂ) • pauliProd α)) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : nUnitaryGen (0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 0 := by
        ext w α
        change nMatrixTable (Complex.I • (0 * nTableMatrix w - nTableMatrix w * 0)) α = 0
        simp [nMatrixTable]
      rw [h0]
      exact hkeeps_zero
    | @insert α s hα ih =>
      rw [Finset.sum_insert hα, nUnitaryGen_add, nUnitaryGen_smul_real]
      exact ((hpauli_wt _ α rfl).smul (c α)).add hKcl ih
  rw [hH_eq]
  exact hgen_sum Finset.univ (fun α => 1 / (2 ^ n : ℝ) * nMatrixTable H α)

private theorem exists_householder_involution {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (c : ℂ),
      IsInvolution H ∧ c * star c = 1 ∧ H *ᵥ Pi.single (fun _ => 0) 1 = c • ψ := by
  let e₀ : (Fin n → Fin 2) → ℂ := Pi.single (fun _ => 0) 1
  let z : ℂ := ψ (fun _ => 0)
  let r : ℝ := ‖z‖
  let c : ℂ := if z = 0 then 1 else -(star z / (r : ℂ))
  have hc_norm : c * star c = 1 := by
    by_cases hz : z = 0
    · simp [c, hz]
    · have hr : (r : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      have hzz : star z * z = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      have hsr : star (r : ℂ) = (r : ℂ) := by simp
      simp only [c, hz, ↓reduceIte, star_neg, star_div₀, star_star, hsr, neg_mul, mul_neg, neg_neg]
      have h1 : (star z / (r : ℂ)) * (z / (r : ℂ)) =
          (star z * z) / ((r : ℂ) * (r : ℂ)) := by ring
      rw [h1, hzz]
      push_cast
      field_simp
  have hcz : c * z = -((r : ℝ) : ℂ) := by
    by_cases hz : z = 0
    · simp [c, r, hz]
    · have hr : (r : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      have hzz : star z * z = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      simp only [c, hz, ↓reduceIte]
      have h1 : -(star z / (r : ℂ)) * z = -(star z * z) / (r : ℂ) := by ring
      rw [h1, hzz]
      push_cast
      field_simp
  let φ : (Fin n → Fin 2) → ℂ := c • ψ
  have hφ0 : φ (fun _ => 0) = -((r : ℝ) : ℂ) := by
    simp only [φ, Pi.smul_apply, smul_eq_mul, hcz, z]
  have hφ_norm : star φ ⬝ᵥ φ = 1 := by
    simp only [φ, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hψ, mul_one]
    exact hc_norm
  let v : (Fin n → Fin 2) → ℂ := e₀ - φ
  have he0_norm : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
  have he0_φ : star e₀ ⬝ᵥ φ = -((r : ℝ) : ℂ) := by
    simp [e₀, dotProduct, Pi.single_apply, hφ0]
  have hφ_e0 : star φ ⬝ᵥ e₀ = -((r : ℝ) : ℂ) := by
    simp [e₀, dotProduct, Pi.single_apply, hφ0]
  have hvv : star v ⬝ᵥ v = ((2 * (1 + r) : ℝ) : ℂ) := by
    simp only [v, star_sub, sub_dotProduct, dotProduct_sub, he0_norm, hφ_norm, he0_φ, hφ_e0]
    push_cast
    ring
  have hv_e0 : star v ⬝ᵥ e₀ = ((1 + r : ℝ) : ℂ) := by
    simp only [v, star_sub, sub_dotProduct, he0_norm, hφ_e0]
    push_cast
    ring
  have h1r_pos : 0 < 1 + r := by positivity
  have h1r_ne : ((1 + r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1r_pos.ne'
  let a : ℝ := (1 + r)⁻¹
  let H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := 1 - (a : ℂ) • vecMulVec v (star v)
  have houter_sq : vecMulVec v (star v) * vecMulVec v (star v) =
      (star v ⬝ᵥ v) • vecMulVec v (star v) := by
    ext x y
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine ⟨H, c, ⟨?_, ?_⟩, hc_norm, ?_⟩
  · simp only [H, conjTranspose_sub, conjTranspose_one, conjTranspose_smul]
    congr 1
    simp only [Complex.star_def, Complex.conj_ofReal]
    congr 1
    ext x y
    simp only [conjTranspose_apply, vecMulVec_apply, Pi.star_apply, star_mul', star_star, mul_comm]
  · simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, smul_smul, houter_sq, hvv]
    have ha_eq : (a : ℂ) * ((a : ℂ) * ((2 * (1 + r) : ℝ) : ℂ)) = 2 * (a : ℂ) := by
      simp only [a, Complex.ofReal_inv]
      push_cast
      field_simp
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (vecMulVec v (star v) x y) * ha_eq
  · ext x
    simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hmv : (vecMulVec v (star v) *ᵥ e₀) x = v x * (star v ⬝ᵥ e₀) := by
      simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmv, hv_e0]
    have ha1 : (a : ℂ) * ((1 + r : ℝ) : ℂ) = 1 := by
      simp only [a, Complex.ofReal_inv]
      exact inv_mul_cancel₀ h1r_ne
    have hmul : (a : ℂ) * (v x * ((1 + r : ℝ) : ℂ)) = v x := by
      calc (a : ℂ) * (v x * ((1 + r : ℝ) : ℂ)) = ((a : ℂ) * ((1 + r : ℝ) : ℂ)) * v x := by ring
        _ = v x := by rw [ha1, one_mul]
    rw [hmul]
    simp only [v, Pi.sub_apply, φ, Pi.smul_apply, smul_eq_mul]
    ring

private theorem exp_nUnitaryGen_involution_quarter {n : ℕ}
    {H M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hH : IsInvolution H) (hM : M.IsHermitian) :
    exp ((Real.pi / 2) • nUnitaryGen H) (nMatrixTable M) = nMatrixTable (H * M * H) := by
  rw [exp_nUnitaryGen_phase hH hM (Real.pi / 2), phase_quarter]
  congr 1
  simp only [conjTranspose_smul, hH.hermitian, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem eq_nQubitTables_of_keeps_nUnitaryGen {n : ℕ} {K : Set (NTable n)}
    (hK : NChanceTables n K) (hconv : Convex ℝ K)
    (hU : ∀ H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, H.IsHermitian →
      Keeps K (nUnitaryGen H)) :
    K = nQubitTables n := by
  let e₀ : (Fin n → Fin 2) → ℂ := Pi.single (fun _ => 0) 1
  have hP0_herm : (vecMulVec e₀ (star e₀)).IsHermitian := (posSemidef_vecMulVec_self_star e₀).1
  have hP0_mem : nMatrixTable (vecMulVec e₀ (star e₀)) ∈ K := by
    have htab : nMatrixTable (vecMulVec e₀ (star e₀)) = tensN (fun _ : Fin n => one + hat (axis 2)) := by
      funext α
      simp only [nMatrixTable, tensN]
      have htr : (pauliProd α * vecMulVec e₀ (star e₀)).trace =
          ∏ i : Fin n, pauli (α i) 0 0 := by
        rw [trace_mul_vecMulVec]
        simp only [dotProduct, mulVec, e₀, Pi.single_apply, Pi.star_apply, pauliProd]
        simp
      have hsingle : ∀ o : Option (Fin 3),
          pauli o 0 0 = (((one + hat (axis 2) : Row (Fin 3)) o : ℝ) : ℂ) := fun o => by
        rcases o with _ | k
        · simp [pauli, one, hat]
        · fin_cases k <;> simp [pauli, one, hat, axis]
      rw [htr]
      simp_rw [hsingle]
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    rw [htab]
    exact hK.product_mem (fun _ => axis 2) (fun _ => by simp)
  have hconj_vec : ∀ (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (v : (Fin n → Fin 2) → ℂ),
      U * vecMulVec v (star v) * Uᴴ = vecMulVec (U *ᵥ v) (star (U *ᵥ v)) := fun U v => by
    ext x y
    simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, mulVec,
      dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hpure_mem : ∀ (ψ : (Fin n → Fin 2) → ℂ), star ψ ⬝ᵥ ψ = 1 →
      nMatrixTable (vecMulVec ψ (star ψ)) ∈ K := by
    intro ψ hψ
    obtain ⟨H, c, hH, hc, hHe⟩ := exists_householder_involution ψ hψ
    have hstep := hU H hH.hermitian (Real.pi / 2) _ hP0_mem
    rw [exp_nUnitaryGen_involution_quarter hH hP0_herm] at hstep
    have hmat : H * vecMulVec e₀ (star e₀) * H = vecMulVec ψ (star ψ) := by
      conv_lhs => arg 2; rw [← hH.hermitian]
      rw [hconj_vec, hHe]
      ext x y
      simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, star_smul, smul_eq_mul]
      calc (c * ψ x) * (star c * star (ψ y)) = (c * star c) * (ψ x * star (ψ y)) := by ring
        _ = ψ x * star (ψ y) := by rw [hc, one_mul]
    rwa [hmat] at hstep
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    let M := nTableMatrix w
    have hM_herm : M.IsHermitian := nTableMatrix_isHermitian w
    refine ⟨M, ⟨?_, ?_⟩, nMatrixTable_nTableMatrix w⟩
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM_herm, fun x => ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · obtain ⟨r, ψ, -, hψ, rfl⟩ := exists_unit_scale x hx
        obtain ⟨H, c, hH, hc, hHe⟩ := exists_householder_involution ψ hψ
        have hMw : nMatrixTable M ∈ K := by rwa [nMatrixTable_nTableMatrix]
        have hstep := hU H hH.hermitian (Real.pi / 2) _ hMw
        rw [exp_nUnitaryGen_involution_quarter hH hM_herm] at hstep
        have hnn := hK.chance _ hstep (fun _ => axis 2) (fun _ => by simp)
        rw [evN_axis2_nMatrixTable] at hnn
        have hpos2 : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        have hre_nn : 0 ≤ ((H * M * H) (fun _ => 0) (fun _ => 0)).re := by nlinarith
        have hquad : (H * M * H) (fun _ => 0) (fun _ => 0) = star ψ ⬝ᵥ M *ᵥ ψ := by
          have h1 : (H * M * H) (fun _ => 0) (fun _ => 0) =
              star (H *ᵥ e₀) ⬝ᵥ M *ᵥ (H *ᵥ e₀) := by
            have hH_apply : ∀ a b, star (H b a) = H a b := fun a b => by
              simpa [conjTranspose_apply] using congrFun (congrFun hH.hermitian a) b
            simp only [Matrix.mul_apply, dotProduct, mulVec, e₀, Pi.single_apply, Pi.star_apply,
              Finset.sum_mul, Finset.mul_sum, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hH_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [h1, hHe, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
            mul_comm (star c) c, hc, one_smul]
        rw [hquad] at hre_nn
        have him : (star ψ ⬝ᵥ M *ᵥ ψ).im = 0 := by
          simpa using hM_herm.im_star_dotProduct_mulVec_self ψ
        have h3 : 0 ≤ star ψ ⬝ᵥ M *ᵥ ψ := Complex.nonneg_iff.2 ⟨hre_nn, him.symm⟩
        rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
        exact smul_nonneg (star_mul_self_nonneg (r : ℂ)) h3
    · have htr : M.trace = (w (fun _ => none) : ℂ) := by
        simp only [M, nTableMatrix, trace_smul, trace_sum]
        have hsum : ∑ α : Fin n → Option (Fin 3), (w α : ℂ) • (pauliProd α).trace =
            (w (fun _ => none) : ℂ) * ((2 ^ n : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single (fun _ : Fin n => (none : Option (Fin 3)))]
          · have h1 : (pauliProd (fun _ : Fin n => (none : Option (Fin 3)))).trace =
                ((2 ^ n : ℝ) : ℂ) := by
              have h := pauliProd_mul_trace (fun _ : Fin n => (none : Option (Fin 3)))
                (fun _ : Fin n => (none : Option (Fin 3)))
              have hprod1 : pauliProd (fun _ : Fin n => (none : Option (Fin 3))) *
                  pauliProd (fun _ : Fin n => (none : Option (Fin 3))) =
                  pauliProd (fun _ : Fin n => (none : Option (Fin 3))) := by
                ext x z; rw [pauliProd_mul]; refine Finset.prod_congr rfl fun i _ => by simp [pauli]
              rw [hprod1, ite_eq_left rfl] at h
              simpa using h
            rw [h1, smul_eq_mul]
          · intro α _ hα
            have h0 : (pauliProd α).trace = 0 := by
              have h := pauliProd_mul_trace (fun _ : Fin n => (none : Option (Fin 3))) α
              have hprod1 : pauliProd (fun _ : Fin n => (none : Option (Fin 3))) * pauliProd α =
                  pauliProd α := by
                ext x z; rw [pauliProd_mul]; refine Finset.prod_congr rfl fun i _ => by simp [pauli]
              rw [hprod1, ite_eq_right (Ne.symm hα)] at h
              exact h
            rw [h0, smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, smul_eq_mul]
        have hpos : ((2 ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 ^ n : ℝ) ≠ 0)
        push_cast
        field_simp
      have hw0 : w (fun _ => none) = 1 := by
        have ht := hK.total w hw
        rw [evN_apply, Finset.sum_eq_single (fun _ : Fin n => (none : Option (Fin 3)))] at ht
        · simpa [one] using ht
        · intro α _ hα
          have hex : ∃ i : Fin n, α i ≠ none := by
            by_contra hall; push Not at hall; exact hα (funext hall)
          obtain ⟨i, hi⟩ := hex
          have h0 : ∏ k : Fin n, (one : Row (Fin 3)) (α k) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            rcases hαi : α i with _ | a
            · exact absurd hαi hi
            · rfl
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr, hw0, Complex.ofReal_one]
  · rintro w ⟨ρ, hρ, rfl⟩
    let u : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      (hρ.1.1.eigenvectorUnitary : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self hρ.1.1.eigenvectorUnitary
    let lam : (Fin n → Fin 2) → ℝ := hρ.1.1.eigenvalues
    let v : (Fin n → Fin 2) → ((Fin n → Fin 2) → ℂ) := fun k p => u p k
    have hv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by
      simpa [dotProduct, Matrix.mul_apply, conjTranspose_apply, v] using congrFun (congrFun hu k) k
    have hρ_sum : ρ = ∑ k : Fin n → Fin 2, (lam k : ℂ) • vecMulVec (v k) (star (v k)) := by
      have hspec := hρ.1.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      conv_lhs => rw [hspec]
      ext p q
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply,
        Matrix.star_eq_conjTranspose, conjTranspose_apply, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, u, v, lam]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hmt_sum : nMatrixTable ρ = ∑ k : Fin n → Fin 2,
        lam k • nMatrixTable (vecMulVec (v k) (star (v k))) := by
      rw [hρ_sum]
      funext α
      simp only [nMatrixTable, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
        Complex.re_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by simp [Complex.mul_re]
    rw [hmt_sum]
    have hlam_sum : ∑ k : Fin n → Fin 2, lam k = 1 := by
      have htr' : (1 : ℂ) = ∑ k : Fin n → Fin 2, (lam k : ℂ) :=
        hρ.2.symm.trans hρ.1.1.trace_eq_sum_eigenvalues
      exact Complex.ofReal_injective (by simpa using htr'.symm)
    exact hconv.sum_mem (fun k _ => hρ.1.eigenvalues_nonneg k) hlam_sum
      (fun k _ => hpure_mem (v k) (hv k))

private theorem nMatrixTable_tensor_bloch {n : ℕ} (ν : Fin n → (ball 3).states) :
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

theorem closure_ntable_eq_relabeled_nQubitTables {n : ℕ} {U : Type*} [AddCommGroup U]
    [Module ℝ U] {P : StateSpace U} (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hPairs : ∀ i j : Fin n, i ≠ j → R.PairInteracts i j) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨Fin.elim0, ?_⟩
    have hset : Set.range (relabelY Fin.elim0 R).table = {w : NTable 0 | w Fin.elim0 = 1} := by
      ext w
      constructor
      · rintro ⟨ρ, rfl⟩
        have htot := (relabelY Fin.elim0 R).table_total ρ
        simpa [show (fun _ : Fin 0 => (none : Option (Fin 3))) = Fin.elim0 from
          Subsingleton.elim _ _] using htot
      · intro hw
        obtain ⟨ρ₀, hρ₀⟩ := P.nonempty
        refine ⟨⟨ρ₀, hρ₀⟩, funext fun α => ?_⟩
        rw [show α = Fin.elim0 from Subsingleton.elim _ _, hw]
        have htot := (relabelY Fin.elim0 R).table_total ⟨ρ₀, hρ₀⟩
        simpa [show (fun _ : Fin 0 => (none : Option (Fin 3))) = Fin.elim0 from
          Subsingleton.elim _ _] using htot
    have hq0 : nQubitTables 0 = {w : NTable 0 | w Fin.elim0 = 1} := by
      ext w
      constructor
      · rintro ⟨M, ⟨-, htr⟩, rfl⟩
        have htr1 : M Fin.elim0 Fin.elim0 = 1 := by
          change ∑ x : Fin 0 → Fin 2, M x x = 1 at htr
          rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 2)] at htr
          · exact htr
          · intro x _ hx; exact absurd (Subsingleton.elim x Fin.elim0) hx
          · intro h; exact absurd (Finset.mem_univ _) h
        have hM1 : M = 1 := by
          ext x y
          rw [show x = Fin.elim0 from Subsingleton.elim _ _,
            show y = Fin.elim0 from Subsingleton.elim _ _]
          simpa using htr1
        subst hM1
        have hp1 : pauliProd (Fin.elim0 : Fin 0 → Option (Fin 3)) = 1 := by
          ext x y
          rw [show x = Fin.elim0 from Subsingleton.elim _ _,
            show y = Fin.elim0 from Subsingleton.elim _ _]
          simp [pauliProd]
        simp [nMatrixTable, hp1, Matrix.trace]
      · intro hw
        refine ⟨1, ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩, funext fun α => ?_⟩
        rw [show α = Fin.elim0 from Subsingleton.elim _ _, hw]
        have hp1 : pauliProd (Fin.elim0 : Fin 0 → Option (Fin 3)) = 1 := by
          ext x y
          rw [show x = Fin.elim0 from Subsingleton.elim _ _,
            show y = Fin.elim0 from Subsingleton.elim _ _]
          simp [pauliProd]
        simp [nMatrixTable, hp1, Matrix.trace]
    have hcl : IsClosed {w : NTable 0 | w Fin.elim0 = 1} :=
      isClosed_eq (continuous_apply Fin.elim0) continuous_const
    rw [hset, hcl.closure_eq, hq0]
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨fun _ => false, ?_⟩
      have htab_eq : (relabelY (fun _ => false) R).table = R.table := by
        funext ρ α
        rw [relabelY_table]
        simp [flipYAt]
      rw [htab_eq]
      have hrange : Set.range R.table =
          {w : NTable 1 | ∃ ω : (ball 3).states, w = tensN fun _ => stateRow ω} := by
        ext w
        constructor
        · rintro ⟨ρ, rfl⟩
          obtain ⟨c, ω, hc⟩ := R.part_given ρ 0 (fun _ => Question.always (ball 3))
          have hc1 : c = 1 := by
            have h := hc (Question.always (ball 3))
            have hupd : Function.update (fun _ : Fin 1 => Question.always (ball 3)) 0
                (Question.always (ball 3)) = fun _ => Question.always (ball 3) := by
              funext i; fin_cases i; simp
            rw [hupd, R.joint_always] at h
            simpa [Question.always] using h.symm
          have hρ : ρ = R.prod (fun _ => ω) := R.parts_suffice _ _ fun qs => by
            have hupd : qs = Function.update (fun _ : Fin 1 => Question.always (ball 3)) 0 (qs 0) := by
              funext i; fin_cases i; simp
            rw [hupd, hc (qs 0), hc1, one_mul, R.joint_prod]
            simp
          exact ⟨ω, by rw [hρ, R.table_prod]⟩
        · rintro ⟨ω, rfl⟩
          exact ⟨R.prod fun _ => ω, R.table_prod _⟩
      have hq1 : nQubitTables 1 =
          {w : NTable 1 | ∃ ω : (ball 3).states, w = tensN fun _ => stateRow ω} := by
        ext w
        constructor
        · rintro ⟨M, hM, rfl⟩
          let e1 : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
          let M' : Matrix (Fin 2) (Fin 2) ℂ := M.submatrix e1.symm e1.symm
          have hM' : M' ∈ (quantum (Fin 2)).states := by
            refine ⟨hM.1.submatrix e1.symm, ?_⟩
            have htr := hM.2
            rw [← htr]
            simp only [Matrix.trace, Matrix.diag, M', Matrix.submatrix_apply]
            exact (Fintype.sum_equiv e1 (fun f => M f f) (fun a => M (e1.symm a) (e1.symm a))
              fun f => by rw [e1.symm_apply_apply]).symm
          let ω : (ball 3).states := ballIsQubit.toEquiv.symm ⟨M', hM'⟩
          have hbl : bloch ω = M' := by
            have h := congrArg Subtype.val (ballIsQubit.toEquiv.apply_symm_apply ⟨M', hM'⟩)
            exact h
          have hMeq : M = fun x y => ∏ i : Fin 1, bloch ω (x i) (y i) := by
            ext x y
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hbl, M',
              Matrix.submatrix_apply]
            have hx : e1.symm (x 0) = x := funext fun i => by fin_cases i; rfl
            have hy : e1.symm (y 0) = y := funext fun i => by fin_cases i; rfl
            rw [hx, hy]
          exact ⟨ω, by rw [hMeq, nMatrixTable_tensor_bloch]⟩
        · rintro ⟨ω, rfl⟩
          let e1 : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
          let M : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
            fun x y => ∏ i : Fin 1, bloch ω (x i) (y i)
          have hMsub : M = (bloch ω).submatrix e1 e1 := by
            ext x y
            simp [M, e1]
          have hM : M ∈ (quantum (Fin 1 → Fin 2)).states := by
            have hbl := bloch_mem (ball_norm_le ω)
            refine ⟨hMsub ▸ hbl.1.submatrix e1, ?_⟩
            simp only [Matrix.trace, Matrix.diag, M, Finset.univ_unique, Fin.default_eq_zero,
              Finset.prod_singleton]
            rw [Fintype.sum_equiv e1 (fun f => bloch ω (f 0) (f 0)) (fun a => bloch ω a a)
              fun _ => rfl]
            exact hbl.2
          exact ⟨M, hM, nMatrixTable_tensor_bloch (fun _ => ω)⟩
      have hcl : IsClosed {w : NTable 1 | ∃ ω : (ball 3).states, w = tensN fun _ => stateRow ω} := by
        have hchar : {w : NTable 1 | ∃ ω : (ball 3).states, w = tensN fun _ => stateRow ω} =
            {w : NTable 1 | w (fun _ => none) = 1 ∧
              ‖(WithLp.toLp 2 fun a : Fin 3 => w (fun _ => some a) : E 3)‖ ≤ 1} := by
          ext w
          constructor
          · rintro ⟨ω, rfl⟩
            refine ⟨by simp [tensN, stateRow, one, hat], ?_⟩
            have hv : (WithLp.toLp 2 fun a : Fin 3 =>
                (tensN fun _ : Fin 1 => stateRow ω) (fun _ => some a) : E 3) = (ω : E 3) := by
              ext a; simp [tensN, stateRow, one, hat]
            rw [hv]
            exact ball_norm_le ω
          · rintro ⟨h1, h2⟩
            let v : E 3 := WithLp.toLp 2 fun a : Fin 3 => w (fun _ => some a)
            refine ⟨⟨v, mem_closedBall_zero_iff.2 h2⟩, funext fun α => ?_⟩
            have hα : α = fun _ => α 0 := funext fun i => by fin_cases i; rfl
            rw [hα]
            rcases h0 : α 0 with _ | a
            · simp [tensN, stateRow, one, hat, h1]
            · simp [tensN, stateRow, one, hat, v]
        rw [hchar]
        have hcont_v : Continuous (fun w : NTable 1 =>
            (WithLp.toLp 2 fun a : Fin 3 => w (fun _ => some a) : E 3)) :=
          (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
            (continuous_pi fun a => continuous_apply _)
        exact (isClosed_eq (continuous_apply _) continuous_const).inter
          (isClosed_le hcont_v.norm continuous_const)
      rw [hrange, hcl.closure_eq, hq1]
    · have hn2 : 2 ≤ n := by omega
      let i₀ : Fin n := ⟨0, by omega⟩
      let K : Set (NTable n) := closure (Set.range R.table)
      have hK : NChanceTables n K := R.nChanceTables
      have hKconv : Convex ℝ K := by
        have hcr : Convex ℝ (Set.range R.table) := by
          rintro _ ⟨ρ₁, rfl⟩ _ ⟨ρ₂, rfl⟩ a b ha hb hab
          exact ⟨P.mix ρ₁ ρ₂ a b ha hb hab, R.table_mix ρ₁ ρ₂ a b ha hb hab⟩
        exact hcr.closure
      let sPair : ∀ (i j : Fin n), i ≠ j → Bool := fun i j hij =>
        (exists_pair_signedGen_of_interacts R hij (hTurns i) (hTurns j) (hPairs i j hij)).choose
      have hsPair : ∀ (i j : Fin n) (hij : i ≠ j),
          ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
            Keeps K (liftPair i j (signedPairGen (sPair i j hij) H)) := fun i j hij =>
        (exists_pair_signedGen_of_interacts R hij (hTurns i) (hTurns j) (hPairs i j hij)).choose_spec
      let ε : Fin n → Bool := fun k => if h : k = i₀ then false else sPair i₀ k (Ne.symm h)
      refine ⟨ε, ?_⟩
      let K' : Set (NTable n) := flipYAt ε '' K
      have hK'_eq : closure (Set.range (relabelY ε R).table) = K' := by
        have hrange_eq : Set.range (relabelY ε R).table = flipYAt ε '' Set.range R.table := by
          ext w
          simp only [Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨ρ, rfl⟩; exact ⟨R.table ρ, ⟨ρ, rfl⟩, (relabelY_table ε R ρ).symm⟩
          · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩; exact ⟨ρ, relabelY_table ε R ρ⟩
        have hK'_cl : IsClosed K' := by
          have himg : K' = flipYAtCLM ε ⁻¹' K := by
            ext w
            constructor
            · rintro ⟨z, hz, rfl⟩
              change flipYAt ε (flipYAt ε z) ∈ K
              rwa [flipYAt_involutive]
            · intro hw; exact ⟨flipYAt ε w, hw, flipYAt_involutive ε w⟩
          rw [himg]
          exact isClosed_closure.preimage (flipYAtCLM ε).continuous
        rw [hrange_eq]
        refine Set.Subset.antisymm
          (closure_minimal (Set.image_mono subset_closure) hK'_cl) ?_
        rintro _ ⟨w, hw, rfl⟩
        have hmaps : Set.MapsTo (flipYAtCLM ε) (Set.range R.table) (flipYAt ε '' Set.range R.table) :=
          fun z hz => ⟨z, hz, rfl⟩
        exact hmaps.closure (flipYAtCLM ε).continuous hw
      rw [hK'_eq]
      have hK'_cl : IsClosed K' := hK'_eq ▸ isClosed_closure
      have hK'_nc : NChanceTables n K' := nChanceTables_flipYAt hK ε
      have hK'_conv : Convex ℝ K' := hKconv.linear_image (flipYAtCLM ε).toLinearMap
      have hconj_unitary : ∀ {i j : Fin n} (hij : i ≠ j) {s : Bool},
          (∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
            Keeps K (liftPair i j (signedPairGen s H))) →
          xor (xor s (ε i)) (ε j) = false →
          ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
            Keeps K' (liftPair i j (unitaryGen H)) := by
        intro i j hij s hKs hx H hH
        let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := if ε i then -Hᵀ else H
        have hH₀ : H₀.IsHermitian := by
          cases hε : ε i
          · simp [H₀, hε, hH]
          · simp only [H₀, hε, ite_true]
            ext p q
            simpa [conjTranspose_apply, transpose_apply] using
              congrArg (fun z => -z) (congrFun (congrFun hH.eq q) p)
        have hk := keeps_flipYAt_image ε (hKs H₀ hH₀)
        rw [flipYAt_conj_liftPair_signedPairGen hij] at hk
        have hback : (if ε i then -H₀ᵀ else H₀) = H := by
          cases hε : ε i <;> simp [H₀, hε]
        simpa [hx, hback, signedPairGen] using hk
      have hswap_pair : ∀ {i j : Fin n} (hij : i ≠ j),
          (∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
            Keeps K' (liftPair i j (unitaryGen H))) →
          ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
            Keeps K' (liftPair j i (unitaryGen H)) := by
        intro i j hij hKij H hH
        let Hsw : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q => H (p.2, p.1) (q.2, q.1)
        have hHsw : Hsw.IsHermitian := by
          ext p q
          change (starRingEnd ℂ) (H (q.2, q.1) (p.2, p.1)) = H (p.2, p.1) (q.2, q.1)
          exact congrFun (congrFun hH.eq (p.2, p.1)) (q.2, q.1)
        have hemb : embedPairMatrix j i H = embedPairMatrix i j Hsw := by
          ext x y
          simp only [embedPairMatrix, Hsw]
          by_cases hxy : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
          · have hxy' : ∀ k : Fin n, k ≠ j → k ≠ i → x k = y k := fun k h1 h2 => hxy k h2 h1
            rw [ite_eq_left hxy', ite_eq_left hxy]
          · have hxy' : ¬∀ k : Fin n, k ≠ j → k ≠ i → x k = y k :=
              fun h => hxy fun k h1 h2 => h k h2 h1
            rw [ite_eq_right hxy', ite_eq_right hxy]
        rw [liftPair_unitaryGen hij.symm, hemb, ← liftPair_unitaryGen hij]
        exact hKij Hsw hHsw
      have hPair_K' : ∀ i j : Fin n, i ≠ j →
          ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
            Keeps K' (liftPair i j (unitaryGen H)) := by
        intro i j hij
        by_cases hi0 : i = i₀
        · subst hi0
          refine hconj_unitary hij (hsPair i₀ j hij) ?_
          have hj0 : j ≠ i₀ := hij.symm
          simp [ε, hj0]
        · by_cases hj0 : j = i₀
          · subst hj0
            refine hswap_pair hij.symm (hconj_unitary hij.symm (hsPair i₀ i hij.symm) ?_)
            simp [ε, hi0]
          · refine hconj_unitary hij (hsPair i j hij) ?_
            have htri := no_odd_transposed_triangle_of_distinct hK
              (Ne.symm hi0) hij (Ne.symm hj0)
              (sPair i₀ i (Ne.symm hi0)) (sPair i j hij) (sPair i₀ j (Ne.symm hj0))
              (hsPair i₀ i (Ne.symm hi0)) (hsPair i j hij) (hsPair i₀ j (Ne.symm hj0))
            simp only [ε, hi0, hj0, ↓reduceDIte]
            cases h1 : sPair i₀ i (Ne.symm hi0) <;> cases h2 : sPair i j hij <;>
              cases h3 : sPair i₀ j (Ne.symm hj0) <;> simp_all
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
            embedPairMatrix i j (pauli (some a) ⊗ₖ pauli none) := by
          have h := pauliProd_eq_embedPairMatrix hij (Function.update (fun _ => none) i (some a))
            (fun k hki _ => Function.update_of_ne hki _ _)
          simpa [hij.symm] using h
        rw [hpauli_eq, ← liftPair_unitaryGen hij]
        refine hPair_K' i j hij (pauli (some a) ⊗ₖ pauli none) ?_
        rw [IsHermitian, conjTranspose_kronecker, (pauli_herm _).eq, (pauli_herm _).eq]
      exact eq_nQubitTables_of_keeps_nUnitaryGen hK'_nc hK'_conv
        (keeps_nUnitaryGen_of_pairs hK'_cl hPair_K' hSingle_K')

theorem range_ntable_and_sameStates_of_isClosed {n : ℕ} {U : Type*} [AddCommGroup U]
    [Module ℝ U] {P : StateSpace U} (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hPairs : ∀ i j : Fin n, i ≠ j → R.PairInteracts i j)
    (hcl : IsClosed (Set.range R.table)) :
    (∃ ε : Fin n → Bool, Set.range (relabelY ε R).table = nQubitTables n) ∧
      Nonempty (SameStates P (quantum (Fin n → Fin 2))) := by
  obtain ⟨ε, hcl_eq⟩ := closure_ntable_eq_relabeled_nQubitTables R hTurns hPairs
  have hcl_rel : IsClosed (Set.range (relabelY ε R).table) := by
    have heq : Set.range (relabelY ε R).table = flipYAtCLM ε ⁻¹' Set.range R.table := by
      ext w
      constructor
      · rintro ⟨ρ, rfl⟩
        refine ⟨ρ, ?_⟩
        change R.table ρ = flipYAt ε ((relabelY ε R).table ρ)
        rw [relabelY_table, flipYAt_involutive]
      · rintro ⟨ρ, hρ⟩
        refine ⟨ρ, ?_⟩
        rw [relabelY_table, hρ]
        exact flipYAt_involutive ε w
    rw [heq]
    exact hcl.preimage (flipYAtCLM ε).continuous
  rw [hcl_rel.closure_eq] at hcl_eq
  refine ⟨⟨ε, hcl_eq⟩, ?_⟩
  have hmem : ∀ ρ : P.states, nTableMatrix ((relabelY ε R).table ρ) ∈
      (quantum (Fin n → Fin 2)).states := fun ρ => by
    have hw : (relabelY ε R).table ρ ∈ nQubitTables n := hcl_eq ▸ ⟨ρ, rfl⟩
    rcases hw with ⟨M, hM, hMeq⟩
    rw [← hMeq, nTableMatrix_nMatrixTable hM.1.1]
    exact hM
  have hsurj : ∀ σ : (quantum (Fin n → Fin 2)).states,
      ∃ ρ : P.states, (relabelY ε R).table ρ = nMatrixTable σ.val := fun σ => by
    change nMatrixTable σ.val ∈ Set.range (relabelY ε R).table
    rw [hcl_eq]
    exact ⟨σ.val, σ.property, rfl⟩
  refine ⟨{
    toFun := fun ρ => ⟨nTableMatrix ((relabelY ε R).table ρ), hmem ρ⟩
    invFun := fun σ => (hsurj σ).choose
    left_inv := fun ρ => (relabelY ε R).table_injective (by
      have hc := (hsurj ⟨nTableMatrix ((relabelY ε R).table ρ), hmem ρ⟩).choose_spec
      simpa [nMatrixTable_nTableMatrix] using hc)
    right_inv := fun σ => Subtype.ext (by
      have hc := (hsurj σ).choose_spec
      simpa [hc] using nTableMatrix_nMatrixTable σ.property.1.1)
    map_mix := fun ρ₁ ρ₂ a b ha hb hab => Subtype.ext (by
      change nTableMatrix ((relabelY ε R).table (P.mix ρ₁ ρ₂ a b ha hb hab)) =
        a • nTableMatrix ((relabelY ε R).table ρ₁) + b • nTableMatrix ((relabelY ε R).table ρ₂)
      rw [(relabelY ε R).table_mix, nTableMatrix_add, nTableMatrix_smul, nTableMatrix_smul]
      rfl)
  }⟩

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
  obtain ⟨ε, hcl_eq⟩ := closure_ntable_eq_relabeled_nQubitTables R hTurns hPairs
  have hcl_rel : IsClosed (Set.range (relabelY ε R).table) := by
    have heq : Set.range (relabelY ε R).table = flipYAtCLM ε ⁻¹' Set.range R.table := by
      ext w
      constructor
      · rintro ⟨ρ, rfl⟩
        refine ⟨ρ, ?_⟩
        change R.table ρ = flipYAt ε ((relabelY ε R).table ρ)
        rw [relabelY_table, flipYAt_involutive]
      · rintro ⟨ρ, hρ⟩
        refine ⟨ρ, ?_⟩
        rw [relabelY_table, hρ]
        exact flipYAt_involutive ε w
    rw [heq]
    exact hcl.preimage (flipYAtCLM ε).continuous
  rw [hcl_rel.closure_eq] at hcl_eq
  have hmem : ∀ ρ : P.states, nTableMatrix ((relabelY ε R).table ρ) ∈
      (quantum (Fin n → Fin 2)).states := fun ρ => by
    have hw : (relabelY ε R).table ρ ∈ nQubitTables n := hcl_eq ▸ ⟨ρ, rfl⟩
    rcases hw with ⟨M, hM, hMeq⟩
    rw [← hMeq, nTableMatrix_nMatrixTable hM.1.1]
    exact hM
  have hsurj : ∀ σ : (quantum (Fin n → Fin 2)).states,
      ∃ ρ : P.states, (relabelY ε R).table ρ = nMatrixTable σ.val := fun σ => by
    change nMatrixTable σ.val ∈ Set.range (relabelY ε R).table
    rw [hcl_eq]
    exact ⟨σ.val, σ.property, rfl⟩
  let e : SameStates P (quantum (Fin n → Fin 2)) :=
    { toFun := fun ρ => ⟨nTableMatrix ((relabelY ε R).table ρ), hmem ρ⟩
      invFun := fun σ => (hsurj σ).choose
      left_inv := fun ρ => (relabelY ε R).table_injective (by
        have hc := (hsurj ⟨nTableMatrix ((relabelY ε R).table ρ), hmem ρ⟩).choose_spec
        simpa [nMatrixTable_nTableMatrix] using hc)
      right_inv := fun σ => Subtype.ext (by
        have hc := (hsurj σ).choose_spec
        simpa [hc] using nTableMatrix_nMatrixTable σ.property.1.1)
      map_mix := fun ρ₁ ρ₂ a b ha hb hab => Subtype.ext (by
        change nTableMatrix ((relabelY ε R).table (P.mix ρ₁ ρ₂ a b ha hb hab)) =
          a • nTableMatrix ((relabelY ε R).table ρ₁) + b • nTableMatrix ((relabelY ε R).table ρ₂)
        rw [(relabelY ε R).table_mix, nTableMatrix_add, nTableMatrix_smul, nTableMatrix_smul]
        rfl) }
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
    have hφm : (φ ρ).m = (e.toEquiv ρ).val := by
      have h := congrArg Subtype.val
        ((mStateEquivQuantumStatesOf (Fin n → Fin 2)).apply_symm_apply (e.toEquiv ρ))
      exact h
    rw [h1]
    change ((ψ q).val.mat * (e.toEquiv ρ).val).trace.re = ((φ ρ).m * (ψ q).val.mat).trace.re
    rw [hφm, Matrix.trace_mul_comm]
  · intro ωs x y
    have hφm : (φ (R.prod ωs)).m = nTableMatrix ((relabelY ε R).table (R.prod ωs)) := by
      have h := congrArg Subtype.val
        ((mStateEquivQuantumStatesOf (Fin n → Fin 2)).apply_symm_apply (e.toEquiv (R.prod ωs)))
      exact h
    rw [hφm]
    let ν : Fin n → (ball 3).states := fun i =>
      if ε i then reflectY.toEquiv (ωs i) else ωs i
    have htab_prod : (relabelY ε R).table (R.prod ωs) = tensN (fun i => stateRow (ν i)) := by
      rw [relabelY_table, R.table_prod]
      funext α
      simp only [flipYAt, tensN]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [ν]
      cases hε : ε i
      · simp
      · simp only [↓reduceIte, true_and]
        rcases hα : α i with _ | a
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
    rw [htab_prod, ← nMatrixTable_tensor_bloch ν, nTableMatrix_nMatrixTable hmat_herm]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmi : (mStateEquivQuantumStates.symm (ballIsQubit.toEquiv (ν i))).m = bloch (ν i) := by
      have h := congrArg Subtype.val
        (mStateEquivQuantumStates.apply_symm_apply (ballIsQubit.toEquiv (ν i)))
      exact h
    rw [hmi]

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

private theorem nQubitSystem_table_eq (n : ℕ) (ρ : (quantum (Fin n → Fin 2)).states) :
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
      have hc := congrFun (congrFun (choice_effect_sum (α i)) (x i)) (y i)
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

private theorem isClosed_quantum_states_n (n : ℕ) :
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
      refine ⟨⟨hH.eq, fun x => (Complex.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hpsd).2 x)).1⟩, htr⟩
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

private theorem isClosed_nQubitTables (n : ℕ) : IsClosed (nQubitTables n) := by
  have heq : nQubitTables n = nTableMatrix ⁻¹' (quantum (Fin n → Fin 2)).states := by
    ext w
    constructor
    · rintro ⟨M, hM, rfl⟩
      rw [Set.mem_preimage, nTableMatrix_nMatrixTable hM.1.1]
      exact hM
    · intro hw
      exact ⟨nTableMatrix w, hw, nMatrixTable_nTableMatrix w⟩
  rw [heq]
  have hsum : Continuous fun w : NTable n =>
      ∑ α : Fin n → Option (Fin 3), (w α : ℂ) • pauliProd α := by
    refine continuous_finsetSum _ fun α _ => ?_
    have hα : Continuous fun w : NTable n => w α := continuous_apply α
    exact (Complex.continuous_ofReal.comp hα).smul continuous_const
  have hcont : Continuous (nTableMatrix (n := n)) :=
    Continuous.const_smul hsum ((1 / (2 ^ n : ℝ) : ℝ) : ℂ)
  exact (isClosed_quantum_states_n n).preimage hcont

private theorem tensorMatrix_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun k => A k * B k) := by
  ext x z
  simp only [Matrix.mul_apply, tensorMatrix]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

private theorem tensorMatrix_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix A)ᴴ = tensorMatrix (fun k => (A k)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply, tensorMatrix, star_prod]

private theorem tensorMatrix_one (n : ℕ) :
    tensorMatrix (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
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

private theorem tensorMatrix_update_add {n : ℕ} (i : Fin n)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix (Function.update A i (X + Y)) =
      tensorMatrix (Function.update A i X) + tensorMatrix (Function.update A i Y) := by
  ext x y
  simp only [tensorMatrix, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update A i (X + Y) k (x k) (y k))
    (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => Function.update A i X k (x k) (y k))
    (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => Function.update A i Y k (x k) (y k))
    (Finset.mem_univ i)]
  have hrest : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
      ∏ k ∈ Finset.univ.erase i, Function.update A i Z k (x k) (y k) =
        ∏ k ∈ Finset.univ.erase i, A k (x k) (y k) := fun Z =>
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
  rw [Function.update_self, Function.update_self, Function.update_self, hrest, hrest, hrest,
    Matrix.add_apply, add_mul]

private theorem tensorMatrix_update_smul {n : ℕ} (i : Fin n)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix (Function.update A i (c • X)) =
      c • tensorMatrix (Function.update A i X) := by
  ext x y
  simp only [tensorMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update A i (c • X) k (x k) (y k))
    (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => Function.update A i X k (x k) (y k))
    (Finset.mem_univ i)]
  have hrest : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
      ∏ k ∈ Finset.univ.erase i, Function.update A i Z k (x k) (y k) =
        ∏ k ∈ Finset.univ.erase i, A k (x k) (y k) := fun Z =>
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
  rw [Function.update_self, Function.update_self, hrest, hrest, Matrix.smul_apply, smul_eq_mul,
    mul_assoc]

private theorem embedSingle_involution {n : ℕ} (i : Fin n)
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : IsInvolution H) :
    IsInvolution (tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i H)) where
  hermitian := by
    rw [tensorMatrix_conjTranspose]
    refine congrArg tensorMatrix (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk; simp [hH.hermitian]
    · simp [hk]
  square := by
    rw [tensorMatrix_mul, ← tensorMatrix_one n]
    refine congrArg tensorMatrix (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk; simp [hH.square]
    · simp [hk]

private theorem phase_embedSingle {n : ℕ} (i : Fin n) (H : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    phase (tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i H)) t =
      tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i (phase H t)) := by
  have h1 : (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      tensorMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i 1) := by
    rw [← tensorMatrix_one n]
    refine congrArg tensorMatrix (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  simp only [phase]
  rw [tensorMatrix_update_add, tensorMatrix_update_smul, tensorMatrix_update_smul, ← h1]

private def finPairSplitEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Fin n → Fin 2) ≃ (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2) where
  toFun f := ((f i, f j), fun k => f k.val)
  invFun p k := if hki : k = i then p.1.1 else if hkj : k = j then p.1.2 else p.2 ⟨k, hki, hkj⟩
  left_inv f := funext fun k => by
    dsimp only
    split_ifs with hki hkj
    · exact hki ▸ rfl
    · exact hkj ▸ rfl
    · rfl
  right_inv p := Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
    (funext fun k => by simp [k.property.1, k.property.2])

private def subprodPair {n : ℕ} (i j : Fin n) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2) ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2) ℂ :=
  fun x y => ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, A k.val (x k) (y k)

private def tensorPairMatrix {n : ℕ} (i j : Fin n)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => M (x i, x j) (y i, y j) *
    ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j), B k (x k) (y k)

private theorem submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun z => A (e x) z * B z (e y)

private theorem submatrix_trace_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun z => A z z

private theorem tensorPairMatrix_eq_submatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPairMatrix i j M B =
      (M ⊗ₖ subprodPair i j B).submatrix (finPairSplitEquiv hij) (finPairSplitEquiv hij) := by
  ext x y
  simp only [tensorPairMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    finPairSplitEquiv, Equiv.coe_fn_mk, subprodPair]
  congr 1
  exact Finset.prod_subtype (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j)
    (p := fun k : Fin n => k ≠ i ∧ k ≠ j) (fun k => by simp)
    (fun k => B k (x k) (y k))

private theorem tensorMatrix_eq_tensorPairMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix A = tensorPairMatrix i j (A i ⊗ₖ A j) A := by
  ext x y
  simp only [tensorMatrix, tensorPairMatrix, Matrix.kroneckerMap_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => A k (x k) (y k)) (Finset.mem_univ i)]
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => A k (x k) (y k)) hjmem, ← mul_assoc]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext k
  simp [Finset.mem_erase, and_comm]

private theorem embedPairMatrix_eq_submatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedPairMatrix i j V =
      (V ⊗ₖ (1 : Matrix ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2)
        ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2) ℂ)).submatrix
        (finPairSplitEquiv hij) (finPairSplitEquiv hij) := by
  ext x y
  simp only [embedPairMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    finPairSplitEquiv, Equiv.coe_fn_mk, Matrix.one_apply]
  have hiff : (∀ k : Fin n, k ≠ i → k ≠ j → x k = y k) ↔
      ((fun k : {k : Fin n // k ≠ i ∧ k ≠ j} => x k.val) =
        fun k : {k : Fin n // k ≠ i ∧ k ≠ j} => y k.val) := by
    constructor
    · intro h; funext k; exact h k.val k.property.1 k.property.2
    · intro h k hki hkj; exact congrFun h ⟨k, hki, hkj⟩
  by_cases h : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h')), mul_zero]

private theorem embedPairMatrix_phase {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t : ℝ) :
    phase (embedPairMatrix i j H) t = embedPairMatrix i j (phase H t) := by
  rw [embedPairMatrix_eq_submatrix hij, embedPairMatrix_eq_submatrix hij]
  ext x y
  simp only [phase, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hrest : (finPairSplitEquiv hij x).2 = (finPairSplitEquiv hij y).2
  · have hiff : x = y ↔ (finPairSplitEquiv hij x).1 = (finPairSplitEquiv hij y).1 := by
      rw [← (finPairSplitEquiv hij).injective.eq_iff, Prod.ext_iff]
      simp [hrest]
    simp [hrest, hiff]
  · have hxy : x ≠ y := fun h => hrest (h ▸ rfl)
    simp [hrest, hxy]

private theorem embedPairMatrix_conj_tensorMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    embedPairMatrix i j V * tensorMatrix A * (embedPairMatrix i j V)ᴴ =
      tensorPairMatrix i j (V * (A i ⊗ₖ A j) * Vᴴ) A := by
  rw [tensorMatrix_eq_tensorPairMatrix hij, embedPairMatrix_eq_submatrix hij,
    tensorPairMatrix_eq_submatrix hij, tensorPairMatrix_eq_submatrix hij,
    Matrix.conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

private theorem trace_tensorMatrix_mul_tensorPairMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (E : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix E * tensorPairMatrix i j M B).trace =
      ((E i ⊗ₖ E j) * M).trace *
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j), (E k * B k).trace := by
  rw [tensorMatrix_eq_tensorPairMatrix hij, tensorPairMatrix_eq_submatrix hij,
    tensorPairMatrix_eq_submatrix hij, submatrix_mul_equiv, submatrix_trace_equiv,
    ← mul_kronecker_mul, Matrix.trace_kronecker]
  congr 1
  have hmul : ∀ x z : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
      (subprodPair i j E * subprodPair i j B) x z =
        ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, (E k.val * B k.val) (x k) (z k) := fun x z => by
    simp only [Matrix.mul_apply, subprodPair]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  simp only [Matrix.trace, Matrix.diag_apply, hmul]
  rw [← Fintype.prod_sum (fun (k : {k : Fin n // k ≠ i ∧ k ≠ j}) (a : Fin 2) =>
    (E k.val * B k.val) a a)]
  exact (Finset.prod_subtype (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j)
    (p := fun k : Fin n => k ≠ i ∧ k ≠ j) (fun k => by simp)
    (fun k => ∑ a : Fin 2, (E k * B k) a a)).symm

private theorem trace_effect_bloch (q : Question (ball 3)) (ω : (ball 3).states) :
    ((ballIsQubit.symm.pull q).effect * bloch ω).trace = (q.yes ω : ℂ) := by
  have hnn := trace_mul_nonneg (ballIsQubit.symm.pull q).effect_isEffect.1
    (bloch_mem (ball_norm_le ω)).1
  have him := (Complex.nonneg_iff.1 hnn).2
  have hy := (ballIsQubit.symm.pull q).yes_eq_trace (ballIsQubit.toEquiv ω)
  have hy2 : (ballIsQubit.symm.pull q).yes (ballIsQubit.toEquiv ω) = q.yes ω :=
    congrArg q.yes (ballIsQubit.toEquiv.symm_apply_apply ω)
  rw [hy2] at hy
  exact Complex.ext hy.symm him.symm

private theorem effect_axisQuestion (k : Fin 3) :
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

private theorem effect_always_ball :
    (ballIsQubit.symm.pull (Question.always (ball 3))).effect = 1 := by
  have h : ballIsQubit.symm.pull (Question.always (ball 3)) =
      Question.always (quantum (Fin 2)) := Question.ext (funext fun _ => rfl)
  rw [h, effect_always]

theorem nQubitSystem_witness (n : ℕ) :
    (∀ i : Fin n, (nQubitSystem n).TurnsPart i) ∧
      (∀ i j : Fin n, i ≠ j → (nQubitSystem n).PairInteracts i j) ∧
      IsClosed (Set.range (nQubitSystem n).table) ∧
      Set.range (nQubitSystem n).table = nQubitTables n := by
  have hrange : Set.range (nQubitSystem n).table = nQubitTables n := by
    ext w
    simp only [Set.mem_range, nQubitTables, Set.mem_image, nQubitSystem_table_eq]
    exact ⟨fun ⟨ρ, h⟩ => ⟨ρ.val, ρ.property, h⟩, fun ⟨M, hM, h⟩ => ⟨⟨M, hM⟩, h⟩⟩
  have hcl : IsClosed (Set.range (nQubitSystem n).table) := hrange ▸ isClosed_nQubitTables n
  have hTurns : ∀ i : Fin n, (nQubitSystem n).TurnsPart i := fun i ω ω' hω hω' => by
    obtain ⟨H, hH, hflow⟩ := exists_phase (ballIsQubit.pure hω) (ballIsQubit.pure hω')
    let φ : Motion (ball 3) := ballIsQubit.symm.move (phaseMotion hH)
    let Φ : Motion (quantum (Fin n → Fin 2)) := phaseMotion (embedSingle_involution i hH)
    refine ⟨φ, Φ, Real.pi / 2, ?_, fun t ρ qs => ?_⟩
    · change ballIsQubit.toEquiv.symm ((phaseMotion hH).flow (Real.pi / 2)
        (ballIsQubit.toEquiv ω)) = ω'
      rw [hflow, Equiv.symm_apply_apply]
    · simp only [nQubitSystem, effectQuestion, Φ, phaseMotion]
      rw [phase_embedSingle i H t, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, tensorMatrix_conjTranspose, tensorMatrix_mul,
        tensorMatrix_mul]
      refine congrArg (fun M => (M * (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace.re) ?_
      refine congrArg tensorMatrix (funext fun k => ?_)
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
  have hPairs : ∀ i j : Fin n, i ≠ j → (nQubitSystem n).PairInteracts i j := fun i j hij => by
    let H := embedPairMatrix i j controlledPhase
    have hH : IsInvolution H := embedPairMatrix_involution hij controlledPhase_involution
    let Φ : Motion (quantum (Fin n → Fin 2)) := phaseMotion hH
    let x0 : (ball 3).states := ⟨axis 0, mem_closedBall_zero_iff.2 (by simp)⟩
    let ωs : Fin n → (ball 3).states := fun _ => x0
    have hflow_mat : ∀ (s : ℝ) (νs : Fin n → (ball 3).states),
        (Φ.flow s ((nQubitSystem n).prod νs) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
          tensorPairMatrix i j (phase controlledPhase s *
            (bloch (νs i) ⊗ₖ bloch (νs j)) * (phase controlledPhase s)ᴴ)
            (fun k => bloch (νs k)) := fun s νs => by
      change phase (embedPairMatrix i j controlledPhase) s *
        tensorMatrix (fun k => bloch (νs k)) *
        (phase (embedPairMatrix i j controlledPhase) s)ᴴ = _
      rw [embedPairMatrix_phase hij controlledPhase s, embedPairMatrix_conj_tensorMatrix hij]
    have hmoves : (nQubitSystem n).MovesOnlyPair i j Φ := fun s νs qs => by
      change ((tensorMatrix fun k => (ballIsQubit.symm.pull (qs k)).effect) *
          (Φ.flow s ((nQubitSystem n).prod νs) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace.re =
        ((tensorMatrix fun k =>
            (ballIsQubit.symm.pull (if k = i ∨ k = j then qs k else Question.always (ball 3))).effect) *
          (Φ.flow s ((nQubitSystem n).prod νs) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace.re *
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j), (qs k).yes (νs k)
      rw [hflow_mat s νs, trace_tensorMatrix_mul_tensorPairMatrix hij,
        trace_tensorMatrix_mul_tensorPairMatrix hij]
      have hmask_ij :
          ((ballIsQubit.symm.pull (if i = i ∨ i = j then qs i else Question.always (ball 3))).effect ⊗ₖ
            (ballIsQubit.symm.pull (if j = i ∨ j = j then qs j else Question.always (ball 3))).effect) =
          ((ballIsQubit.symm.pull (qs i)).effect ⊗ₖ (ballIsQubit.symm.pull (qs j)).effect) := by
        simp
      have hmask_rest :
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j),
            ((ballIsQubit.symm.pull (if k = i ∨ k = j then qs k else Question.always (ball 3))).effect *
              bloch (νs k)).trace = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkne := (Finset.mem_filter.1 hk).2
        have hor : ¬(k = i ∨ k = j) := fun h => h.elim hkne.1 hkne.2
        rw [ite_eq_right hor, effect_always_ball, Matrix.one_mul]
        exact (bloch_mem (ball_norm_le (νs k))).2
      have hprod_rest :
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j),
            ((ballIsQubit.symm.pull (qs k)).effect * bloch (νs k)).trace =
          ((∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j), (qs k).yes (νs k) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun k _ => trace_effect_bloch (qs k) (νs k)
      rw [hmask_ij, hmask_rest, mul_one, hprod_rest, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    refine ⟨Φ, Real.pi / 2, ωs, hmoves, fun hunc => ?_⟩
    have hq := hunc (axisQuestion 2) (axisQuestion 0)
    have heval : ∀ (q r : Question (ball 3)),
        ((nQubitSystem n).pairJoint i j q r).yes (Φ.flow (Real.pi / 2) ((nQubitSystem n).prod ωs)) =
          (((ballIsQubit.symm.pull q).effect ⊗ₖ (ballIsQubit.symm.pull r).effect) *
            (controlledPhase * (bloch (axis 0) ⊗ₖ bloch (axis 0)) * controlledPhase)).trace.re := by
      intro q r
      change ((tensorMatrix fun k =>
            (ballIsQubit.symm.pull
              (if k = i then q else if k = j then r else Question.always (ball 3))).effect) *
          (Φ.flow (Real.pi / 2) ((nQubitSystem n).prod ωs) :
            Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace.re = _
      rw [hflow_mat (Real.pi / 2) ωs, trace_tensorMatrix_mul_tensorPairMatrix hij]
      have hphase : phase controlledPhase (Real.pi / 2) *
            (bloch (ωs i) ⊗ₖ bloch (ωs j)) * (phase controlledPhase (Real.pi / 2))ᴴ =
          controlledPhase * (bloch (axis 0) ⊗ₖ bloch (axis 0)) * controlledPhase := by
        simp only [phase_quarter, conjTranspose_smul, controlledPhase_involution.hermitian,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp [ωs, x0]
      have hrest : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j),
          ((ballIsQubit.symm.pull (if k = i then q else if k = j then r else Question.always (ball 3))).effect *
            bloch (ωs k)).trace = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkne := (Finset.mem_filter.1 hk).2
        rw [ite_eq_right hkne.1, ite_eq_right hkne.2, effect_always_ball, Matrix.one_mul]
        exact (bloch_mem (ball_norm_le (ωs k))).2
      simp only [ite_true, hij.symm, ite_false]
      rw [hphase, hrest, mul_one]
    rw [heval, heval, heval, effect_axisQuestion 2, effect_axisQuestion 0, effect_always_ball] at hq
    simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bloch,
      kroneckerMap_apply, diagonal_apply, Matrix.one_apply, controlledPhase] at hq
    norm_num at hq
  exact ⟨hTurns, hPairs, hcl, hrange⟩

theorem ghz3_witness_entangled :
    (nQubitSystem 3).table (mStateEquivQuantumStatesOf (Fin 3 → Fin 2) ghz3State) ∈
      Set.range (nQubitSystem 3).table ∧
    (nQubitSystem 3).table (mStateEquivQuantumStatesOf (Fin 3 → Fin 2) ghz3State) ∉
      (nSeparable 3).states := by
  refine ⟨⟨mStateEquivQuantumStatesOf (Fin 3 → Fin 2) ghz3State, rfl⟩, fun hmem => ?_⟩
  let z0 : Fin 3 → Fin 2 := fun _ => 0
  let z1 : Fin 3 → Fin 2 := fun _ => 1
  let L : NTable 3 →ₗ[ℝ] ℝ :=
    { toFun := fun w => (nTableMatrix w z0 z1).re
      map_add' := fun w₁ w₂ => by rw [nTableMatrix_add]; rfl
      map_smul' := fun c w => by
        rw [nTableMatrix_smul, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl }
  have hbound : ∀ w ∈ (nSeparable 3).states, L w ≤ 1 / 8 := fun w hw => by
    refine nSeparable_induction (p := fun u => L u ≤ 1 / 8)
      (convex_halfSpace_le L.isLinear (1 / 8)) (fun ωs => ?_) ⟨w, hw⟩
    have hmat_herm : Matrix.IsHermitian
        (fun x y : Fin 3 → Fin 2 => ∏ i : Fin 3, bloch (ωs i) (x i) (y i)) :=
      (posSemidef_tensorMatrix fun i => (bloch_mem (ball_norm_le (ωs i))).1).1
    have htm : nTableMatrix (tensN fun i => stateRow (ωs i)) =
        fun x y => ∏ i : Fin 3, bloch (ωs i) (x i) (y i) := by
      rw [← nMatrixTable_tensor_bloch ωs, nTableMatrix_nMatrixTable hmat_herm]
    have hnorm_half : ∀ ω : (ball 3).states, ‖bloch ω 0 1‖ ≤ 1 / 2 := fun ω => by
      have hsq : ‖bloch ω 0 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have hns : Complex.normSq (bloch ω 0 1) =
            ((ω : E 3) 0 ^ 2 + (ω : E 3) 1 ^ 2) / 4 := by
          simp only [bloch, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
            Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.mul_im, Complex.I_re, Complex.I_im]
          ring
        have hn3 := norm_sq_three (ω : E 3)
        have hle : ‖(ω : E 3)‖ ^ 2 ≤ 1 := by
          nlinarith [ball_norm_le ω, norm_nonneg (ω : E 3)]
        rw [hns]
        nlinarith [sq_nonneg ((ω : E 3) 2)]
      nlinarith [norm_nonneg (bloch ω 0 1)]
    change (nTableMatrix (tensN fun i => stateRow (ωs i)) z0 z1).re ≤ 1 / 8
    rw [htm]
    have h1 : (∏ i : Fin 3, bloch (ωs i) (z0 i) (z1 i)).re ≤
        ‖∏ i : Fin 3, bloch (ωs i) (z0 i) (z1 i)‖ := Complex.re_le_norm _
    have h2 : ‖∏ i : Fin 3, bloch (ωs i) (z0 i) (z1 i)‖ =
        ∏ i : Fin 3, ‖bloch (ωs i) 0 1‖ := norm_prod _ _
    have h3 : ∏ i : Fin 3, ‖bloch (ωs i) 0 1‖ ≤ 1 / 8 := by
      rw [Fin.prod_univ_three]
      have ha0 := hnorm_half (ωs 0)
      have ha1 := hnorm_half (ωs 1)
      have ha2 := hnorm_half (ωs 2)
      have hb0 := norm_nonneg (bloch (ωs 0) 0 1)
      have hb1 := norm_nonneg (bloch (ωs 1) 0 1)
      have hb2 := norm_nonneg (bloch (ωs 2) 0 1)
      have h01 : ‖bloch (ωs 0) 0 1‖ * ‖bloch (ωs 1) 0 1‖ ≤ 1 / 4 := by nlinarith
      nlinarith [mul_nonneg hb0 hb1]
    linarith
  have hghz_le := hbound _ hmem
  have hghz_val : L ((nQubitSystem 3).table
      (mStateEquivQuantumStatesOf (Fin 3 → Fin 2) ghz3State)) = 1 / 2 := by
    rw [nQubitSystem_table_eq]
    change (nTableMatrix (nMatrixTable ghz3State.m) z0 z1).re = 1 / 2
    rw [nTableMatrix_nMatrixTable ghz3State.Hermitian]
    change (Matrix.vecMulVec ghz3Ket.vec (star ghz3Ket.vec) z0 z1).re = 1 / 2
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, ghz3Ket, z0, z1, true_or, or_true, ite_true,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  linarith

private theorem ReadByNParts.TurnsPart.parts {n : ℕ} {V V' U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {S' : StateSpace V'} {P : StateSpace U}
    {R : ReadByNParts n S P} {i : Fin n} (h : R.TurnsPart i) (e : Fin n → SameStates S S') :
    (R.parts e).TurnsPart i := by
  intro ω ω' hω hω'
  obtain ⟨φ, Φ, t, h1, h2⟩ := h _ _ ((e i).symm.pure hω) ((e i).symm.pure hω')
  refine ⟨(e i).move φ, Φ, t, ?_, fun t ρ qs => ?_⟩
  · change φ.flow t ((e i).toEquiv.symm ω) = (e i).toEquiv.symm ω' at h1
    change (e i).toEquiv (φ.flow t ((e i).toEquiv.symm ω)) = ω'
    rw [h1, Equiv.apply_symm_apply]
  · refine (h2 t ρ fun k => (e k).pull (qs k)).trans ?_
    change (R.joint (Function.update (fun k => (e k).pull (qs k)) i
        (φ.pull t ((e i).pull (qs i))))).yes ρ =
      (R.joint (fun k => (e k).pull (Function.update qs i (((e i).move φ).pull t (qs i)) k))).yes ρ
    congr 2
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      ext τ
      simp [SameStates.pull, Motion.pull, SameStates.move]
    · simp [hk]

private theorem ReadByNParts.PairInteracts.parts {n : ℕ} {V V' U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {S' : StateSpace V'} {P : StateSpace U}
    {R : ReadByNParts n S P} {i j : Fin n} (h : R.PairInteracts i j)
    (e : Fin n → SameStates S S') :
    (R.parts e).PairInteracts i j := by
  obtain ⟨Φ, t, ωs, hmoves, hnot⟩ := h
  refine ⟨Φ, t, fun k => (e k).toEquiv (ωs k), ?_, ?_⟩
  · intro s νs qs
    have hpull_alw : ∀ k, (e k).pull (Question.always S') = Question.always S := fun k =>
      Question.ext (funext fun _ => rfl)
    have hprod_eq : (R.parts e).prod νs = R.prod (fun k => (e k).toEquiv.symm (νs k)) := rfl
    rw [hprod_eq]
    change (R.joint (fun k => (e k).pull (qs k))).yes
        (Φ.flow s (R.prod fun k => (e k).toEquiv.symm (νs k))) =
      (R.joint (fun k => (e k).pull (if k = i ∨ k = j then qs k else Question.always S'))).yes
        (Φ.flow s (R.prod fun k => (e k).toEquiv.symm (νs k))) *
      ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), (qs k).yes (νs k)
    rw [hmoves s (fun k => (e k).toEquiv.symm (νs k)) (fun k => (e k).pull (qs k))]
    congr 1
    · congr 2
      funext k
      split_ifs
      · rfl
      · exact (hpull_alw k).symm
    · refine Finset.prod_congr rfl fun k _ => ?_
      change (qs k).yes ((e k).toEquiv ((e k).toEquiv.symm (νs k))) = (qs k).yes (νs k)
      rw [Equiv.apply_symm_apply]
  · intro hunc
    apply hnot
    intro q r
    have h1 := hunc ((e i).symm.pull q) ((e j).symm.pull r)
    have hpull_alw : ∀ k, (e k).pull (Question.always S') = Question.always S := fun k =>
      Question.ext (funext fun _ => rfl)
    have hback : ∀ k (q' : Question S), (e k).pull ((e k).symm.pull q') = q' := fun k q' =>
      Question.ext (funext fun ω => congrArg q'.yes ((e k).toEquiv.symm_apply_apply ω))
    have hprod_eq : (R.parts e).prod (fun k => (e k).toEquiv (ωs k)) = R.prod ωs := by
      change R.prod (fun k => (e k).toEquiv.symm ((e k).toEquiv (ωs k))) = R.prod ωs
      congr 1
      funext k
      exact (e k).toEquiv.symm_apply_apply (ωs k)
    have hpj : ∀ (q' r' : Question S),
        ((R.parts e).pairJoint i j ((e i).symm.pull q') ((e j).symm.pull r')).yes
          (Φ.flow t ((R.parts e).prod fun k => (e k).toEquiv (ωs k))) =
        (R.pairJoint i j q' r').yes (Φ.flow t (R.prod ωs)) := fun q' r' => by
      rw [hprod_eq]
      change (R.joint (fun k => (e k).pull (if k = i then (e i).symm.pull q'
          else if k = j then (e j).symm.pull r' else Question.always S'))).yes _ = _
      congr 2
      funext k
      split_ifs with hki hkj
      · subst hki; exact hback k q'
      · subst hkj; exact hback k r'
      · exact hpull_alw k
    have halw_i : Question.always S' = (e i).symm.pull (Question.always S) :=
      Question.ext (funext fun _ => rfl)
    have halw_j : Question.always S' = (e j).symm.pull (Question.always S) :=
      Question.ext (funext fun _ => rfl)
    rw [hpj q r] at h1
    conv_rhs at h1 =>
      arg 1
      rw [halw_j, hpj q (Question.always S)]
    conv_rhs at h1 =>
      arg 2
      rw [halw_i, hpj (Question.always S) r]
    exact h1

private theorem dotProduct_single_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a b : ι) :
    star (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ)) ⬝ᵥ
      M *ᵥ (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ)) =
      M a a + M a b + M b a + M b b := by
  simp only [dotProduct, mulVec, Pi.star_apply, Pi.add_apply, star_add, Pi.single_apply,
    star_ite, star_one, star_zero, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem relabeledThreeQubit_witness :
    (∀ i : Fin 3, relabeledThreeQubitSystem.TurnsPart i) ∧
      (∀ i j : Fin 3, i ≠ j → relabeledThreeQubitSystem.PairInteracts i j) ∧
      IsClosed (Set.range relabeledThreeQubitSystem.table) ∧
      Set.range relabeledThreeQubitSystem.table ≠ nQubitTables 3 := by
  have hw := nQubitSystem_witness 3
  let ε : Fin 3 → Bool := ![false, true, false]
  have hrange : Set.range relabeledThreeQubitSystem.table =
      flipYAtCLM ε ⁻¹' nQubitTables 3 := by
    ext w
    constructor
    · rintro ⟨ρ, rfl⟩
      change flipYAt ε (relabeledThreeQubitSystem.table ρ) ∈ nQubitTables 3
      rw [relabeledThreeQubitSystem, relabelY_table, flipYAt_involutive, ← hw.2.2.2]
      exact ⟨ρ, rfl⟩
    · intro hmem
      have hmem' : flipYAt ε w ∈ Set.range (nQubitSystem 3).table := hw.2.2.2.symm ▸ hmem
      rcases hmem' with ⟨ρ, hρ⟩
      refine ⟨ρ, ?_⟩
      rw [relabeledThreeQubitSystem, relabelY_table, hρ, flipYAt_involutive]
  have hcl : IsClosed (Set.range relabeledThreeQubitSystem.table) := by
    rw [hrange]
    exact (isClosed_nQubitTables 3).preimage (flipYAtCLM ε).continuous
  have hne : Set.range relabeledThreeQubitSystem.table ≠ nQubitTables 3 := by
    intro heq
    let a01 : Fin 3 → Fin 2 := ![0, 1, 0]
    let a10 : Fin 3 → Fin 2 := ![1, 0, 0]
    have ha_ne : a01 ≠ a10 := by
      intro h; have := congrFun h 0; simp [a01, a10] at this
    let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    let ψ : (Fin 3 → Fin 2) → ℂ := fun x => if x = a01 then c else if x = a10 then -c else 0
    let ρ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := Matrix.vecMulVec ψ (star ψ)
    have hc2 : c * star c = ((1 / 2 : ℝ) : ℂ) := by
      simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hρ : ρ ∈ (quantum (Fin 3 → Fin 2)).states := by
      refine ⟨Matrix.PosSemidef.outer_self_conj ψ, ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, ρ, Matrix.vecMulVec_apply, Pi.star_apply]
      have hterm : ∀ x : Fin 3 → Fin 2, ψ x * star (ψ x) =
          (if x = a01 then ((1 / 2 : ℝ) : ℂ) else 0) +
            (if x = a10 then ((1 / 2 : ℝ) : ℂ) else 0) := fun x => by
        by_cases h1 : x = a01
        · subst h1
          simp only [ψ, ha_ne, ite_true, ite_false, add_zero]
          exact hc2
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
    have hw_mem : relabeledThreeQubitSystem.table ⟨ρ, hρ⟩ ∈ nQubitTables 3 := by
      rw [← heq]
      exact ⟨⟨ρ, hρ⟩, rfl⟩
    have hpt_eq : relabeledThreeQubitSystem.table ⟨ρ, hρ⟩ =
        nMatrixTable (partialTransposeAt ε ρ) := by
      rw [relabeledThreeQubitSystem, relabelY_table, nQubitSystem_table_eq,
        ← nMatrixTable_partialTransposeAt ε ρ]
    rw [hpt_eq] at hw_mem
    rcases hw_mem with ⟨M, hM, hMeq⟩
    have hpt_eq_M : partialTransposeAt ε ρ = M := by
      have h := congrArg nTableMatrix hMeq
      rw [nTableMatrix_nMatrixTable hM.1.1,
        nTableMatrix_nMatrixTable (partialTransposeAt_isHermitian ε hρ.1.1)] at h
      exact h.symm
    have hpsd : (partialTransposeAt ε ρ).PosSemidef := hpt_eq_M ▸ hM.1
    let e00 : Fin 3 → Fin 2 := ![0, 0, 0]
    let e11 : Fin 3 → Fin 2 := ![1, 1, 0]
    let φ : (Fin 3 → Fin 2) → ℂ := Pi.single e00 1 + Pi.single e11 1
    have hnn := (posSemidef_iff_dotProduct_mulVec.1 hpsd).2 φ
    have hval : star φ ⬝ᵥ partialTransposeAt ε ρ *ᵥ φ = -1 := by
      rw [dotProduct_single_add_single]
      have h1 : (fun i : Fin 3 => if ε i then e00 i else e00 i) = e00 := by
        funext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 3 => if ε i then e11 i else e00 i) = a01 := by
        funext i; fin_cases i <;> rfl
      have h3 : (fun i : Fin 3 => if ε i then e00 i else e11 i) = a10 := by
        funext i; fin_cases i <;> rfl
      have h4 : (fun i : Fin 3 => if ε i then e11 i else e11 i) = e11 := by
        funext i; fin_cases i <;> rfl
      have he00_1 : e00 ≠ a01 := fun h => by have := congrFun h 1; simp [e00, a01] at this
      have he00_2 : e00 ≠ a10 := fun h => by have := congrFun h 0; simp [e00, a10] at this
      have he11_1 : e11 ≠ a01 := fun h => by have := congrFun h 0; simp [e11, a01] at this
      have he11_2 : e11 ≠ a10 := fun h => by have := congrFun h 1; simp [e11, a10] at this
      simp only [partialTransposeAt, h1, h2, h3, h4, ρ, Matrix.vecMulVec_apply, Pi.star_apply,
        ψ, he00_1, he00_2, he11_1, he11_2, ha_ne, ha_ne.symm, ite_true, ite_false, star_neg,
        mul_neg, neg_mul, hc2]
      push_cast
      norm_num
    rw [hval] at hnn
    have hre := (Complex.nonneg_iff.1 hnn).1
    norm_num at hre
  exact ⟨fun i => (hw.1 i).parts _, fun i j hij => (hw.2.1 i j hij).parts _, hcl, hne⟩

theorem oddTriangleBadMatrix_negative_chance :
    evN (fun _ => one + hat (axis 2)) (nMatrixTable oddTriangleBadMatrix) = -4 := by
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
  have hres := oddTriangleBad_eval ρ0 U1 U2 U3 U4 (fun _ _ => rfl) rfl rfl rfl rfl
  have hdef : oddTriangleBadMatrix =
      partialTransposeAt ![false, false, true]
        (U4 * partialTransposeAt ![false, false, true]
          (U3 * (U2 * (U1 * ρ0 * U1ᴴ) * U2ᴴ) * U3ᴴ) * U4ᴴ) := by
    dsimp only [oddTriangleBadMatrix, ρ0, U1, U2, swapMat, U3, U4]
  rw [hdef, hres]

private theorem nSeparableSystem_table_eq {n : ℕ} (ρ : (nSeparable n).states) :
    (nSeparableSystem n).table ρ = (ρ : NTable n) := by
  funext α
  simp only [ReadByNParts.table, nSeparableSystem, nSeparableJoint, evN_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ β : Fin n → Option (Fin 3),
      ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) *
        ((∏ i : Fin n, rowOf (choiceQ (α i) (b i)) (β i)) * (ρ : NTable n) β) =
      if β = α then (ρ : NTable n) α else 0 := fun β => by
    have h1 : ∀ b : Fin n → Bool,
        (∏ i : Fin n, choiceCoeff (α i) (b i)) *
          ((∏ i : Fin n, rowOf (choiceQ (α i) (b i)) (β i)) * (ρ : NTable n) β) =
        (∏ i : Fin n, choiceCoeff (α i) (b i) * rowOf (choiceQ (α i) (b i)) (β i)) *
          (ρ : NTable n) β :=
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

private theorem nSeparable_eq {n : ℕ} {f g : NTable n →ₗ[ℝ] ℝ}
    (h : ∀ ωs : Fin n → (ball 3).states,
      f (tensN fun i => stateRow (ωs i)) = g (tensN fun i => stateRow (ωs i)))
    (ρ : (nSeparable n).states) :
    f (ρ : NTable n) = g (ρ : NTable n) :=
  nSeparable_induction (p := fun w => f w = g w) (LinearMap.eqLocus f g).convex h ρ

private noncomputable def turnCoord {n : ℕ} (i : Fin n) (L : E 3 →ₗ[ℝ] E 3) :
    NTable n →ₗ[ℝ] NTable n where
  toFun w α := turnRow L (fun o => w (Function.update α i o)) (α i)
  map_add' w₁ w₂ := funext fun α => by
    have h : (fun o => (w₁ + w₂) (Function.update α i o)) =
        (fun o => w₁ (Function.update α i o)) + (fun o => w₂ (Function.update α i o)) := rfl
    rw [h, map_add]
    rfl
  map_smul' c w := funext fun α => by
    have h : (fun o => (c • w) (Function.update α i o)) =
        c • (fun o => w (Function.update α i o)) := rfl
    rw [h, map_smul]
    rfl

private theorem turnCoord_tensN {n : ℕ} (i : Fin n) (L : E 3 →ₗ[ℝ] E 3)
    (ζ : Fin n → Row (Fin 3)) :
    turnCoord i L (tensN ζ) = tensN (Function.update ζ i (turnRow L (ζ i))) := by
  funext α
  change turnRow L (fun o => tensN ζ (Function.update α i o)) (α i) =
    ∏ k : Fin n, Function.update ζ i (turnRow L (ζ i)) k (α k)
  let c : ℝ := ∏ k ∈ Finset.univ.erase i, ζ k (α k)
  have hrow : (fun o => tensN ζ (Function.update α i o)) = c • ζ i := funext fun o => by
    simp only [tensN, Pi.smul_apply, smul_eq_mul, c]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ζ k (Function.update α i o k))
      (Finset.mem_univ i), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
    · simp
  rw [hrow, map_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ
      (fun k => Function.update ζ i (turnRow L (ζ i)) k (α k)) (Finset.mem_univ i),
    Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]

private theorem turnCoord_id {n : ℕ} (i : Fin n) (w : NTable n) :
    turnCoord i LinearMap.id w = w := by
  funext α
  change turnRow LinearMap.id (fun o => w (Function.update α i o)) (α i) = w α
  rw [turnRow_id, Function.update_eq_self]

private theorem turnCoord_comp {n : ℕ} (i : Fin n) (L M : E 3 →ₗ[ℝ] E 3) (w : NTable n) :
    turnCoord i L (turnCoord i M w) = turnCoord i (L ∘ₗ M) w := by
  funext α
  change turnRow L (fun o => turnRow M (fun o' => w (Function.update (Function.update α i o) i o'))
      (Function.update α i o i)) (α i) =
    turnRow (L ∘ₗ M) (fun o => w (Function.update α i o)) (α i)
  have hinner : (fun o => turnRow M (fun o' => w (Function.update (Function.update α i o) i o'))
      (Function.update α i o i)) = turnRow M (fun o' => w (Function.update α i o')) := funext fun o => by
    simp only [Function.update_idem, Function.update_self]
  rw [hinner, turnRow_comp]

private theorem mapsTo_nSeparable {n : ℕ} (M : NTable n →ₗ[ℝ] NTable n)
    (h : ∀ ωs : Fin n → (ball 3).states,
      M (tensN fun k => stateRow (ωs k)) ∈ (nSeparable n).states) :
    ∀ w ∈ (nSeparable n).states, M w ∈ (nSeparable n).states := fun w hw =>
  nSeparable_induction (p := fun u => M u ∈ (nSeparable n).states)
    ((nSeparable n).convex.linear_preimage M) h ⟨w, hw⟩

private noncomputable def nSeparableRotation {n : ℕ} (i : Fin n) {e f : E 3}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) : Motion (nSeparable n) :=
  linearMotion (fun t => turnCoord i (rotate e f t))
    (fun t => mapsTo_nSeparable _ fun ωs => by
      rw [turnCoord_tensN, turnRow_rotate he hf hef]
      refine subset_convexHull ℝ _
        ⟨Function.update ωs i ((ballRotation he hf hef).flow t (ωs i)), ?_⟩
      congr 1
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk])
    (fun w => by rw [rotate_zero_eq, turnCoord_id])
    (fun s t w => by rw [rotate_add_eq he hf hef, turnCoord_comp])
    (fun w => continuous_pi fun α =>
      (continuous_apply (α i)).comp (continuous_turnRow fun o => w (Function.update α i o)))

private theorem movesPart_nSeparableRotation {n : ℕ} (i : Fin n) {e f : E 3}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) :
    (nSeparableSystem n).MovesPart i (ballRotation he hf hef)
      (nSeparableRotation i he hf hef) := by
  intro t ρ qs
  refine nSeparable_eq
    (f := (evN fun k => rowOf (qs k)).toLinearMap ∘ₗ turnCoord i (rotate e f t))
    (g := (evN fun k => rowOf (Function.update qs i ((ballRotation he hf hef).pull t (qs i)) k)).toLinearMap)
    (fun ωs => ?_) ρ
  change evN (fun k => rowOf (qs k)) (turnCoord i (rotate e f t) (tensN fun k => stateRow (ωs k))) =
    evN (fun k => rowOf (Function.update qs i ((ballRotation he hf hef).pull t (qs i)) k))
      (tensN fun k => stateRow (ωs k))
  rw [turnCoord_tensN, evN_tensN, evN_tensN]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    rw [turnRow_rotate he hf hef, ← rowOf_spec, ← rowOf_spec]
    rfl
  · simp [hk]

private def pairIdx {n : ℕ} (i j : Fin n) (a : Fin 3) : Fin n → Option (Fin 3) :=
  Function.update (Function.update (fun _ => none) i (some a)) j (some a)

private noncomputable def corrFunc {n : ℕ} (i j : Fin n) (s : Bool) : NTable n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (pairIdx i j 0) : NTable n →L[ℝ] ℝ) +
    (if s then (-1 : ℝ) else 1) •
      (ContinuousLinearMap.proj (pairIdx i j 1) : NTable n →L[ℝ] ℝ) +
    (ContinuousLinearMap.proj (pairIdx i j 2) : NTable n →L[ℝ] ℝ)

private theorem corrFunc_apply {n : ℕ} (i j : Fin n) (s : Bool) (w : NTable n) :
    corrFunc i j s w =
      w (pairIdx i j 0) + (if s then -1 else 1) * w (pairIdx i j 1) + w (pairIdx i j 2) := by
  cases s <;> simp [corrFunc]

private theorem corrFunc_ge_neg_one_of_mem_closure {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (s : Bool) {w : NTable n} (hw : w ∈ closure (Set.range (nSeparableSystem n).table)) :
    -1 ≤ corrFunc i j s w := by
  have hcl : IsClosed {u : NTable n | -1 ≤ corrFunc i j s u} :=
    isClosed_le continuous_const (corrFunc i j s).continuous
  have hsub : Set.range (nSeparableSystem n).table ⊆ {u : NTable n | -1 ≤ corrFunc i j s u} := by
    rintro _ ⟨ρ, rfl⟩
    rw [nSeparableSystem_table_eq]
    refine nSeparable_induction (p := fun u => -1 ≤ corrFunc i j s u)
      (convex_halfSpace_ge (corrFunc i j s).toLinearMap.isLinear (-1)) (fun ωs => ?_) ρ
    have hcoord : ∀ a : Fin 3,
        tensN (fun k => stateRow (ωs k)) (pairIdx i j a) =
          (ωs i : E 3) a * (ωs j : E 3) a := fun a => by
      simp only [tensN]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => stateRow (ωs k) (pairIdx i j a k))
        (Finset.mem_univ i)]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k => stateRow (ωs k) (pairIdx i j a k)) hjmem, ← mul_assoc]
      have hi_val : stateRow (ωs i) (pairIdx i j a i) = (ωs i : E 3) a := by
        simp [pairIdx, hij, stateRow, one, hat]
      have hj_val : stateRow (ωs j) (pairIdx i j a j) = (ωs j : E 3) a := by
        simp [pairIdx, stateRow, one, hat]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, stateRow (ωs k) (pairIdx i j a k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [pairIdx, hki, hkj, stateRow, one, hat]
      rw [hi_val, hj_val, hrest, mul_one]
    rw [corrFunc_apply, hcoord 0, hcoord 1, hcoord 2]
    let v : E 3 := if s then reflectYVec (ωs j) else (ωs j : E 3)
    have hv_norm : ‖v‖ ≤ 1 := by
      cases s
      · exact ball_norm_le (ωs j)
      · dsimp only [v]
        simp only [ite_true]
        have hsq : ‖reflectYVec (ωs j)‖ ^ 2 = ‖(ωs j : E 3)‖ ^ 2 := by
          rw [norm_sq_three, norm_sq_three]
          simp [reflectYVec]
        have hneq : ‖reflectYVec (ωs j)‖ = ‖(ωs j : E 3)‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
        rw [hneq]
        exact ball_norm_le (ωs j)
    have hinner : (ωs i : E 3) 0 * (ωs j : E 3) 0 +
        (if s then -1 else 1) * ((ωs i : E 3) 1 * (ωs j : E 3) 1) +
        (ωs i : E 3) 2 * (ωs j : E 3) 2 = inner ℝ (ωs i : E 3) v := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      cases s <;> (simp [v, reflectYVec]; ring)
    rw [hinner]
    have hcs : |inner ℝ (ωs i : E 3) v| ≤ ‖(ωs i : E 3)‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have hmul : ‖(ωs i : E 3)‖ * ‖v‖ ≤ 1 := by
      nlinarith [ball_norm_le (ωs i), hv_norm, norm_nonneg (ωs i : E 3), norm_nonneg v]
    linarith [(abs_le.1 hcs).1]
  exact closure_minimal hsub hcl hw

private noncomputable def singletPsi {n : ℕ} (i j : Fin n) : (Fin n → Fin 2) → ℂ :=
  let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  fun x =>
    if x = Function.update (fun _ => 0) j 1 then c
    else if x = Function.update (fun _ => 0) i 1 then -c
    else 0

private noncomputable def singletMat {n : ℕ} (i j : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.vecMulVec (singletPsi i j) (star (singletPsi i j))

private theorem singletMat_mem {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    singletMat i j ∈ (quantum (Fin n → Fin 2)).states := by
  let x01 : Fin n → Fin 2 := Function.update (fun _ => 0) j 1
  let x10 : Fin n → Fin 2 := Function.update (fun _ => 0) i 1
  have hxne : x01 ≠ x10 := by
    intro h
    have := congrFun h i
    simp [x01, x10, hij] at this
  have hc2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * star ((Real.sqrt 2 / 2 : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨Matrix.PosSemidef.outer_self_conj (singletPsi i j), ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, singletMat, Matrix.vecMulVec_apply, Pi.star_apply]
  have hterm : ∀ x : Fin n → Fin 2, singletPsi i j x * star (singletPsi i j x) =
      (if x = x01 then ((1 / 2 : ℝ) : ℂ) else 0) +
        (if x = x10 then ((1 / 2 : ℝ) : ℂ) else 0) := fun x => by
    by_cases h1 : x = x01
    · subst h1
      simp only [singletPsi, x01, x10, hxne, ite_true, ite_false, add_zero]
      exact hc2
    · by_cases h2 : x = x10
      · subst h2
        simp only [singletPsi, x01, x10, h1, ite_true, ite_false, zero_add, star_neg, mul_neg,
          neg_mul, neg_neg]
        exact hc2
      · simp [singletPsi, x01, x10, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  push_cast
  norm_num

private theorem singletMat_pairIdx {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : Fin 3) :
    nMatrixTable (singletMat i j) (pairIdx i j a) = -1 := by
  let x01 : Fin n → Fin 2 := Function.update (fun _ => 0) j 1
  let x10 : Fin n → Fin 2 := Function.update (fun _ => 0) i 1
  have hxne : x01 ≠ x10 := by
    intro h
    have := congrFun h i
    simp [x01, x10, hij] at this
  let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hpsi : singletPsi i j = c • Pi.single x01 1 + (-c) • Pi.single x10 1 := funext fun x => by
    by_cases h1 : x = x01
    · subst h1; simp [singletPsi, x01, x10, hxne, c]
    · by_cases h2 : x = x10
      · subst h2; simp [singletPsi, x01, x10, h1, c]
      · simp [singletPsi, x01, x10, h1, h2, c]
  have htr : (pauliProd (pairIdx i j a) * singletMat i j).trace =
      star (singletPsi i j) ⬝ᵥ pauliProd (pairIdx i j a) *ᵥ singletPsi i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, singletMat, Matrix.vecMulVec_apply,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hc2 : star c * c = ((1 / 2 : ℝ) : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hquad : ∀ A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      star (singletPsi i j) ⬝ᵥ A *ᵥ singletPsi i j =
        ((1 / 2 : ℝ) : ℂ) * (A x01 x01 - A x01 x10 - A x10 x01 + A x10 x10) := fun A => by
    rw [hpsi]
    simp only [dotProduct, mulVec, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_neg, Pi.single_apply, star_ite, star_zero, mul_ite, ite_mul, mul_one,
      mul_zero, zero_mul, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    linear_combination (A x01 x01 - A x01 x10 - A x10 x01 + A x10 x10) * hc2
  have hpp : ∀ (x y : Fin n → Fin 2),
      (∀ k : Fin n, k ≠ i → k ≠ j → x k = 0 ∧ y k = 0) →
      pauliProd (pairIdx i j a) x y =
        pauli (some a) (x i) (y i) * pauli (some a) (x j) (y j) := fun x y h0 => by
    simp only [pauliProd]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => pauli (pairIdx i j a k) (x k) (y k))
      (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i)
      (fun k => pauli (pairIdx i j a k) (x k) (y k)) hjmem, ← mul_assoc]
    have hi_val : pairIdx i j a i = some a := by simp [pairIdx, hij]
    have hj_val : pairIdx i j a j = some a := by simp [pairIdx]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, pauli (pairIdx i j a k) (x k) (y k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        have hk0 := h0 k hki hkj
        simp [pairIdx, hki, hkj, hk0.1, hk0.2, pauli]
    rw [hi_val, hj_val, hrest, mul_one]
  have h0_01_01 : ∀ k, k ≠ i → k ≠ j → x01 k = 0 ∧ x01 k = 0 := fun k _ hkj => by
    simp [x01, hkj]
  have h0_01_10 : ∀ k, k ≠ i → k ≠ j → x01 k = 0 ∧ x10 k = 0 := fun k hki hkj => by
    simp [x01, x10, hki, hkj]
  have h0_10_01 : ∀ k, k ≠ i → k ≠ j → x10 k = 0 ∧ x01 k = 0 := fun k hki hkj => by
    simp [x01, x10, hki, hkj]
  have h0_10_10 : ∀ k, k ≠ i → k ≠ j → x10 k = 0 ∧ x10 k = 0 := fun k hki _ => by
    simp [x10, hki]
  have hxi01 : x01 i = 0 := by simp [x01, hij]
  have hxj01 : x01 j = 1 := by simp [x01]
  have hxi10 : x10 i = 1 := by simp [x10]
  have hxj10 : x10 j = 0 := by simp [x10, hij.symm]
  simp only [nMatrixTable, htr, hquad, hpp x01 x01 h0_01_01, hpp x01 x10 h0_01_10,
    hpp x10 x01 h0_10_01, hpp x10 x10 h0_10_10, hxi01, hxj01, hxi10, hxj10]
  fin_cases a <;> (simp [pauli]; norm_num)

private theorem corrFunc_flipYAt_singletMat {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (ε : Fin n → Bool) :
    corrFunc i j (xor (ε i) (ε j)) (flipYAt ε (nMatrixTable (singletMat i j))) = -3 := by
  have hflip0 : flipYAt ε (nMatrixTable (singletMat i j)) (pairIdx i j 0) = -1 := by
    simp only [flipYAt]
    have h1 : (∏ k : Fin n, if ε k = true ∧ pairIdx i j 0 k = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k _ => by
        by_cases hkj : k = j
        · subst hkj; simp [pairIdx]
        · by_cases hki : k = i
          · subst hki; simp [pairIdx, hij]
          · simp [pairIdx, hki, hkj]
    rw [h1, one_mul, singletMat_pairIdx hij 0]
  have hflip2 : flipYAt ε (nMatrixTable (singletMat i j)) (pairIdx i j 2) = -1 := by
    simp only [flipYAt]
    have h1 : (∏ k : Fin n, if ε k = true ∧ pairIdx i j 2 k = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k _ => by
        by_cases hkj : k = j
        · subst hkj; simp [pairIdx]
        · by_cases hki : k = i
          · subst hki; simp [pairIdx, hij]
          · simp [pairIdx, hki, hkj]
    rw [h1, one_mul, singletMat_pairIdx hij 2]
  have hflip1 : flipYAt ε (nMatrixTable (singletMat i j)) (pairIdx i j 1) =
      if xor (ε i) (ε j) then 1 else -1 := by
    simp only [flipYAt]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin n => if ε k = true ∧ pairIdx i j 1 k = some (1 : Fin 3) then (-1 : ℝ) else 1)
      (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i)
      (fun k : Fin n => if ε k = true ∧ pairIdx i j 1 k = some (1 : Fin 3) then (-1 : ℝ) else 1)
      hjmem, ← mul_assoc]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if ε k = true ∧ pairIdx i j 1 k = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [pairIdx, hki, hkj]
    rw [hrest, mul_one, singletMat_pairIdx hij 1]
    have hi1 : pairIdx i j 1 i = some (1 : Fin 3) := by simp [pairIdx, hij]
    have hj1 : pairIdx i j 1 j = some (1 : Fin 3) := by simp [pairIdx]
    rw [hi1, hj1]
    cases ε i <;> cases ε j <;> norm_num
  rw [corrFunc_apply, hflip0, hflip1, hflip2]
  cases xor (ε i) (ε j) <;> norm_num

private theorem phase_XY_to_singletMat {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    let H := embedPairMatrix i j (pauli (some 0) ⊗ₖ pauli (some 1))
    let M0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      tensorMatrix fun k => bloch (if k = j then -axis 2 else axis 2)
    phase H (-(Real.pi / 4)) * M0 * (phase H (-(Real.pi / 4)))ᴴ = singletMat i j := by
  intro H M0
  let x01 : Fin n → Fin 2 := Function.update (fun _ => 0) j 1
  let x10 : Fin n → Fin 2 := Function.update (fun _ => 0) i 1
  have hxne : x01 ≠ x10 := by
    intro h
    have := congrFun h i
    simp [x01, x10, hij] at this
  let e01 : (Fin n → Fin 2) → ℂ := Pi.single x01 1
  have hbl_pos : ∀ a b : Fin 2, bloch (axis 2) a b = if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> (apply Complex.ext <;> simp [bloch, axis])
  have hbl_neg : ∀ a b : Fin 2, bloch (-axis 2) a b = if a = 1 ∧ b = 1 then (1 : ℂ) else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> (apply Complex.ext <;> simp [bloch, axis])
  have hM0 : M0 = Matrix.vecMulVec e01 (star e01) := by
    ext x y
    simp only [M0, tensorMatrix, Matrix.vecMulVec_apply, e01, Pi.star_apply, Pi.single_apply]
    by_cases hxy : x = x01 ∧ y = x01
    · rw [ite_eq_left hxy.1, ite_eq_left hxy.2, star_one, mul_one]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [hxy.1, hxy.2]
      by_cases hkj : k = j
      · subst hkj; simp [x01, hbl_neg]
      · simp [x01, hkj, hbl_pos]
    · have hex : ∃ k : Fin n,
          bloch (if k = j then -axis 2 else axis 2) (x k) (y k) = 0 := by
        by_contra hall
        push Not at hall
        apply hxy
        constructor <;> funext k
        · have hk := hall k
          by_cases hkj : k = j
          · subst hkj; simp [hbl_neg] at hk; simp [x01, hk.1]
          · simp [hkj, hbl_pos] at hk; simp [x01, hkj, hk.1]
        · have hk := hall k
          by_cases hkj : k = j
          · subst hkj; simp [hbl_neg] at hk; simp [x01, hk.2]
          · simp [hkj, hbl_pos] at hk; simp [x01, hkj, hk.2]
      obtain ⟨k, hk⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk]
      by_cases hx : x = x01
      · have hy : y ≠ x01 := fun hy => hxy ⟨hx, hy⟩
        simp [hx, hy]
      · simp [hx]
  have hconj_vec : ∀ (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (v : (Fin n → Fin 2) → ℂ),
      U * Matrix.vecMulVec v (star v) * Uᴴ = Matrix.vecMulVec (U *ᵥ v) (star (U *ᵥ v)) := fun U v => by
    ext x y
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, conjTranspose_apply, Pi.star_apply,
      mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hUe : phase H (-(Real.pi / 4)) *ᵥ e01 = singletPsi i j := funext fun x => by
    have hmul : (phase H (-(Real.pi / 4)) *ᵥ e01) x = phase H (-(Real.pi / 4)) x x01 := by
      simp [mulVec, dotProduct, e01, Pi.single_apply]
    rw [hmul]
    simp only [phase, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, H, embedPairMatrix,
      Matrix.kroneckerMap_apply, singletPsi]
    have hxi01 : x01 i = 0 := by simp [x01, hij]
    have hxj01 : x01 j = 1 := by simp [x01]
    rw [hxi01, hxj01]
    by_cases hx1 : x = x01
    · subst hx1
      have hrest : ∀ k : Fin n, k ≠ i → k ≠ j → x01 k = x01 k := fun _ _ _ => rfl
      rw [ite_eq_left rfl, ite_eq_left hrest, hxi01, hxj01, ite_eq_left rfl]
      simp [pauli]
    · by_cases hx2 : x = x10
      · subst hx2
        have hrest : ∀ k : Fin n, k ≠ i → k ≠ j → x10 k = x01 k := fun k hki hkj => by
          simp [x10, x01, hki, hkj]
        have hxi10 : x10 i = 1 := by simp [x10]
        have hxj10 : x10 j = 0 := by simp [x10, hij.symm]
        rw [ite_eq_right hx1, ite_eq_left hrest, hxi10, hxj10, ite_eq_right hx1, ite_eq_left rfl]
        simp only [pauli, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.of_apply, Matrix.cons_val', mul_zero, zero_add, one_mul, Complex.ofReal_neg,
          neg_mul, mul_neg, neg_neg]
        linear_combination ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I_mul_I
      · rw [ite_eq_right hx1, ite_eq_right hx1, ite_eq_right hx2, mul_zero, zero_add]
        by_cases hrest : ∀ k : Fin n, k ≠ i → k ≠ j → x k = x01 k
        · rw [ite_eq_left hrest]
          have hpair : ¬(x i = 1 ∧ x j = 0) := by
            intro hp
            apply hx2
            funext k
            by_cases hki : k = i
            · subst hki; simp [x10, hp.1]
            · by_cases hkj : k = j
              · subst hkj; simp [x10, hij.symm, hp.2]
              · have hk := hrest k hki hkj
                dsimp only [x01] at hk
                dsimp only [x10]
                rw [Function.update_of_ne hkj] at hk
                rw [Function.update_of_ne hki]
                exact hk
          have hpx : pauli (some 0) (x i) 0 * pauli (some 1) (x j) 1 = 0 := by
            rcases Fin.exists_fin_two.1 ⟨x i, rfl⟩ with hxi | hxi <;>
              rcases Fin.exists_fin_two.1 ⟨x j, rfl⟩ with hxj | hxj
            all_goals simp [hxi, hxj, pauli] at hpair ⊢
          rw [hpx, mul_zero]
        · rw [ite_eq_right hrest, mul_zero]
  rw [hM0, hconj_vec, hUe]
  rfl

theorem nSeparableSystem_noninteracting_counterexample {n : ℕ} (hn : 2 ≤ n) :
    (∀ i : Fin n, (nSeparableSystem n).TurnsPart i) ∧
      (∀ i j : Fin n, i ≠ j → ¬(nSeparableSystem n).PairInteracts i j) ∧
      (∀ ε : Fin n → Bool,
        closure (Set.range (relabelY ε (nSeparableSystem n)).table) ≠ nQubitTables n) := by
  have hTurns : ∀ i : Fin n, (nSeparableSystem n).TurnsPart i := fun i ω ω' hω hω' => by
    have h := ball_norm_eq_one_of_pure (by norm_num) hω
    obtain ⟨f, t, hf, hef, ht⟩ := exists_rotation (by norm_num : 2 ≤ 3) h
      (ball_norm_eq_one_of_pure (by norm_num) hω')
    exact ⟨_, _, t, Subtype.ext ht, movesPart_nSeparableRotation i h hf hef⟩
  have hNoInt : ∀ i j : Fin n, i ≠ j → ¬(nSeparableSystem n).PairInteracts i j := fun i j hij hInt => by
    obtain ⟨s, hs⟩ := exists_pair_signedGen_of_interacts (nSeparableSystem n) hij
      (hTurns i) (hTurns j) hInt
    let K : Set (NTable n) := closure (Set.range (nSeparableSystem n).table)
    let ε : Fin n → Bool := Function.update (fun _ => false) j s
    let H2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauli (some 0) ⊗ₖ pauli (some 1)
    have hH2_inv : IsInvolution H2 := by
      constructor
      · rw [conjTranspose_kronecker, (pauli_herm _).eq, (pauli_herm _).eq]
      · rw [← mul_kronecker_mul]
        have hp2 : ∀ a : Fin 3, pauli (some a) * pauli (some a) = 1 := fun a => by
          fin_cases a <;>
            (ext p q; fin_cases p <;> fin_cases q <;> apply Complex.ext <;>
              simp [pauli, Matrix.mul_apply, Fin.sum_univ_two])
        rw [hp2 0, hp2 1, one_kronecker_one]
    have hH_inv : IsInvolution (embedPairMatrix i j H2) := embedPairMatrix_involution hij hH2_inv
    have hkeeps_K' : Keeps (flipYAt ε '' K) (nUnitaryGen (embedPairMatrix i j H2)) := by
      have hk := keeps_flipYAt_image ε (hs H2 hH2_inv.hermitian)
      rw [flipYAt_conj_liftPair_signedPairGen hij] at hk
      have hεi : ε i = false := by simp [ε, hij]
      have hεj : ε j = s := by simp [ε]
      have hxor : xor (xor s (ε i)) (ε j) = false := by
        rw [hεi, hεj]; cases s <;> rfl
      rw [hxor, hεi] at hk
      simpa [signedPairGen, liftPair_unitaryGen hij] using hk
    let ωs0 : Fin n → (ball 3).states := fun k =>
      if k = j then ⟨-axis 2, mem_closedBall_zero_iff.2 (by simp)⟩
      else ⟨axis 2, mem_closedBall_zero_iff.2 (by simp)⟩
    let M0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      tensorMatrix fun k => bloch (if k = j then -axis 2 else axis 2)
    have hM0_eq : M0 = fun x y => ∏ k : Fin n, bloch (ωs0 k) (x k) (y k) := by
      ext x y
      simp only [M0, tensorMatrix]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hkj : k = j <;> simp [ωs0, hkj]
    have hM0_herm : M0.IsHermitian := by
      rw [hM0_eq]
      exact (posSemidef_tensorMatrix fun k => (bloch_mem (ball_norm_le (ωs0 k))).1).1
    have hw0_K : nMatrixTable M0 ∈ K := by
      rw [hM0_eq, nMatrixTable_tensor_bloch ωs0]
      exact subset_closure ⟨(nSeparableSystem n).prod ωs0, (nSeparableSystem n).table_prod ωs0⟩
    have hw0_fix : flipYAt ε (nMatrixTable M0) = nMatrixTable M0 := by
      rw [hM0_eq, nMatrixTable_tensor_bloch ωs0]
      funext α
      simp only [flipYAt, tensN]
      by_cases h1 : ∃ k : Fin n, α k = some (1 : Fin 3)
      · obtain ⟨k, hk⟩ := h1
        have hzero : stateRow (ωs0 k) (α k) = 0 := by
          rw [hk]
          by_cases hkj : k = j <;> simp [ωs0, hkj, stateRow, one, hat, axis]
        have hp0 : (∏ m : Fin n, stateRow (ωs0 m) (α m)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hzero
        rw [hp0, mul_zero]
      · push Not at h1
        have hprod1 : (∏ k : Fin n,
            if ε k = true ∧ α k = some (1 : Fin 3) then (-1 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun k _ => by simp [h1 k]
        rw [hprod1, one_mul]
    have hw0_K' : nMatrixTable M0 ∈ flipYAt ε '' K := ⟨nMatrixTable M0, hw0_K, hw0_fix⟩
    have hsing_K' : nMatrixTable (singletMat i j) ∈ flipYAt ε '' K := by
      have hstep := hkeeps_K' (-(Real.pi / 4)) (nMatrixTable M0) hw0_K'
      rw [exp_nUnitaryGen_phase hH_inv hM0_herm (-(Real.pi / 4)),
        phase_XY_to_singletMat hij] at hstep
      exact hstep
    have hsing_K : flipYAt ε (nMatrixTable (singletMat i j)) ∈ K := by
      rcases hsing_K' with ⟨z, hz, hzeq⟩
      have hback : flipYAt ε (nMatrixTable (singletMat i j)) = z := by
        rw [← hzeq, flipYAt_involutive]
      exact hback ▸ hz
    have hge := corrFunc_ge_neg_one_of_mem_closure hij (xor (ε i) (ε j)) hsing_K
    have heq3 := corrFunc_flipYAt_singletMat hij ε
    linarith
  have hNeQubit : ∀ ε : Fin n → Bool,
      closure (Set.range (relabelY ε (nSeparableSystem n)).table) ≠ nQubitTables n := fun ε heq => by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hsing_mem : nMatrixTable (singletMat i0 i1) ∈
        closure (Set.range (relabelY ε (nSeparableSystem n)).table) := by
      rw [heq]
      exact ⟨singletMat i0 i1, singletMat_mem h01, rfl⟩
    have hcl_eq : closure (Set.range (relabelY ε (nSeparableSystem n)).table) =
        flipYAtCLM ε ⁻¹' closure (Set.range (nSeparableSystem n).table) := by
      have hrange : Set.range (relabelY ε (nSeparableSystem n)).table =
          flipYAt ε '' Set.range (nSeparableSystem n).table := by
        ext w
        simp only [Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨ρ, rfl⟩
          exact ⟨(nSeparableSystem n).table ρ, ⟨ρ, rfl⟩, (relabelY_table ε _ ρ).symm⟩
        · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
          exact ⟨ρ, relabelY_table ε _ ρ⟩
      have hpre_cl : IsClosed (flipYAtCLM ε ⁻¹' closure (Set.range (nSeparableSystem n).table)) :=
        isClosed_closure.preimage (flipYAtCLM ε).continuous
      rw [hrange]
      refine Set.Subset.antisymm (closure_minimal ?_ hpre_cl) ?_
      · rintro _ ⟨w, hw, rfl⟩
        rw [Set.mem_preimage]
        change flipYAt ε (flipYAt ε w) ∈ closure (Set.range (nSeparableSystem n).table)
        rw [flipYAt_involutive]
        exact subset_closure hw
      · intro w hw
        have hmaps : Set.MapsTo (flipYAtCLM ε) (Set.range (nSeparableSystem n).table)
            (flipYAt ε '' Set.range (nSeparableSystem n).table) := fun z hz => ⟨z, hz, rfl⟩
        have h := hmaps.closure (flipYAtCLM ε).continuous hw
        simpa [flipYAtCLM, flipYAt_involutive] using h
    rw [hcl_eq, Set.mem_preimage] at hsing_mem
    have hsing_mem' : flipYAt ε (nMatrixTable (singletMat i0 i1)) ∈
        closure (Set.range (nSeparableSystem n).table) := hsing_mem
    have hge := corrFunc_ge_neg_one_of_mem_closure h01 (xor (ε i0) (ε i1)) hsing_mem'
    have heq3 := corrFunc_flipYAt_singletMat h01 ε
    linarith
  exact ⟨hTurns, hNoInt, hNeQubit⟩

end WitnessesAndControls

assert_no_sorry nTableMatrix_isHermitian
assert_pure_kernel nTableMatrix_isHermitian

assert_no_sorry nMatrixTable_nTableMatrix
assert_pure_kernel nMatrixTable_nTableMatrix

assert_no_sorry nTableMatrix_nMatrixTable
assert_pure_kernel nTableMatrix_nMatrixTable

assert_no_sorry nMatrixTable_partialTransposeAt
assert_pure_kernel nMatrixTable_partialTransposeAt
assert_statement_coupled nMatrixTable_partialTransposeAt
  [nMatrixTable, partialTransposeAt, flipYAt]

assert_no_sorry relabelY_table
assert_pure_kernel relabelY_table
assert_statement_coupled relabelY_table
  [relabelY, ReadByNParts.table, flipYAt]

assert_no_sorry mStateEquivQuantumStatesOf_fin2
assert_pure_kernel mStateEquivQuantumStatesOf_fin2
assert_statement_coupled mStateEquivQuantumStatesOf_fin2
  [mStateEquivQuantumStatesOf, mStateEquivQuantumStates]

assert_no_sorry mStateEquivQuantumStatesOf_mix
assert_pure_kernel mStateEquivQuantumStatesOf_mix
assert_statement_coupled mStateEquivQuantumStatesOf_mix
  [mStateEquivQuantumStatesOf, nMStateMix, StateSpace.mix, quantum]

assert_no_sorry no_odd_transposed_triangle
assert_pure_kernel no_odd_transposed_triangle
assert_statement_coupled no_odd_transposed_triangle
  [NChanceTables, Keeps, liftPair, signedPairGen]

assert_no_sorry no_odd_transposed_triangle_of_distinct
assert_pure_kernel no_odd_transposed_triangle_of_distinct
assert_statement_coupled no_odd_transposed_triangle_of_distinct
  [NChanceTables, Keeps, liftPair, signedPairGen]

assert_no_sorry exists_pair_signedGen_of_interacts
assert_pure_kernel exists_pair_signedGen_of_interacts
assert_statement_coupled exists_pair_signedGen_of_interacts
  [ReadByNParts, ball, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    ReadByNParts.table, Keeps, liftPair, signedPairGen]

assert_no_sorry keeps_nUnitaryGen_of_pairs
assert_pure_kernel keeps_nUnitaryGen_of_pairs
assert_statement_coupled keeps_nUnitaryGen_of_pairs
  [Keeps, liftPair, unitaryGen, nUnitaryGen, pauliProd]

assert_no_sorry eq_nQubitTables_of_keeps_nUnitaryGen
assert_pure_kernel eq_nQubitTables_of_keeps_nUnitaryGen
assert_statement_coupled eq_nQubitTables_of_keeps_nUnitaryGen
  [NChanceTables, Keeps, nUnitaryGen, nQubitTables]

assert_no_sorry closure_ntable_eq_relabeled_nQubitTables
assert_pure_kernel closure_ntable_eq_relabeled_nQubitTables
assert_statement_coupled closure_ntable_eq_relabeled_nQubitTables
  [ReadByNParts, ball, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    relabelY, ReadByNParts.table, nQubitTables]

assert_no_sorry range_ntable_and_sameStates_of_isClosed
assert_pure_kernel range_ntable_and_sameStates_of_isClosed
assert_statement_coupled range_ntable_and_sameStates_of_isClosed
  [ReadByNParts, ball, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    relabelY, ReadByNParts.table, nQubitTables, SameStates, quantum]

assert_no_sorry many_qubits_mState_equiv_of_isClosed
assert_pure_kernel many_qubits_mState_equiv_of_isClosed
assert_statement_coupled many_qubits_mState_equiv_of_isClosed
  [ReadByNParts, ball, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    ReadByNParts.table, MState, QuantumEffect, nMStateMix, mStateEquivQuantumStates,
    ballIsQubit, reflectY]

assert_no_sorry nQubitSystem_witness
assert_pure_kernel nQubitSystem_witness
assert_statement_coupled nQubitSystem_witness
  [nQubitSystem, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    ReadByNParts.table, nQubitTables]

assert_no_sorry ghz3_witness_entangled
assert_pure_kernel ghz3_witness_entangled
assert_statement_coupled ghz3_witness_entangled
  [nQubitSystem, ReadByNParts.table, mStateEquivQuantumStatesOf, ghz3State, nSeparable]

assert_no_sorry relabeledThreeQubit_witness
assert_pure_kernel relabeledThreeQubit_witness
assert_statement_coupled relabeledThreeQubit_witness
  [relabeledThreeQubitSystem, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    ReadByNParts.table, nQubitTables]

assert_no_sorry oddTriangleBadMatrix_negative_chance
assert_pure_kernel oddTriangleBadMatrix_negative_chance
assert_statement_coupled oddTriangleBadMatrix_negative_chance
  [evN, nMatrixTable, oddTriangleBadMatrix]

assert_no_sorry nSeparableSystem_noninteracting_counterexample
assert_pure_kernel nSeparableSystem_noninteracting_counterexample
assert_statement_coupled nSeparableSystem_noninteracting_counterexample
  [nSeparableSystem, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    relabelY, ReadByNParts.table, nQubitTables]

end PhysProof.ItFromBit
