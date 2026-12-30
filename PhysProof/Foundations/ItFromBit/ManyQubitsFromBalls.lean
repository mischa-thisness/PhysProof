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

theorem exists_pair_signedGen_of_interacts {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {P : StateSpace U} (R : ReadByNParts n (ball 3) P) {i j : Fin n} (hij : i ≠ j)
    (hi : R.TurnsPart i) (hj : R.TurnsPart j) (hint : R.PairInteracts i j) :
    ∃ s : Bool, ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps (closure (Set.range R.table)) (liftPair i j (signedPairGen s H)) := by
  sorry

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
