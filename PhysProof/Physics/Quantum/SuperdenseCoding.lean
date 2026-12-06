import PhysProof.Physics.Quantum.IdentityChannelCapacity
import PhysProof.Physics.Quantum.MerminGHZ
import QuantumInfo.Finite.CPTPMap.CPTP

/-! Sharp single-use superdense coding — Alice transmits one qubit. Bob may retain an arbitrary finite-dimensional system. -/

namespace PhysProof.Quantum.SuperdenseCoding
noncomputable section
open Matrix Pauli IdentityChannel
open scoped Kronecker ComplexOrder MatrixMap
set_option linter.style.longLine false

abbrev Qubit := Fin 2
variable {B : Type*} [Fintype B] [DecidableEq B]

theorem local_channel_marginal {A : Type*} [Fintype A] [DecidableEq A]
    (Λ : CPTPMap A Qubit) (ρ : Matrix (A × B) (A × B) ℂ) :
    ((Λ.prod (CPTPMap.id (dIn := B))).map ρ).traceLeft = ρ.traceLeft := by
  have hδ (a a' : A) : (∑ c, Λ.map (Matrix.single a a' 1) c c) =
      if a = a' then 1 else 0 := by
    simpa [Matrix.traceLeft, MatrixMap.choi_matrix, Matrix.one_apply] using
      congrFun₂ ((MatrixMap.IsTracePreserving_iff_trace_choi Λ.map).mp Λ.TP) a a'
  ext b b'
  change (∑ c, (Λ.map ⊗ₖₘ MatrixMap.id B ℂ) ρ (c,b) (c,b')) =
    ∑ a, ρ (a,b) (a,b')
  have he (k : ℂ) (a a' : A) :
      (∑ i : B, ∑ j : B, k * (MatrixMap.id B ℂ (Matrix.single i j 1)) b b' *
        ρ (a,i) (a',j)) = k * ρ (a,b) (a',b') := by
    simp [MatrixMap.id, Matrix.single, ite_and]
  simp_rw [MatrixMap.kron_def, he]
  rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
  simp_rw [← Finset.sum_mul, hδ]
  simp

def localConj (U : Matrix Qubit Qubit ℂ) (ρ : Matrix (Qubit × B) (Qubit × B) ℂ) :=
  (U ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ

theorem localConj_apply (U : Matrix Qubit Qubit ℂ)
    (ρ : Matrix (Qubit × B) (Qubit × B) ℂ) (a c : Qubit) (b d : B) :
    localConj U ρ (a,b) (c,d) =
      ∑ i : Qubit, ∑ j : Qubit, U a i * ρ (i,b) (j,d) * star (U c j) := by
  simp [localConj, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite]
  ring

theorem pauli_twirl (ρ : Matrix (Qubit × B) (Qubit × B) ℂ) :
    ρ + localConj σX ρ + localConj σY ρ + localConj σZ ρ =
      (2 : ℂ) • ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ ρ.traceLeft) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.add_apply, localConj_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply, Matrix.traceLeft, Fin.sum_univ_two]
  fin_cases a <;> fin_cases c <;>
    norm_num [σX, σY, σZ, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem state_le_twice_marginal {ρ : Matrix (Qubit × B) (Qubit × B) ℂ}
    (hρ : ρ.PosSemidef) :
    ((2 : ℂ) • ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ ρ.traceLeft) - ρ).PosSemidef := by
  rw [← pauli_twirl]
  have he : ρ + localConj σX ρ + localConj σY ρ + localConj σZ ρ - ρ =
      localConj σX ρ + localConj σY ρ + localConj σZ ρ := by abel
  rw [he]
  exact ((hρ.mul_mul_conjTranspose_same _).add
    (hρ.mul_mul_conjTranspose_same _)).add (hρ.mul_mul_conjTranspose_same _)

structure Code (B : Type*) [Fintype B] [DecidableEq B] where
  messages : ℕ
  encoding : Fin messages → Matrix (Qubit × B) (Qubit × B) ℂ
  encoding_state : ∀ a, IsState (encoding a)
  bob : Matrix B B ℂ
  bob_state : IsState bob
  common_marginal : ∀ a, (encoding a).traceLeft = bob
  decoding : Fin messages → Matrix (Qubit × B) (Qubit × B) ℂ
  decoding_pos : ∀ a, (decoding a).PosSemidef
  decoding_sum : ∑ a, decoding a = 1

theorem total_success_le_four (C : Code B) :
    (∑ a, (C.decoding a * C.encoding a).trace.re) ≤ 4 := by
  have hb a : ((2 : ℂ) • ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ C.bob) -
      C.encoding a).PosSemidef := by
    rw [← C.common_marginal a]
    exact state_le_twice_marginal (C.encoding_state a).1
  calc
    _ ≤ ∑ a, (C.decoding a *
        ((2 : ℂ) • ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ C.bob))).trace.re :=
      Finset.sum_le_sum (fun a _ ↦ trace_product_mono (C.decoding_pos a) (hb a))
    _ = 4 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
        C.decoding_sum, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_kronecker,
        C.bob_state.2]
      norm_num [Matrix.trace_one]

theorem perfect_messages_le_four (C : Code B)
    (h : ∀ a, (C.decoding a * C.encoding a).trace.re = 1) : C.messages ≤ 4 := by
  have hs := total_success_le_four C
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hs
  exact_mod_cast hs

def channelCode {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsState ρ) (messages : ℕ)
    (encoders : Fin messages → CPTPMap A Qubit)
    (decoder : Fin messages → Matrix (Qubit × B) (Qubit × B) ℂ)
    (hpos : ∀ a, (decoder a).PosSemidef) (hsum : ∑ a, decoder a = 1) : Code B where
  messages := messages
  encoding := fun a ↦ ((encoders a).prod (CPTPMap.id (dIn := B))).map ρ
  encoding_state := fun a ↦ ⟨((encoders a).prod (CPTPMap.id (dIn := B))).pos hρ.1,
    (((encoders a).prod (CPTPMap.id (dIn := B))).TP ρ).trans hρ.2⟩
  bob := ρ.traceLeft
  bob_state := ⟨hρ.1.traceLeft, ρ.traceLeft_trace.trans hρ.2⟩
  common_marginal := fun a ↦ local_channel_marginal (encoders a) ρ
  decoding := decoder
  decoding_pos := hpos
  decoding_sum := hsum

theorem local_channels_perfect_bound {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsState ρ) (messages : ℕ)
    (encoders : Fin messages → CPTPMap A Qubit)
    (decoder : Fin messages → Matrix (Qubit × B) (Qubit × B) ℂ)
    (hpos : ∀ a, (decoder a).PosSemidef) (hsum : ∑ a, decoder a = 1)
    (hperfect : ∀ a, (decoder a *
      ((encoders a).prod (CPTPMap.id (dIn := B))).map ρ).trace.re = 1) :
    messages ≤ 4 :=
  perfect_messages_le_four (channelCode ρ hρ messages encoders decoder hpos hsum) hperfect

def bellVector : Fin 4 → (Qubit × Qubit) → ℂ :=
  ![MerminGHZ.bellPhiPlus, MerminGHZ.bellPsiPlus,
    MerminGHZ.bellPhiMinus, MerminGHZ.singletState]

def bellDensity (s : Fin 4) : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  (1/2 : ℂ) • vecMulVec (bellVector s) (star (bellVector s))

theorem bellDensity_state (s : Fin 4) : IsState (bellDensity s) := by
  constructor
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num [Complex.nonneg_iff])
  · fin_cases s <;>
      norm_num [Matrix.vecMulVec, bellDensity, bellVector, MerminGHZ.bellPhiPlus, MerminGHZ.bellPsiPlus,
        MerminGHZ.bellPhiMinus, MerminGHZ.singletState, MerminGHZ.vKron,
        MerminGHZ.e0, MerminGHZ.e1, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

theorem bellDensity_marginal (s : Fin 4) :
    (bellDensity s).traceLeft = (1/2 : ℂ) • (1 : Matrix Qubit Qubit ℂ) := by
  ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.vecMulVec, bellDensity, bellVector, MerminGHZ.bellPhiPlus, MerminGHZ.bellPsiPlus,
      MerminGHZ.bellPhiMinus, MerminGHZ.singletState, MerminGHZ.vKron,
      MerminGHZ.e0, MerminGHZ.e1, Matrix.traceLeft, Fin.sum_univ_two,
      Matrix.one_apply]

theorem bellDensity_sum : ∑ s : Fin 4, bellDensity s = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.vecMulVec, bellDensity, bellVector, MerminGHZ.bellPhiPlus, MerminGHZ.bellPsiPlus,
      MerminGHZ.bellPhiMinus, MerminGHZ.singletState, MerminGHZ.vKron,
      MerminGHZ.e0, MerminGHZ.e1, Fin.sum_univ_succ, Matrix.one_apply]

theorem bell_decoding_probability (s t : Fin 4) :
    (bellDensity s * bellDensity t).trace.re = if s = t then 1 else 0 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [Matrix.vecMulVec, bellDensity, bellVector, MerminGHZ.bellPhiPlus, MerminGHZ.bellPsiPlus,
      MerminGHZ.bellPhiMinus, MerminGHZ.singletState, MerminGHZ.vKron,
      MerminGHZ.e0, MerminGHZ.e1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_prod_type]

def pauliEncoding : Fin 4 → Matrix Qubit Qubit ℂ := ![1, σX, σZ, σY]

theorem pauliEncoding_unitary (s : Fin 4) : (pauliEncoding s)ᴴ * pauliEncoding s = 1 := by
  fin_cases s <;> simp [pauliEncoding, σX_isHermitian.eq, σY_isHermitian.eq,
    σZ_isHermitian.eq, σX_mul_σX, σY_mul_σY, σZ_mul_σZ]

set_option maxHeartbeats 1200000 in
theorem bell_encoding_local (s : Fin 4) :
    localConj (pauliEncoding s) (bellDensity 0) = bellDensity s := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [localConj_apply]
  fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.vecMulVec, pauliEncoding, bellDensity, bellVector, σX, σY, σZ,
      MerminGHZ.bellPhiPlus, MerminGHZ.bellPsiPlus, MerminGHZ.bellPhiMinus,
      MerminGHZ.singletState, MerminGHZ.vKron, MerminGHZ.e0, MerminGHZ.e1,
      Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

def bellCode : Code Qubit where
  messages := 4
  encoding := bellDensity
  encoding_state := bellDensity_state
  bob := (1/2 : ℂ) • 1
  bob_state := ⟨Matrix.PosSemidef.one.smul (by norm_num [Complex.nonneg_iff]), by norm_num [Matrix.trace_smul]⟩
  common_marginal := bellDensity_marginal
  decoding := bellDensity
  decoding_pos := fun a ↦ (bellDensity_state a).1
  decoding_sum := bellDensity_sum

theorem bellCode_perfect (a : Fin bellCode.messages) :
    (bellCode.decoding a * bellCode.encoding a).trace.re = 1 := by
  exact (bell_decoding_probability a a).trans (if_pos rfl)

theorem sharp_single_use :
    (∀ (D : Type) [Fintype D] [DecidableEq D] (C : Code D),
      (∀ a, (C.decoding a * C.encoding a).trace.re = 1) → C.messages ≤ 4) ∧
    bellCode.messages = 4 ∧
    (∀ a, (bellCode.decoding a * bellCode.encoding a).trace.re = 1) ∧
    (∀ a, localConj (pauliEncoding a) (bellDensity 0) = bellCode.encoding a) :=
  ⟨fun _ _ _ C h ↦ perfect_messages_le_four C h, rfl, bellCode_perfect,
    bell_encoding_local⟩

theorem five_messages_rejected (C : Code B) (hM : C.messages = 5) :
    ¬ (∀ a, (C.decoding a * C.encoding a).trace.re = 1) := by
  intro h
  have hbound := perfect_messages_le_four C h
  rw [hM] at hbound
  norm_num at hbound

example : (bellCode.decoding (0 : Fin 4) * bellCode.encoding (0 : Fin 4)).trace.re = 1 :=
  bellCode_perfect (0 : Fin 4)

example : (bellCode.decoding (0 : Fin 4) * bellCode.encoding (1 : Fin 4)).trace.re = 0 := by
  exact (bell_decoding_probability 0 1).trans (if_neg (by decide))

assert_pure_kernel pauli_twirl
assert_pure_kernel local_channel_marginal
assert_pure_kernel channelCode
assert_pure_kernel local_channels_perfect_bound
assert_pure_kernel state_le_twice_marginal
assert_pure_kernel total_success_le_four
assert_pure_kernel perfect_messages_le_four
assert_pure_kernel bellCode_perfect
assert_pure_kernel bell_encoding_local
assert_pure_kernel pauliEncoding_unitary
assert_pure_kernel five_messages_rejected
assert_pure_kernel sharp_single_use

end
end PhysProof.Quantum.SuperdenseCoding
