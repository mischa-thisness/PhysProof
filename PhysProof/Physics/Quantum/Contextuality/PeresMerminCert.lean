import PhysProof.Util.AssertPureKernel

/-! Pure CIC_0 Peres-Mermin Magic Square Certificate — Zero-axiom 2-qubit Gaussian-integer Pauli algebra (pmWitnessMat = 6 I_4) and sharp classical NCHV bound (score <= 4, parity impossibility, and +4 attainment). -/

namespace PhysProof.Quantum.Contextuality.PeresMerminCert

set_option genSizeOfSpec false in
inductive Idx3 : Type where
  | i0 : Idx3
  | i1 : Idx3
  | i2 : Idx3

set_option genSizeOfSpec false in
inductive Idx4 : Type where
  | j0 : Idx4
  | j1 : Idx4
  | j2 : Idx4
  | j3 : Idx4

set_option genSizeOfSpec false in
inductive Sign : Type where
  | pos : Sign
  | neg : Sign

def smul : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .neg => .neg
  | .neg, .pos => .neg
  | .neg, .neg => .pos

def signToInt : Sign → Int
  | .pos => 1
  | .neg => -1

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure GaussInt : Type where
  re : Int
  im : Int

def gzero : GaussInt := ⟨0, 0⟩
def gone : GaussInt := ⟨1, 0⟩
def gnegOne : GaussInt := ⟨-1, 0⟩
def gi : GaussInt := ⟨0, 1⟩
def gnegI : GaussInt := ⟨0, -1⟩
def gsix : GaussInt := ⟨6, 0⟩

def gadd (a b : GaussInt) : GaussInt :=
  ⟨a.re + b.re, a.im + b.im⟩

def gneg (a : GaussInt) : GaussInt :=
  ⟨-a.re, -a.im⟩

def gconj (a : GaussInt) : GaussInt :=
  ⟨a.re, -a.im⟩

def gmul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

abbrev Mat4 : Type := Idx4 → Idx4 → GaussInt

def idx4Eq : Idx4 → Idx4 → Bool
  | .j0, .j0 => true
  | .j0, .j1 => false
  | .j0, .j2 => false
  | .j0, .j3 => false
  | .j1, .j0 => false
  | .j1, .j1 => true
  | .j1, .j2 => false
  | .j1, .j3 => false
  | .j2, .j0 => false
  | .j2, .j1 => false
  | .j2, .j2 => true
  | .j2, .j3 => false
  | .j3, .j0 => false
  | .j3, .j1 => false
  | .j3, .j2 => false
  | .j3, .j3 => true

def mId : Mat4 :=
  fun r c => match idx4Eq r c with | true => gone | false => gzero

def mNegId : Mat4 :=
  fun r c => match idx4Eq r c with | true => gnegOne | false => gzero

def mSixId : Mat4 :=
  fun r c => match idx4Eq r c with | true => gsix | false => gzero

def madd (A B : Mat4) : Mat4 :=
  fun r c => gadd (A r c) (B r c)

def msub (A B : Mat4) : Mat4 :=
  fun r c => gadd (A r c) (gneg (B r c))

def mmul (A B : Mat4) : Mat4 :=
  fun r c =>
    gadd
      (gadd (gmul (A r .j0) (B .j0 c)) (gmul (A r .j1) (B .j1 c)))
      (gadd (gmul (A r .j2) (B .j2 c)) (gmul (A r .j3) (B .j3 c)))

set_option genSizeOfSpec false in
inductive PauliTag : Type where
  | pI : PauliTag
  | pX : PauliTag
  | pY : PauliTag
  | pZ : PauliTag

def pauli2 : PauliTag → Bool → Bool → GaussInt
  | .pI, false, false => gone
  | .pI, false, true => gzero
  | .pI, true, false => gzero
  | .pI, true, true => gone
  | .pX, false, false => gzero
  | .pX, false, true => gone
  | .pX, true, false => gone
  | .pX, true, true => gzero
  | .pY, false, false => gzero
  | .pY, false, true => gnegI
  | .pY, true, false => gi
  | .pY, true, true => gzero
  | .pZ, false, false => gone
  | .pZ, false, true => gzero
  | .pZ, true, false => gzero
  | .pZ, true, true => gnegOne

def hiBit : Idx4 → Bool
  | .j0 => false
  | .j1 => false
  | .j2 => true
  | .j3 => true

def loBit : Idx4 → Bool
  | .j0 => false
  | .j1 => true
  | .j2 => false
  | .j3 => true

def kronPauli (t1 t2 : PauliTag) : Mat4 :=
  fun r c => gmul (pauli2 t1 (hiBit r) (hiBit c)) (pauli2 t2 (loBit r) (loBit c))

def pmMat : Idx3 → Idx3 → Mat4
  | .i0, .i0 => kronPauli .pX .pI
  | .i0, .i1 => kronPauli .pI .pX
  | .i0, .i2 => kronPauli .pX .pX
  | .i1, .i0 => kronPauli .pI .pZ
  | .i1, .i1 => kronPauli .pZ .pI
  | .i1, .i2 => kronPauli .pZ .pZ
  | .i2, .i0 => kronPauli .pX .pZ
  | .i2, .i1 => kronPauli .pZ .pX
  | .i2, .i2 => kronPauli .pY .pY

def pmRowOp (r : Idx3) : Mat4 :=
  mmul (mmul (pmMat r .i0) (pmMat r .i1)) (pmMat r .i2)

def pmColOp (c : Idx3) : Mat4 :=
  mmul (mmul (pmMat .i0 c) (pmMat .i1 c)) (pmMat .i2 c)

def pmWitnessMat : Mat4 :=
  msub
    (madd
      (madd (pmRowOp .i0) (pmRowOp .i1))
      (madd (pmRowOp .i2) (madd (pmColOp .i0) (pmColOp .i1))))
    (pmColOp .i2)

theorem pmMat_involutory (r c : Idx3) (i j : Idx4) :
    mmul (pmMat r c) (pmMat r c) i j = mId i j := by
  cases r <;> cases c <;> cases i <;> cases j <;> rfl

theorem pmMat_row_commute (r c1 c2 : Idx3) (i j : Idx4) :
    mmul (pmMat r c1) (pmMat r c2) i j = mmul (pmMat r c2) (pmMat r c1) i j := by
  cases r <;> cases c1 <;> cases c2 <;> cases i <;> cases j <;> rfl

theorem pmMat_col_commute (c r1 r2 : Idx3) (i j : Idx4) :
    mmul (pmMat r1 c) (pmMat r2 c) i j = mmul (pmMat r2 c) (pmMat r1 c) i j := by
  cases c <;> cases r1 <;> cases r2 <;> cases i <;> cases j <;> rfl

theorem pmMat_cross_anticommute (i j : Idx4) :
    gadd (mmul (pmMat .i0 .i0) (pmMat .i1 .i1) i j)
      (mmul (pmMat .i1 .i1) (pmMat .i0 .i0) i j) = gzero := by
  cases i <;> cases j <;> rfl

theorem pmRowOp_eq_id (r : Idx3) (i j : Idx4) :
    pmRowOp r i j = mId i j := by
  cases r <;> cases i <;> cases j <;> rfl

theorem pmColOp_i0_eq_id (i j : Idx4) : pmColOp .i0 i j = mId i j := by
  cases i <;> cases j <;> rfl

theorem pmMat_hermitian (r c : Idx3) (i j : Idx4) :
    gconj (pmMat r c j i) = pmMat r c i j := by
  cases r <;> cases c <;> cases i <;> cases j <;> rfl

theorem pmColOp_i1_eq_id (i j : Idx4) : pmColOp .i1 i j = mId i j := by
  cases i <;> cases j <;> rfl

theorem pmColOp_i2_eq_negId (i j : Idx4) : pmColOp .i2 i j = mNegId i j := by
  cases i <;> cases j <;> rfl

theorem pmWitnessMat_eq_six_id (i j : Idx4) :
    pmWitnessMat i j = mSixId i j := by
  cases i <;> cases j <;> rfl

def nchvRowProd (v : Idx3 → Idx3 → Sign) (r : Idx3) : Sign :=
  smul (smul (v r .i0) (v r .i1)) (v r .i2)

def nchvColProd (v : Idx3 → Idx3 → Sign) (c : Idx3) : Sign :=
  smul (smul (v .i0 c) (v .i1 c)) (v .i2 c)

def nchvScore (v : Idx3 → Idx3 → Sign) : Int :=
  signToInt (nchvRowProd v .i0) +
  signToInt (nchvRowProd v .i1) +
  signToInt (nchvRowProd v .i2) +
  signToInt (nchvColProd v .i0) +
  signToInt (nchvColProd v .i1) -
  signToInt (nchvColProd v .i2)

private theorem smul_swap4 (a b c d : Sign) :
    smul (smul a b) (smul c d) = smul (smul a c) (smul b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem smul_grid_parity (a b c d e f g h i : Sign) :
    smul (smul (smul (smul a b) c) (smul (smul d e) f)) (smul (smul g h) i) =
    smul (smul (smul (smul a d) g) (smul (smul b e) h)) (smul (smul c f) i) := by
  have h1 :
      smul (smul (smul a b) c) (smul (smul d e) f) =
        smul (smul (smul a d) (smul b e)) (smul c f) := by
    rw [smul_swap4 (smul a b) c (smul d e) f, smul_swap4 a b d e]
  have h2 :
      smul (smul (smul (smul a d) (smul b e)) (smul c f)) (smul (smul g h) i) =
        smul (smul (smul (smul a d) (smul b e)) (smul g h)) (smul (smul c f) i) :=
    smul_swap4 (smul (smul a d) (smul b e)) (smul c f) (smul g h) i
  have h3 :
      smul (smul (smul a d) (smul b e)) (smul g h) =
        smul (smul (smul a d) g) (smul (smul b e) h) :=
    smul_swap4 (smul a d) (smul b e) g h
  rw [h1, h2, h3]

theorem nchv_row_col_product_eq (v : Idx3 → Idx3 → Sign) :
    smul (smul (nchvRowProd v .i0) (nchvRowProd v .i1)) (nchvRowProd v .i2) =
    smul (smul (nchvColProd v .i0) (nchvColProd v .i1)) (nchvColProd v .i2) :=
  smul_grid_parity
    (v .i0 .i0) (v .i0 .i1) (v .i0 .i2)
    (v .i1 .i0) (v .i1 .i1) (v .i1 .i2)
    (v .i2 .i0) (v .i2 .i1) (v .i2 .i2)

theorem peres_mermin_nchv_parity_impossible (v : Idx3 → Idx3 → Sign) :
    ¬ (nchvRowProd v .i0 = .pos ∧
       nchvRowProd v .i1 = .pos ∧
       nchvRowProd v .i2 = .pos ∧
       nchvColProd v .i0 = .pos ∧
       nchvColProd v .i1 = .pos ∧
       nchvColProd v .i2 = .neg) := by
  intro ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  have heq := nchv_row_col_product_eq v
  rw [hr0, hr1, hr2, hc0, hc1, hc2] at heq
  cases heq

private theorem six_sign_score_le_four (r0 r1 r2 c0 c1 c2 : Sign)
    (hpar : smul (smul r0 r1) r2 = smul (smul c0 c1) c2) :
    signToInt r0 + signToInt r1 + signToInt r2 +
      signToInt c0 + signToInt c1 - signToInt c2 ≤ 4 := by
  cases r0 <;> cases r1 <;> cases r2 <;> cases c0 <;> cases c1 <;> cases c2
  all_goals first
    | exact Sign.noConfusion hpar
    | exact Int.NonNeg.mk 0
    | exact Int.NonNeg.mk 2
    | exact Int.NonNeg.mk 4
    | exact Int.NonNeg.mk 6
    | exact Int.NonNeg.mk 8
    | exact Int.NonNeg.mk 10

theorem peres_mermin_nchv_score_le_four (v : Idx3 → Idx3 → Sign) :
    nchvScore v ≤ 4 :=
  six_sign_score_le_four
    (nchvRowProd v .i0) (nchvRowProd v .i1) (nchvRowProd v .i2)
    (nchvColProd v .i0) (nchvColProd v .i1) (nchvColProd v .i2)
    (nchv_row_col_product_eq v)

theorem peres_mermin_nchv_attains_four :
    nchvScore (fun _ _ => .pos) = 4 := rfl

theorem peres_mermin_cic0_certificate :
    (∀ r c i j, gconj (pmMat r c j i) = pmMat r c i j) ∧
    (∀ r c i j, mmul (pmMat r c) (pmMat r c) i j = mId i j) ∧
    (∀ r c1 c2 i j, mmul (pmMat r c1) (pmMat r c2) i j = mmul (pmMat r c2) (pmMat r c1) i j) ∧
    (∀ c r1 r2 i j, mmul (pmMat r1 c) (pmMat r2 c) i j = mmul (pmMat r2 c) (pmMat r1 c) i j) ∧
    (∀ i j, gadd (mmul (pmMat .i0 .i0) (pmMat .i1 .i1) i j)
      (mmul (pmMat .i1 .i1) (pmMat .i0 .i0) i j) = gzero) ∧
    (∀ i j, pmWitnessMat i j = mSixId i j) ∧
    (∀ v : Idx3 → Idx3 → Sign,
      ¬ (nchvRowProd v .i0 = .pos ∧ nchvRowProd v .i1 = .pos ∧ nchvRowProd v .i2 = .pos ∧
         nchvColProd v .i0 = .pos ∧ nchvColProd v .i1 = .pos ∧ nchvColProd v .i2 = .neg)) ∧
    (∀ v : Idx3 → Idx3 → Sign, nchvScore v ≤ 4) ∧
    (nchvScore (fun _ _ => .pos) = 4) :=
  ⟨pmMat_hermitian, pmMat_involutory, pmMat_row_commute, pmMat_col_commute, pmMat_cross_anticommute,
   pmWitnessMat_eq_six_id, peres_mermin_nchv_parity_impossible,
   peres_mermin_nchv_score_le_four, peres_mermin_nchv_attains_four⟩

end PhysProof.Quantum.Contextuality.PeresMerminCert

assert_zero_axioms PhysProof.Quantum.Contextuality.PeresMerminCert.pmWitnessMat_eq_six_id
assert_zero_axioms PhysProof.Quantum.Contextuality.PeresMerminCert.peres_mermin_nchv_parity_impossible
assert_zero_axioms PhysProof.Quantum.Contextuality.PeresMerminCert.peres_mermin_nchv_score_le_four
assert_zero_axioms PhysProof.Quantum.Contextuality.PeresMerminCert.peres_mermin_cic0_certificate
