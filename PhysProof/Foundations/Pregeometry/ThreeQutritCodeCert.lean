import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Pure CIC_0 Three-Qutrit Erasure Code Certificate — Zero-axiom [[3,1,2]]_3 GF(3) isometry, 2-of-3 boundary recovery, single-shard uniform partial trace, and no-single-shard-decoder impossibility. -/

namespace PhysProof.Pregeometry.ThreeQutritCodeCert

open PhysProof.ZeroAxiomKit

set_option genSizeOfSpec false in
inductive Trit : Type where
  | t0 : Trit
  | t1 : Trit
  | t2 : Trit

set_option genSizeOfSpec false in
inductive Shard : Type where
  | s0 : Shard
  | s1 : Shard
  | s2 : Shard

def tritEq : Trit → Trit → Bool
  | .t0, .t0 => true
  | .t0, .t1 => false
  | .t0, .t2 => false
  | .t1, .t0 => false
  | .t1, .t1 => true
  | .t1, .t2 => false
  | .t2, .t0 => false
  | .t2, .t1 => false
  | .t2, .t2 => true

def band : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

def bsel {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def tadd : Trit → Trit → Trit
  | .t0, y => y
  | .t1, .t0 => .t1
  | .t1, .t1 => .t2
  | .t1, .t2 => .t0
  | .t2, .t0 => .t2
  | .t2, .t1 => .t0
  | .t2, .t2 => .t1

def tneg : Trit → Trit
  | .t0 => .t0
  | .t1 => .t2
  | .t2 => .t1

def tsub (a b : Trit) : Trit :=
  tadd a (tneg b)

def tmul2 : Trit → Trit
  | .t0 => .t0
  | .t1 => .t2
  | .t2 => .t1

abbrev Triple : Type := Trit × Trit × Trit

def encodeTriple (a s : Trit) : Triple :=
  (s, tadd a s, tadd a (tmul2 s))

def inCode (x : Triple) : Bool :=
  tritEq (tsub (tsub x.2.2 x.2.1) x.1) .t0

def logicalOf (x : Triple) : Trit :=
  tsub x.2.1 x.1

def dropShard : Shard → Triple → Trit × Trit
  | .s0, (_, b, c) => (b, c)
  | .s1, (a, _, c) => (a, c)
  | .s2, (a, b, _) => (a, b)

def splitTriple : Shard → Trit × Trit → Trit → Triple
  | .s0, (p, q), r => (r, p, q)
  | .s1, (p, q), r => (p, r, q)
  | .s2, (p, q), r => (p, q, r)

def decoderPair : Shard → Trit × Trit → Trit × Trit
  | .s0, (a, t) => (tadd a t, tadd a (tmul2 t))
  | .s1, (a, t) => (tsub t a, tsub (tmul2 t) a)
  | .s2, (a, t) => (tmul2 (tsub t a), tsub (tmul2 t) a)

def recoverPair : Shard → Trit × Trit → Trit × Trit
  | .s0, (b, c) => (tsub (tmul2 b) c, tsub c b)
  | .s1, (a, c) => (tsub c (tmul2 a), a)
  | .s2, (a, b) => (tsub b a, a)

def sumTrit (f : Trit → Int) : Int :=
  f .t0 + f .t1 + f .t2

def sumPair (f : Trit → Trit → Int) : Int :=
  sumTrit (fun u => sumTrit (fun v => f u v))

def sumTriple (f : Triple → Int) : Int :=
  sumTrit (fun a => sumTrit (fun b => sumTrit (fun c => f (a, b, c))))

def encAmp (x : Triple) (a : Trit) : Int :=
  bsel (band (inCode x) (tritEq (logicalOf x) a)) 1 0

def encodeScaled3 (ρ : Trit → Trit → Int) (x y : Triple) : Int :=
  bsel (band (inCode x) (inCode y)) (ρ (logicalOf x) (logicalOf y)) 0

def decodedScaled3 (k : Shard) (ρ : Trit → Trit → Int) (i j : Trit × Trit) : Int :=
  sumTrit (fun s =>
    encodeScaled3 ρ (splitTriple k (decoderPair k i) s) (splitTriple k (decoderPair k j) s))

def singleShardScaled3 (k : Shard) (ρ : Trit → Trit → Int) (u v : Trit) : Int :=
  sumPair (fun p q =>
    encodeScaled3 ρ (splitTriple k (p, q) u) (splitTriple k (p, q) v))

def traceInt (ρ : Trit → Trit → Int) : Int :=
  ρ .t0 .t0 + ρ .t1 .t1 + ρ .t2 .t2

def basisDensity (b : Trit) : Trit → Trit → Int :=
  fun i j => bsel (band (tritEq i b) (tritEq j b)) 1 0

theorem encodeTriple_inCode (a s : Trit) :
    inCode (encodeTriple a s) = true := by
  cases a <;> cases s <;> rfl

theorem two_shard_exact_recovery (k : Shard) (a s : Trit) :
    recoverPair k (dropShard k (encodeTriple a s)) = (a, s) := by
  cases k <;> cases a <;> cases s <;> rfl

theorem encoder_isometry_scaled3 (a b : Trit) :
    sumTriple (fun x => encAmp x a * encAmp x b) = bsel (tritEq a b) 3 0 := by
  cases a <;> cases b <;> rfl

private theorem sum3_perm_021 (a b c : Int) : a + c + b = a + b + c := by
  rw [int_add_assoc, int_add_comm c b, ← int_add_assoc]

private theorem sum3_perm_102 (a b c : Int) : b + a + c = a + b + c := by
  rw [int_add_comm b a]

private theorem sum3_perm_120 (a b c : Int) : b + c + a = a + b + c := by
  rw [int_add_comm (b + c) a, ← int_add_assoc]

private theorem sum3_perm_201 (a b c : Int) : c + a + b = a + b + c := by
  rw [int_add_assoc, int_add_comm c (a + b)]

private theorem sum3_perm_210 (a b c : Int) : c + b + a = a + b + c := by
  rw [int_add_comm c b, sum3_perm_120]

theorem decoded_eq_prod_scaled3 (k : Shard) (ρ : Trit → Trit → Int)
    (a1 s1 a2 s2 : Trit) :
    decodedScaled3 k ρ (a1, s1) (a2, s2) =
      bsel (tritEq s1 s2) (ρ a1 a2) 0 := by
  cases k <;> cases a1 <;> cases s1 <;> cases a2 <;> cases s2 <;>
    dsimp only [decodedScaled3, sumTrit, encodeScaled3, splitTriple, decoderPair,
      inCode, logicalOf, tritEq, band, tadd, tsub, tneg, tmul2, bsel]
  all_goals repeat (first | rw [int_zero_add] | rw [int_add_zero])

theorem single_shard_partial_trace_uniform (k : Shard) (ρ : Trit → Trit → Int)
    (u v : Trit) :
    singleShardScaled3 k ρ u v = bsel (tritEq u v) (traceInt ρ) 0 := by
  cases k <;> cases u <;> cases v <;>
    dsimp only [singleShardScaled3, sumPair, sumTrit, encodeScaled3, splitTriple,
      inCode, logicalOf, traceInt, tritEq, band, tadd, tsub, tneg, tmul2, bsel]
  all_goals repeat (first | rw [int_zero_add] | rw [int_add_zero])
  all_goals first
    | rfl
    | exact sum3_perm_021 _ _ _
    | exact sum3_perm_102 _ _ _
    | exact sum3_perm_120 _ _ _
    | exact sum3_perm_201 _ _ _
    | exact sum3_perm_210 _ _ _

theorem single_shard_basis_indistinguishable (k : Shard) (u v : Trit) :
    singleShardScaled3 k (basisDensity .t0) u v =
      singleShardScaled3 k (basisDensity .t1) u v := by
  rw [single_shard_partial_trace_uniform, single_shard_partial_trace_uniform]
  rfl

theorem no_single_shard_decoder_cic0 (k : Shard) :
    ¬ ∃ D : (Trit → Trit → Int) → Trit,
      (∀ f g : Trit → Trit → Int, (∀ u v, f u v = g u v) → D f = D g) ∧
      D (singleShardScaled3 k (basisDensity .t0)) = .t0 ∧
      D (singleShardScaled3 k (basisDensity .t1)) = .t1 := by
  intro ⟨D, hExt, h0, h1⟩
  have hsame : D (singleShardScaled3 k (basisDensity .t0)) =
      D (singleShardScaled3 k (basisDensity .t1)) :=
    hExt _ _ (single_shard_basis_indistinguishable k)
  have hc : Trit.t0 = Trit.t1 := Eq.trans h0.symm (Eq.trans hsame h1)
  cases hc

theorem three_qutrit_cic0_certificate :
    (∀ a s, inCode (encodeTriple a s) = true) ∧
    (∀ k a s, recoverPair k (dropShard k (encodeTriple a s)) = (a, s)) ∧
    (∀ a b, sumTriple (fun x => encAmp x a * encAmp x b) = bsel (tritEq a b) 3 0) ∧
    (∀ k ρ a1 s1 a2 s2,
      decodedScaled3 k ρ (a1, s1) (a2, s2) = bsel (tritEq s1 s2) (ρ a1 a2) 0) ∧
    (∀ k ρ u v,
      singleShardScaled3 k ρ u v = bsel (tritEq u v) (traceInt ρ) 0) ∧
    (∀ k, ¬ ∃ D : (Trit → Trit → Int) → Trit,
      (∀ f g : Trit → Trit → Int, (∀ u v, f u v = g u v) → D f = D g) ∧
      D (singleShardScaled3 k (basisDensity .t0)) = .t0 ∧
      D (singleShardScaled3 k (basisDensity .t1)) = .t1) :=
  ⟨encodeTriple_inCode, two_shard_exact_recovery, encoder_isometry_scaled3,
   decoded_eq_prod_scaled3, single_shard_partial_trace_uniform, no_single_shard_decoder_cic0⟩

end PhysProof.Pregeometry.ThreeQutritCodeCert

assert_zero_axioms PhysProof.Pregeometry.ThreeQutritCodeCert.two_shard_exact_recovery
assert_zero_axioms PhysProof.Pregeometry.ThreeQutritCodeCert.encoder_isometry_scaled3
assert_zero_axioms PhysProof.Pregeometry.ThreeQutritCodeCert.decoded_eq_prod_scaled3
assert_zero_axioms PhysProof.Pregeometry.ThreeQutritCodeCert.single_shard_partial_trace_uniform
assert_zero_axioms PhysProof.Pregeometry.ThreeQutritCodeCert.no_single_shard_decoder_cic0
assert_zero_axioms PhysProof.Pregeometry.ThreeQutritCodeCert.three_qutrit_cic0_certificate
