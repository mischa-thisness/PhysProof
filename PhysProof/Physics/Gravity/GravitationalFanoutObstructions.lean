import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Foundations.ReversibleComputation
import PhysProof.Physics.Classical.Symplectic.Basic
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.RaychaudhuriFocusing
import PhysProof.Util.AssertPureKernel

/-! Gravitational Fan-Out Obstructions — Reversible history bounds, symplectic Manley-Rowe idler action, linearized TT-wave restoration limits, and 1D scalar vacuum Raychaudhuri shear focusing bounds with explicit witnesses. -/

open Set
open PhysProof.Symplectic
open PhysProof.LinearizedGravitationalWaves
open PhysProof.Physics.Gravity.RaychaudhuriFocusing
open scoped ContDiff

namespace PhysProof.Physics.Gravity.GravitationalFanoutObstructions

section ReversibleFanout

universe u

def nandBool (a b : Bool) : Bool :=
  !(a && b)

def toffoliOn123 : Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool
  | (a, b, c, d) =>
    let (a', b', c') := PhysProof.toffoliGate (a, b, c)
    (a', b', c', d)

def toffoliCopy34 : Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool
  | (a, b, c, d) =>
    let (_, c', d') := PhysProof.toffoliGate (true, c, d)
    (a, b, c', d')

def nandFanoutToffoli (s : Bool × Bool × Bool × Bool) :
    (Fin 2 → Bool) × (Bool × Bool) :=
  let (a, b, y₁, y₂) := toffoliCopy34 (toffoliOn123 s)
  (fun i => if i = 0 then y₁ else y₂, (a, b))

theorem reversible_fanout_fiber_injection {α β Anc Hist : Type u} {k : ℕ}
    {f : α → β} {F : α × Anc → (Fin k → β) × Hist} {a₀ : Anc}
    (hF : Function.Injective F)
    (hfan : ∀ x : α, (F (x, a₀)).1 = fun _ => f x) (b : β) :
    (∀ x₁ x₂ : α, f x₁ = b → f x₂ = b →
      (F (x₁, a₀)).2 = (F (x₂, a₀)).2 → x₁ = x₂) ∧
    (∀ [Fintype α] [Fintype Hist] [DecidableEq β],
      (Finset.univ.filter (fun x : α => f x = b)).card ≤ Fintype.card Hist) := by
  have hinj : ∀ x₁ x₂ : α, f x₁ = b → f x₂ = b →
      (F (x₁, a₀)).2 = (F (x₂, a₀)).2 → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hhist
    have h1 : (F (x₁, a₀)).1 = (F (x₂, a₀)).1 := by
      rw [hfan x₁, hfan x₂, hx₁, hx₂]
    exact congrArg Prod.fst (hF (Prod.ext h1 hhist))
  refine ⟨hinj, ?_⟩
  intro _ _ _
  have hcard : (Finset.univ.filter (fun x : α => f x = b)).card ≤
      (Finset.univ : Finset Hist).card := by
    refine Finset.card_le_card_of_injOn (fun x : α => (F (x, a₀)).2)
      (fun _ _ => Finset.mem_univ _) ?_
    intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
    exact hinj x₁ x₂ hx₁.2 hx₂.2 h
  simpa only [Finset.card_univ] using hcard

theorem reversible_nand_fanout_history_lower_bound {Anc Hist : Type u} {k : ℕ}
    {F : Bool × Bool × Anc → (Fin k → Bool) × Hist} {a₀ : Anc}
    (hF : Function.Injective F)
    (hfan : ∀ a b : Bool, (F (a, b, a₀)).1 = fun _ => nandBool a b) :
    (F (false, false, a₀)).2 ≠ (F (false, true, a₀)).2 ∧
    (F (false, false, a₀)).2 ≠ (F (true, false, a₀)).2 ∧
    (F (false, true, a₀)).2 ≠ (F (true, false, a₀)).2 ∧
    (∀ [Fintype Hist], 3 ≤ Fintype.card Hist) := by
  have hinj : ∀ a₁ b₁ a₂ b₂ : Bool,
      nandBool a₁ b₁ = true → nandBool a₂ b₂ = true →
      (F (a₁, b₁, a₀)).2 = (F (a₂, b₂, a₀)).2 → (a₁, b₁) = (a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hhist
    have hf1 : (F (a₁, b₁, a₀)).1 = (F (a₂, b₂, a₀)).1 := by
      rw [hfan a₁ b₁, hfan a₂ b₂, h₁, h₂]
    have heq := hF (Prod.ext hf1 hhist)
    rcases Prod.mk.inj heq with ⟨rfl, hbc⟩
    rcases Prod.mk.inj hbc with ⟨rfl, _⟩
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    cases hinj false false false true rfl rfl h
  · intro h
    cases hinj false false true false rfl rfl h
  · intro h
    cases hinj false true true false rfl rfl h
  · intro _
    have hcard : ({(false, false), (false, true), (true, false)} : Finset (Bool × Bool)).card ≤
        (Finset.univ : Finset Hist).card := by
      refine Finset.card_le_card_of_injOn (fun p : Bool × Bool => (F (p.1, p.2, a₀)).2)
        (fun _ _ => Finset.mem_univ _) ?_
      intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      have ht₁ : nandBool p₁.1 p₁.2 = true := by
        rcases hp₁ with rfl | rfl | rfl <;> rfl
      have ht₂ : nandBool p₂.1 p₂.2 = true := by
        rcases hp₂ with rfl | rfl | rfl <;> rfl
      exact hinj p₁.1 p₁.2 p₂.1 p₂.2 ht₁ ht₂ h
    have h3 : ({(false, false), (false, true), (true, false)} : Finset (Bool × Bool)).card = 3 := by
      simp
    simpa only [h3, Finset.card_univ] using hcard

theorem reversible_nand_fanout_no_one_bit_history {Anc : Type u} (a₀ : Anc) (k : ℕ) :
    ¬ ∃ F : Bool × Bool × Anc → (Fin k → Bool) × Fin 2,
      Function.Injective F ∧
      ∀ a b : Bool, (F (a, b, a₀)).1 = fun _ => nandBool a b := by
  rintro ⟨F, hF, hfan⟩
  have hne : ∀ a₁ b₁ a₂ b₂ : Bool,
      nandBool a₁ b₁ = true → nandBool a₂ b₂ = true →
      (a₁, b₁) ≠ (a₂, b₂) → (F (a₁, b₁, a₀)).2 ≠ (F (a₂, b₂, a₀)).2 := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hdiff hhist
    have hf1 : (F (a₁, b₁, a₀)).1 = (F (a₂, b₂, a₀)).1 := by
      rw [hfan a₁ b₁, hfan a₂ b₂, h₁, h₂]
    have heq := hF (Prod.ext hf1 hhist)
    rcases Prod.mk.inj heq with ⟨rfl, hbc⟩
    rcases Prod.mk.inj hbc with ⟨rfl, _⟩
    exact hdiff rfl
  have h01 := hne false false false true rfl rfl (by decide)
  have h02 := hne false false true false rfl rfl (by decide)
  have h12 := hne false true true false rfl rfl (by decide)
  revert h01 h02 h12
  generalize (F (false, false, a₀)).2 = x
  generalize (F (false, true, a₀)).2 = y
  generalize (F (true, false, a₀)).2 = z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem reversible_nand_fanout_toffoli_witness :
    Function.Bijective nandFanoutToffoli ∧
    (∀ a b : Bool,
      (nandFanoutToffoli (a, b, true, false)).1 = fun _ => nandBool a b) ∧
    (nandFanoutToffoli (false, false, true, false)).2 ≠
      (nandFanoutToffoli (false, true, true, false)).2 ∧
    (nandFanoutToffoli (false, false, true, false)).2 ≠
      (nandFanoutToffoli (true, false, true, false)).2 ∧
    (nandFanoutToffoli (false, true, true, false)).2 ≠
      (nandFanoutToffoli (true, false, true, false)).2 ∧
    ((Finset.univ.filter (fun p : Bool × Bool => nandBool p.1 p.2 = true)).image
      (fun p : Bool × Bool => (nandFanoutToffoli (p.1, p.2, true, false)).2)).card = 3 := by
  have h123_inv : Function.Involutive toffoliOn123 := by
    rintro ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> rfl
  have h34_inv : Function.Involutive toffoliCopy34 := by
    rintro ⟨a, b, c, d⟩
    cases c <;> cases d <;> rfl
  let inv : (Fin 2 → Bool) × (Bool × Bool) → Bool × Bool × Bool × Bool :=
    fun ⟨y, a, b⟩ => toffoliOn123 (toffoliCopy34 (a, b, y 0, y 1))
  have hleft : ∀ s : Bool × Bool × Bool × Bool, inv (nandFanoutToffoli s) = s := by
    intro s
    rcases hs : toffoliCopy34 (toffoliOn123 s) with ⟨a', b', y₁, y₂⟩
    have hnf : nandFanoutToffoli s = (fun i => if i = 0 then y₁ else y₂, (a', b')) := by
      dsimp only [nandFanoutToffoli]
      rw [hs]
    rw [hnf]
    dsimp only [inv]
    have h0 : (if (0 : Fin 2) = 0 then y₁ else y₂) = y₁ := ite_eq_left rfl
    have h1 : (if (1 : Fin 2) = 0 then y₁ else y₂) = y₂ := ite_eq_right (by decide)
    rw [h0, h1, ← hs, h34_inv, h123_inv]
  have hright : ∀ t : (Fin 2 → Bool) × (Bool × Bool), nandFanoutToffoli (inv t) = t := by
    rintro ⟨y, a, b⟩
    have hcancel : toffoliCopy34 (toffoliOn123 (inv (y, a, b))) = (a, b, y 0, y 1) := by
      dsimp only [inv]
      rw [h123_inv, h34_inv]
    dsimp only [nandFanoutToffoli]
    rw [hcancel]
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl
  have hbij : Function.Bijective nandFanoutToffoli :=
    ⟨fun s₁ s₂ h => by rw [← hleft s₁, ← hleft s₂, h], fun t => ⟨inv t, hright t⟩⟩
  have hfan : ∀ a b : Bool,
      (nandFanoutToffoli (a, b, true, false)).1 = fun _ => nandBool a b := by
    intro a b
    funext i
    cases a <;> cases b <;> fin_cases i <;> rfl
  have hhist_id : ∀ p : Bool × Bool, (nandFanoutToffoli (p.1, p.2, true, false)).2 = p := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  have himg : (Finset.univ.filter (fun p : Bool × Bool => nandBool p.1 p.2 = true)).image
      (fun p : Bool × Bool => (nandFanoutToffoli (p.1, p.2, true, false)).2) =
      {(false, false), (false, true), (true, false)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hhist_id]
    cases a <;> cases b <;> simp [nandBool]
  refine ⟨hbij, hfan, ?_, ?_, ?_, ?_⟩
  · simp [nandFanoutToffoli, toffoliCopy34, toffoliOn123, PhysProof.toffoliGate]
  · simp [nandFanoutToffoli, toffoliCopy34, toffoliOn123, PhysProof.toffoliGate]
  · simp [nandFanoutToffoli, toffoliCopy34, toffoliOn123, PhysProof.toffoliGate]
  · rw [himg]
    simp

end ReversibleFanout

noncomputable section

section SymplecticFanout

def modeSymplecticForm {n : ℕ} (k : Fin n) (u v : PhaseSpace n) : ℝ :=
  u.2.ofLp k * v.1.ofLp k - v.2.ofLp k * u.1.ofLp k

def modeQ {n : ℕ} (k : Fin n) : PhaseSpace n :=
  sumToPhase (Pi.single (Sum.inl k : Fin n ⊕ Fin n) (1 : ℝ))

def modeP {n : ℕ} (k : Fin n) : PhaseSpace n :=
  sumToPhase (Pi.single (Sum.inr k : Fin n ⊕ Fin n) (1 : ℝ))

theorem canonicalSymplecticForm_eq_sum_modeSymplecticForm {n : ℕ} (u v : PhaseSpace n) :
    canonicalSymplecticForm u v = ∑ k : Fin n, modeSymplecticForm k u v := by
  rcases u with ⟨q₁, p₁⟩
  rcases v with ⟨q₂, p₂⟩
  simp only [canonicalSymplecticForm, modeSymplecticForm,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem symplectic_fanout_idler_action_law {n : ℕ}
    (T : PhaseSpace n →L[ℝ] PhaseSpace n)
    (hT : PreservesSymplecticForm T)
    (m₀ i j : Fin n) (hij : i ≠ j) :
    (modeSymplecticForm i (T (modeP m₀)) (T (modeQ m₀)) +
      modeSymplecticForm j (T (modeP m₀)) (T (modeQ m₀)) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j),
        modeSymplecticForm k (T (modeP m₀)) (T (modeQ m₀)) = 1) ∧
    ((∀ k : Fin n, k ≠ i → k ≠ j →
        0 ≤ modeSymplecticForm k (T (modeP m₀)) (T (modeQ m₀))) →
      modeSymplecticForm i (T (modeP m₀)) (T (modeQ m₀)) +
        modeSymplecticForm j (T (modeP m₀)) (T (modeQ m₀)) ≤ 1) ∧
    (1 < modeSymplecticForm i (T (modeP m₀)) (T (modeQ m₀)) +
        modeSymplecticForm j (T (modeP m₀)) (T (modeQ m₀)) →
      3 ≤ n ∧ ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧
        modeSymplecticForm k (T (modeP m₀)) (T (modeQ m₀)) < 0) := by
  let a : Fin n → ℝ := fun k => modeSymplecticForm k (T (modeP m₀)) (T (modeQ m₀))
  have hbase : canonicalSymplecticForm (modeP m₀) (modeQ m₀) = 1 := by
    rw [canonicalSymplecticForm_eq_dotProduct_canonicalJ, modeP, modeQ,
      phaseToSum_sumToPhase, phaseToSum_sumToPhase]
    simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
      canonicalJ, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq]
  have hsum1 : ∑ k : Fin n, a k = 1 := by
    dsimp only [a]
    rw [← canonicalSymplecticForm_eq_sum_modeSymplecticForm, hT, hbase]
  have hfilt : (Finset.univ.erase i).erase j =
      Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    tauto
  have hdecomp : a i + a j +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j), a k = 1 := by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) a (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase i) a hj_mem
    rw [hfilt] at h2
    linarith
  have hpart2 : (∀ k : Fin n, k ≠ i → k ≠ j → 0 ≤ a k) → a i + a j ≤ 1 := by
    intro hnn
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j), a k :=
      Finset.sum_nonneg fun k hk => by
        have hkm := (Finset.mem_filter.mp hk).2
        exact hnn k hkm.1 hkm.2
    linarith
  have hpart3 : 1 < a i + a j → 3 ≤ n ∧ ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ a k < 0 := by
    intro hgt
    have hex : ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ a k < 0 := by
      by_contra hno
      have hnn : ∀ k : Fin n, k ≠ i → k ≠ j → 0 ≤ a k := fun k hki hkj =>
        not_lt.mp fun hlt => hno ⟨k, hki, hkj, hlt⟩
      linarith [hpart2 hnn]
    obtain ⟨k, hki, hkj, hneg⟩ := hex
    have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hkj.symm]
      · simp [hij, hki.symm]
    have h3 : 3 ≤ n := by
      have hle := Finset.card_le_univ ({i, j, k} : Finset (Fin n))
      rw [hcard, Fintype.card_fin] at hle
      exact hle
    exact ⟨h3, k, hki, hkj, hneg⟩
  exact ⟨hdecomp, hpart2, hpart3⟩

def bogoliubovFanoutA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

def bogoliubovFanoutD : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => -1
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => 0
    | 2, 0 => -1
    | 2, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

def bogoliubovFanoutMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks bogoliubovFanoutA 0 0 bogoliubovFanoutD

theorem bogoliubov_three_mode_fanout_witness :
    IsSymplecticMatrix bogoliubovFanoutMatrix ∧
    PreservesSymplecticForm (matrixToPhaseCLM bogoliubovFanoutMatrix) ∧
    modeSymplecticForm (0 : Fin 3)
      (matrixToPhaseCLM bogoliubovFanoutMatrix (modeP (0 : Fin 3)))
      (matrixToPhaseCLM bogoliubovFanoutMatrix (modeQ (0 : Fin 3))) = 1 ∧
    modeSymplecticForm (1 : Fin 3)
      (matrixToPhaseCLM bogoliubovFanoutMatrix (modeP (0 : Fin 3)))
      (matrixToPhaseCLM bogoliubovFanoutMatrix (modeQ (0 : Fin 3))) = 1 ∧
    modeSymplecticForm (2 : Fin 3)
      (matrixToPhaseCLM bogoliubovFanoutMatrix (modeP (0 : Fin 3)))
      (matrixToPhaseCLM bogoliubovFanoutMatrix (modeQ (0 : Fin 3))) = -1 := by
  have hDA : bogoliubovFanoutD.transpose * bogoliubovFanoutA = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;>
      simp [bogoliubovFanoutA, bogoliubovFanoutD]
  have hAD : bogoliubovFanoutA.transpose * bogoliubovFanoutD = 1 := by
    have h := congrArg Matrix.transpose hDA
    simpa [Matrix.transpose_mul] using h
  have hsymp : IsSymplecticMatrix bogoliubovFanoutMatrix := by
    unfold IsSymplecticMatrix bogoliubovFanoutMatrix canonicalJ
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, zero_mul, mul_zero, mul_neg, neg_mul,
      mul_one, add_zero, zero_add, neg_zero, hDA, hAD]
  have hpres : PreservesSymplecticForm (matrixToPhaseCLM bogoliubovFanoutMatrix) :=
    (preservesSymplecticForm_matrixToPhaseCLM_iff bogoliubovFanoutMatrix).mpr hsymp
  have hQ : matrixToPhaseCLM bogoliubovFanoutMatrix (modeQ (0 : Fin 3)) =
      sumToPhase (Matrix.mulVec bogoliubovFanoutMatrix
        (Pi.single (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 3) (1 : ℝ))) := by
    change sumToPhase (Matrix.mulVec bogoliubovFanoutMatrix (phaseToSum (modeQ (0 : Fin 3)))) = _
    rw [modeQ, phaseToSum_sumToPhase]
  have hP : matrixToPhaseCLM bogoliubovFanoutMatrix (modeP (0 : Fin 3)) =
      sumToPhase (Matrix.mulVec bogoliubovFanoutMatrix
        (Pi.single (Sum.inr (0 : Fin 3) : Fin 3 ⊕ Fin 3) (1 : ℝ))) := by
    change sumToPhase (Matrix.mulVec bogoliubovFanoutMatrix (phaseToSum (modeP (0 : Fin 3)))) = _
    rw [modeP, phaseToSum_sumToPhase]
  have hval : ∀ k : Fin 3,
      modeSymplecticForm k
        (matrixToPhaseCLM bogoliubovFanoutMatrix (modeP (0 : Fin 3)))
        (matrixToPhaseCLM bogoliubovFanoutMatrix (modeQ (0 : Fin 3))) =
      bogoliubovFanoutD k 0 * bogoliubovFanoutA k 0 := by
    intro k
    rw [hP, hQ]
    simp only [modeSymplecticForm, sumToPhase, WithLp.ofLp_toLp,
      Matrix.mulVec_single_one, Matrix.col_apply, bogoliubovFanoutMatrix,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    ring
  refine ⟨hsymp, hpres, ?_, ?_, ?_⟩
  · rw [hval 0]
    simp [bogoliubovFanoutA, bogoliubovFanoutD]
  · rw [hval 1]
    simp [bogoliubovFanoutA, bogoliubovFanoutD]
  · rw [hval 2]
    simp [bogoliubovFanoutA, bogoliubovFanoutD]

end SymplecticFanout

section LinearizedTTWaveRestoration

def ttSuperposedGate (fA fB gA gB : Bool → ℝ → ℝ) (fBias gBias : ℝ → ℝ)
    (a b : Bool) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  ttPlaneWave (fun u => fA a u + fB b u + fBias u) (fun u => gA a u + gB b u + gBias u)

def ttTidalR11 (fA fB gA gB : Bool → ℝ → ℝ) (fBias gBias : ℝ → ℝ)
    (x : Fin 4 → ℝ) (a b : Bool) : ℝ :=
  deriv (fun ε => loweredRiemann
    (perturbedMetric (ttSuperposedGate fA fB gA gB fBias gBias a b) ε) 0 1 0 1 x) 0

def ttTidalR22 (fA fB gA gB : Bool → ℝ → ℝ) (fBias gBias : ℝ → ℝ)
    (x : Fin 4 → ℝ) (a b : Bool) : ℝ :=
  deriv (fun ε => loweredRiemann
    (perturbedMetric (ttSuperposedGate fA fB gA gB fBias gBias a b) ε) 0 2 0 2 x) 0

def ttTidalR12 (fA fB gA gB : Bool → ℝ → ℝ) (fBias gBias : ℝ → ℝ)
    (x : Fin 4 → ℝ) (a b : Bool) : ℝ :=
  deriv (fun ε => loweredRiemann
    (perturbedMetric (ttSuperposedGate fA fB gA gB fBias gBias a b) ε) 0 1 0 2 x) 0

private lemma deriv2_add_three {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) (u : ℝ) :
    deriv (deriv (fun t => f₁ t + f₂ t + f₃ t)) u =
      deriv (deriv f₁) u + deriv (deriv f₂) u + deriv (deriv f₃) u := by
  have hd1 : deriv (fun t => f₁ t + f₂ t + f₃ t) =
      fun t => deriv f₁ t + deriv f₂ t + deriv f₃ t := by
    funext t
    have d1 : HasDerivAt f₁ (deriv f₁ t) t := (h₁.differentiable (by simp) t).hasDerivAt
    have d2 : HasDerivAt f₂ (deriv f₂ t) t := (h₂.differentiable (by simp) t).hasDerivAt
    have d3 : HasDerivAt f₃ (deriv f₃ t) t := (h₃.differentiable (by simp) t).hasDerivAt
    exact ((d1.fun_add d2).fun_add d3).deriv
  have hd1_c : ContDiff ℝ ∞ (deriv f₁) := contDiff_deriv_infty_gw h₁
  have hd2_c : ContDiff ℝ ∞ (deriv f₂) := contDiff_deriv_infty_gw h₂
  have hd3_c : ContDiff ℝ ∞ (deriv f₃) := contDiff_deriv_infty_gw h₃
  rw [hd1]
  have e1 : HasDerivAt (deriv f₁) (deriv (deriv f₁) u) u :=
    (hd1_c.differentiable (by simp) u).hasDerivAt
  have e2 : HasDerivAt (deriv f₂) (deriv (deriv f₂) u) u :=
    (hd2_c.differentiable (by simp) u).hasDerivAt
  have e3 : HasDerivAt (deriv f₃) (deriv (deriv f₃) u) u :=
    (hd3_c.differentiable (by simp) u).hasDerivAt
  exact ((e1.fun_add e2).fun_add e3).deriv

theorem linearized_gr_tt_superposition_restoration_obstruction
    {fA fB gA gB : Bool → ℝ → ℝ} {fBias gBias : ℝ → ℝ}
    (hfA : ∀ a : Bool, ContDiff ℝ ∞ (fA a))
    (hfB : ∀ b : Bool, ContDiff ℝ ∞ (fB b))
    (hfBias : ContDiff ℝ ∞ fBias)
    (hgA : ∀ a : Bool, ContDiff ℝ ∞ (gA a))
    (hgB : ∀ b : Bool, ContDiff ℝ ∞ (gB b))
    (hgBias : ContDiff ℝ ∞ gBias)
    (x : Fin 4 → ℝ) :
    (∀ (a b : Bool) (μ ν : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix
        (perturbedMetric (ttSuperposedGate fA fB gA gB fBias gBias a b) ε) x μ ν) 0 0) ∧
    (ttTidalR11 fA fB gA gB fBias gBias x false false +
        ttTidalR11 fA fB gA gB fBias gBias x true true =
      ttTidalR11 fA fB gA gB fBias gBias x false true +
        ttTidalR11 fA fB gA gB fBias gBias x true false) ∧
    (ttTidalR22 fA fB gA gB fBias gBias x false false +
        ttTidalR22 fA fB gA gB fBias gBias x true true =
      ttTidalR22 fA fB gA gB fBias gBias x false true +
        ttTidalR22 fA fB gA gB fBias gBias x true false) ∧
    (ttTidalR12 fA fB gA gB fBias gBias x false false +
        ttTidalR12 fA fB gA gB fBias gBias x true true =
      ttTidalR12 fA fB gA gB fBias gBias x false true +
        ttTidalR12 fA fB gA gB fBias gBias x true false) ∧
    (∀ A δ : ℝ,
      (∀ a b : Bool,
        |ttTidalR11 fA fB gA gB fBias gBias x a b - (if nandBool a b then A else -A)| ≤ δ) →
      A ≤ 2 * δ) ∧
    ¬ (0 < ttTidalR11 fA fB gA gB fBias gBias x false true ∧
      0 < ttTidalR11 fA fB gA gB fBias gBias x true false ∧
      ttTidalR11 fA fB gA gB fBias gBias x false false < 0 ∧
      ttTidalR11 fA fB gA gB fBias gBias x true true < 0) ∧
    ¬ (ttTidalR11 fA fB gA gB fBias gBias x false true < 0 ∧
      ttTidalR11 fA fB gA gB fBias gBias x true false < 0 ∧
      0 < ttTidalR11 fA fB gA gB fBias gBias x false false ∧
      0 < ttTidalR11 fA fB gA gB fBias gBias x true true) := by
  set R₁₁ : Bool → Bool → ℝ := ttTidalR11 fA fB gA gB fBias gBias x
  set R₂₂ : Bool → Bool → ℝ := ttTidalR22 fA fB gA gB fBias gBias x
  set R₁₂ : Bool → Bool → ℝ := ttTidalR12 fA fB gA gB fBias gBias x
  have hfSum : ∀ a b : Bool, ContDiff ℝ ∞ (fun u => fA a u + fB b u + fBias u) := fun a b =>
    ((hfA a).add (hfB b)).add hfBias
  have hgSum : ∀ a b : Bool, ContDiff ℝ ∞ (fun u => gA a u + gB b u + gBias u) := fun a b =>
    ((hgA a).add (hgB b)).add hgBias
  have heinst : ∀ (a b : Bool) (μ ν : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix
        (perturbedMetric (ttSuperposedGate fA fB gA gB fBias gBias a b) ε) x μ ν) 0 0 :=
    fun a b μ ν => (ttPlaneWave_linearized_vacuum_einstein (hfSum a b) (hgSum a b) x μ ν).2
  have hR11 : ∀ a b : Bool,
      R₁₁ a b = -(1 / 2) * (deriv (deriv (fA a)) (x 0 - x 3) +
        deriv (deriv (fB b)) (x 0 - x 3) + deriv (deriv fBias) (x 0 - x 3)) := by
    intro a b
    have ht := (ttPlaneWave_tidal_quadrupole (hfSum a b) (hgSum a b) x).1.deriv
    rw [deriv2_add_three (hfA a) (hfB b) hfBias] at ht
    exact ht
  have hR22 : ∀ a b : Bool,
      R₂₂ a b = (1 / 2) * (deriv (deriv (fA a)) (x 0 - x 3) +
        deriv (deriv (fB b)) (x 0 - x 3) + deriv (deriv fBias) (x 0 - x 3)) := by
    intro a b
    have ht := (ttPlaneWave_tidal_quadrupole (hfSum a b) (hgSum a b) x).2.1.deriv
    rw [deriv2_add_three (hfA a) (hfB b) hfBias] at ht
    exact ht
  have hR12 : ∀ a b : Bool,
      R₁₂ a b = -(1 / 2) * (deriv (deriv (gA a)) (x 0 - x 3) +
        deriv (deriv (gB b)) (x 0 - x 3) + deriv (deriv gBias) (x 0 - x 3)) := by
    intro a b
    have ht := (ttPlaneWave_tidal_quadrupole (hfSum a b) (hgSum a b) x).2.2.1.deriv
    rw [deriv2_add_three (hgA a) (hgB b) hgBias] at ht
    exact ht
  have hpar11 : R₁₁ false false + R₁₁ true true = R₁₁ false true + R₁₁ true false := by
    rw [hR11, hR11, hR11, hR11]
    ring
  have hpar22 : R₂₂ false false + R₂₂ true true = R₂₂ false true + R₂₂ true false := by
    rw [hR22, hR22, hR22, hR22]
    ring
  have hpar12 : R₁₂ false false + R₁₂ true true = R₁₂ false true + R₁₂ true false := by
    rw [hR12, hR12, hR12, hR12]
    ring
  refine ⟨heinst, hpar11, hpar22, hpar12, ?_, ?_, ?_⟩
  · intro A δ hδ
    have h00 := abs_le.mp (hδ false false)
    have h01 := abs_le.mp (hδ false true)
    have h10 := abs_le.mp (hδ true false)
    have h11 := abs_le.mp (hδ true true)
    simp [nandBool] at h00 h01 h10 h11
    linarith [hpar11, h00.2, h11.2, h01.1, h10.1]
  · rintro ⟨h01, h10, h00, h11⟩
    linarith
  · rintro ⟨h01, h10, h00, h11⟩
    linarith

def sinusoidalInputProfile (A k : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  (if b then -A else A) * Real.cos (k * u)

def sinusoidalBiasProfile (A k u : ℝ) : ℝ :=
  A * Real.cos (k * u)

def sinusoidalZeroProfile : Bool → ℝ → ℝ :=
  fun _ _ => 0

def sinusoidalTTGate (A k : ℝ) :
    Bool → Bool → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  ttSuperposedGate (sinusoidalInputProfile A k) (sinusoidalInputProfile A k)
    sinusoidalZeroProfile sinusoidalZeroProfile (sinusoidalBiasProfile A k) (fun _ => 0)

theorem linearized_gr_tt_nand_sign_witness {A k : ℝ} (hA : 0 < A) (hk : k ≠ 0) :
    0 < A * k ^ 2 / 2 ∧
    (∀ a : Bool, ContDiff ℝ ∞ (sinusoidalInputProfile A k a)) ∧
    ContDiff ℝ ∞ (sinusoidalBiasProfile A k) ∧
    (∀ (a : Bool) (u : ℝ),
      sinusoidalInputProfile A k a u = (if a then -A else A) * Real.cos (k * u)) ∧
    (∀ (a b : Bool) (x : Fin 4 → ℝ) (μ ν : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix
        (perturbedMetric (sinusoidalTTGate A k a b) ε) x μ ν) 0 0) ∧
    deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k false false) ε) 0 1 0 1 0) 0 =
      3 * (A * k ^ 2 / 2) ∧
    deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k false true) ε) 0 1 0 1 0) 0 =
      A * k ^ 2 / 2 ∧
    deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k true false) ε) 0 1 0 1 0) 0 =
      A * k ^ 2 / 2 ∧
    deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k true true) ε) 0 1 0 1 0) 0 =
      -(A * k ^ 2 / 2) ∧
    0 < deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k false false) ε) 0 1 0 1 0) 0 ∧
    0 < deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k false true) ε) 0 1 0 1 0) 0 ∧
    0 < deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k true false) ε) 0 1 0 1 0) 0 ∧
    deriv (fun ε => loweredRiemann
      (perturbedMetric (sinusoidalTTGate A k true true) ε) 0 1 0 1 0) 0 < 0 ∧
    (∀ a b : Bool,
      |deriv (fun ε => loweredRiemann
        (perturbedMetric (sinusoidalTTGate A k a b) ε) 0 1 0 1 0) 0 -
        (if nandBool a b then 2 * (A * k ^ 2 / 2) else -(2 * (A * k ^ 2 / 2)))| =
        A * k ^ 2 / 2) := by
  let R : Bool → Bool → ℝ := fun a b =>
    deriv (fun ε => loweredRiemann (perturbedMetric (sinusoidalTTGate A k a b) ε) 0 1 0 1 0) 0
  set c : ℝ := A * k ^ 2 / 2
  have hcos_smooth : ∀ B : ℝ, ContDiff ℝ ∞ (fun u : ℝ => B * Real.cos (k * u)) := fun B =>
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hcos_d2 : ∀ (B u : ℝ),
      deriv (deriv (fun t : ℝ => B * Real.cos (k * t))) u = -(B * k ^ 2 * Real.cos (k * u)) := by
    intro B u
    have hd1 : deriv (fun t : ℝ => B * Real.cos (k * t)) =
        fun t => -(B * k * Real.sin (k * t)) := by
      funext t
      have h1 : HasDerivAt (fun s : ℝ => k * s) (k * 1) t := (hasDerivAt_id t).const_mul k
      have h2 := (h1.cos).const_mul B
      rw [h2.deriv]
      ring
    rw [hd1]
    have h1 : HasDerivAt (fun s : ℝ => k * s) (k * 1) u := (hasDerivAt_id u).const_mul k
    have h2 := ((h1.sin).const_mul (B * k)).fun_neg
    rw [h2.deriv]
    ring
  let coeff : Bool → Bool → ℝ := fun a b =>
    (if a then -A else A) + (if b then -A else A) + A
  have hfeq : ∀ a b : Bool,
      (fun u => sinusoidalInputProfile A k a u + sinusoidalInputProfile A k b u +
        sinusoidalBiasProfile A k u) = fun u => coeff a b * Real.cos (k * u) :=
    fun a b => funext fun u => by
      dsimp [sinusoidalInputProfile, sinusoidalBiasProfile, coeff]
      ring
  have hgeq : ∀ a b : Bool,
      (fun u => sinusoidalZeroProfile a u + sinusoidalZeroProfile b u +
        (fun _ : ℝ => (0 : ℝ)) u) = fun _ => 0 :=
    fun a b => funext fun u => by simp [sinusoidalZeroProfile]
  have hfA_sm : ∀ a : Bool, ContDiff ℝ ∞ (sinusoidalInputProfile A k a) :=
    fun a => hcos_smooth _
  have hfBias_sm : ContDiff ℝ ∞ (sinusoidalBiasProfile A k) := hcos_smooth A
  have hfSum : ∀ a b : Bool, ContDiff ℝ ∞
      (fun u => sinusoidalInputProfile A k a u + sinusoidalInputProfile A k b u +
        sinusoidalBiasProfile A k u) := fun a b => by
    rw [hfeq a b]
    exact hcos_smooth (coeff a b)
  have hgSum : ∀ a b : Bool, ContDiff ℝ ∞
      (fun u => sinusoidalZeroProfile a u + sinusoidalZeroProfile b u +
        (fun _ : ℝ => (0 : ℝ)) u) := fun a b => by
    rw [hgeq a b]
    exact contDiff_const
  have heinst : ∀ (a b : Bool) (x : Fin 4 → ℝ) (μ ν : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix
        (perturbedMetric (sinusoidalTTGate A k a b) ε) x μ ν) 0 0 :=
    fun a b x μ ν => (ttPlaneWave_linearized_vacuum_einstein (hfSum a b) (hgSum a b) x μ ν).2
  have hR_eq : ∀ a b : Bool, R a b = coeff a b * k ^ 2 / 2 := by
    intro a b
    have ht := (ttPlaneWave_tidal_quadrupole (hfSum a b) (hgSum a b) (0 : Fin 4 → ℝ)).1.deriv
    change R a b = -(1 / 2) * deriv (deriv (fun u =>
      sinusoidalInputProfile A k a u + sinusoidalInputProfile A k b u +
        sinusoidalBiasProfile A k u)) ((0 : Fin 4 → ℝ) 0 - (0 : Fin 4 → ℝ) 3) at ht
    rw [ht, hfeq a b, hcos_d2]
    simp only [Pi.zero_apply, sub_self, mul_zero, Real.cos_zero, mul_one]
    ring
  have hc_pos : 0 < c := div_pos (mul_pos hA (sq_pos_of_ne_zero hk)) two_pos
  have h00 : R false false = 3 * c := by
    rw [hR_eq]
    simp [coeff, c]
    ring
  have h01 : R false true = c := by
    rw [hR_eq]
    simp [coeff, c]
  have h10 : R true false = c := by
    rw [hR_eq]
    simp [coeff, c]
  have h11 : R true true = -c := by
    rw [hR_eq]
    simp [coeff, c]
    ring
  refine ⟨hc_pos, hfA_sm, hfBias_sm, fun _ _ => rfl, heinst, h00, h01, h10, h11,
    show 0 < R false false by linarith, show 0 < R false true by linarith,
    show 0 < R true false by linarith, show R true true < 0 by linarith, ?_⟩
  intro a b
  change |R a b - (if nandBool a b then 2 * c else -(2 * c))| = c
  cases a <;> cases b
  · rw [h00, show (if nandBool false false then 2 * c else -(2 * c)) = 2 * c by simp [nandBool],
      show 3 * c - 2 * c = c by ring, abs_of_pos hc_pos]
  · rw [h01, show (if nandBool false true then 2 * c else -(2 * c)) = 2 * c by simp [nandBool],
      show c - 2 * c = -c by ring, abs_neg, abs_of_pos hc_pos]
  · rw [h10, show (if nandBool true false then 2 * c else -(2 * c)) = 2 * c by simp [nandBool],
      show c - 2 * c = -c by ring, abs_neg, abs_of_pos hc_pos]
  · rw [h11, show (if nandBool true true then 2 * c else -(2 * c)) = -(2 * c) by simp [nandBool],
      show -c - -(2 * c) = c by ring, abs_of_pos hc_pos]

end LinearizedTTWaveRestoration

section VacuumShearCaustic

def constantShearExpansion (σ₀ l : ℝ) : ℝ :=
  -Real.sqrt (2 * σ₀) * Real.tan (Real.sqrt (σ₀ / 2) * l)

theorem vacuum_null_shear_caustic_bound {L₀ L σ₀ : ℝ}
    (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hσ₀ : 0 < σ₀)
    {θ σSq : ℝ → ℝ}
    (hray : NullRaychaudhuriOn 2 (Icc 0 L) θ σSq (fun _ => 0))
    (hθ0 : θ 0 ≤ 0)
    (hσ : ∀ l ∈ Icc 0 L₀, σ₀ ≤ σSq l) :
    θ L₀ ≤ θ 0 - σ₀ * L₀ ∧
    θ L₀ < 0 ∧
    (σ₀ * L₀) * (L - L₀) < 2 := by
  let g : ℝ → ℝ := fun l => θ l + σ₀ * l
  have hg_deriv : ∀ l ∈ Icc 0 L₀,
      HasDerivAt g (-(θ l ^ 2 / ((2 : ℕ) : ℝ)) - σSq l - 0 + σ₀) l := by
    intro l hl
    have hlL : l ∈ Icc 0 L := ⟨hl.1, hl.2.trans hL⟩
    have hlin : HasDerivAt (fun s : ℝ => σ₀ * s) σ₀ l := by
      simpa using (hasDerivAt_id l).const_mul σ₀
    exact (hray.ode l hlL).fun_add hlin
  have hg_cont : ContinuousOn g (Icc 0 L₀) :=
    fun l hl => (hg_deriv l hl).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Icc 0 L₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L₀) hg_cont
      (fun l hl => (hg_deriv l (interior_subset hl)).hasDerivWithinAt) ?_
    intro l hl
    have hmem : l ∈ Icc 0 L₀ := interior_subset hl
    have hsq : 0 ≤ θ l ^ 2 / ((2 : ℕ) : ℝ) := div_nonneg (sq_nonneg _) (by positivity)
    have hσl : σ₀ ≤ σSq l := hσ l hmem
    linarith
  have hgle : g L₀ ≤ g 0 := hg_anti (left_mem_Icc.2 hL₀.le) (right_mem_Icc.2 hL₀.le) hL₀.le
  have hθL₀_le : θ L₀ ≤ θ 0 - σ₀ * L₀ := by
    dsimp [g] at hgle
    linarith
  have hprod_pos : 0 < σ₀ * L₀ := mul_pos hσ₀ hL₀
  have hθL₀_neg : θ L₀ < 0 := by linarith
  let θ₁ : ℝ → ℝ := fun s => θ (L₀ + s)
  let σSq₁ : ℝ → ℝ := fun s => σSq (L₀ + s)
  have hshift : NullRaychaudhuriOn 2 (Icc 0 (L - L₀)) θ₁ σSq₁ (fun _ => 0) := by
    refine ⟨hray.dim_pos, ?_, ?_⟩
    · intro s hs
      have hmem : L₀ + s ∈ Icc 0 L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hray.ode (L₀ + s) hmem).comp_const_add L₀
    · intro s hs
      have hmem : L₀ + s ∈ Icc 0 L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hray.shear_nonneg (L₀ + s) hmem
  have hθ₁0 : θ₁ 0 < 0 := by simpa [θ₁] using hθL₀_neg
  have hpen : (-θ₁ 0) * (L - L₀) < 2 := by
    have h := (penrose_caustic_strict_bound (sub_nonneg.2 hL) hshift
      (fun _ _ => le_rfl) hθ₁0).2.1
    simpa using h
  have hneg_ge : σ₀ * L₀ ≤ -θ₁ 0 := by
    dsimp [θ₁]
    rw [add_zero]
    linarith
  have hprod_le : (σ₀ * L₀) * (L - L₀) ≤ (-θ₁ 0) * (L - L₀) :=
    mul_le_mul_of_nonneg_right hneg_ge (sub_nonneg.2 hL)
  exact ⟨hθL₀_le, hθL₀_neg, lt_of_le_of_lt hprod_le hpen⟩

theorem vacuum_null_constant_shear_witness {σ₀ L : ℝ}
    (hσ₀ : 0 < σ₀) (hL : 0 < L)
    (hbound : Real.sqrt (σ₀ / 2) * L < Real.pi / 2) :
    NullRaychaudhuriOn 2 (Icc 0 L) (constantShearExpansion σ₀) (fun _ => σ₀) (fun _ => 0) ∧
    constantShearExpansion σ₀ 0 = 0 ∧
    constantShearExpansion σ₀ L < 0 := by
  set w : ℝ := Real.sqrt (σ₀ / 2)
  set a : ℝ := Real.sqrt (2 * σ₀)
  have hbw : w * L < Real.pi / 2 := hbound
  have hw_pos : 0 < w := Real.sqrt_pos.2 (div_pos hσ₀ two_pos)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (mul_pos two_pos hσ₀)
  have ha_sq : a ^ 2 = 2 * σ₀ := Real.sq_sqrt (mul_pos two_pos hσ₀).le
  have haw : a * w = σ₀ := by
    dsimp [a, w]
    rw [← Real.sqrt_mul (mul_pos two_pos hσ₀).le]
    have heq : 2 * σ₀ * (σ₀ / 2) = σ₀ ^ 2 := by ring
    rw [heq, Real.sqrt_sq hσ₀.le]
  have hcos_pos : ∀ l ∈ Icc 0 L, 0 < Real.cos (w * l) := by
    intro l hl
    have hlo : -(Real.pi / 2) < w * l := by
      have hnn : 0 ≤ w * l := mul_nonneg hw_pos.le hl.1
      linarith [Real.pi_pos]
    have hhi : w * l < Real.pi / 2 := by
      have hle : w * l ≤ w * L := mul_le_mul_of_nonneg_left hl.2 hw_pos.le
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
  have hray : NullRaychaudhuriOn 2 (Icc 0 L)
      (constantShearExpansion σ₀) (fun _ => σ₀) (fun _ => 0) := by
    refine ⟨by norm_num, ?_, fun _ _ => hσ₀.le⟩
    intro l hl
    have hcn : Real.cos (w * l) ≠ 0 := (hcos_pos l hl).ne'
    have hlin : HasDerivAt (fun s : ℝ => w * s) w l := by
      simpa using (hasDerivAt_id l).const_mul w
    have htan := (Real.hasDerivAt_tan hcn).comp l hlin
    have hθd := htan.const_mul (-a)
    refine hθd.congr_deriv ?_
    have hsin2 : Real.sin (w * l) ^ 2 = 1 - Real.cos (w * l) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (w * l)]
    have hθl : constantShearExpansion σ₀ l = -a * (Real.sin (w * l) / Real.cos (w * l)) := by
      dsimp [constantShearExpansion]
      rw [Real.tan_eq_sin_div_cos]
    have hmul : ∀ d : ℝ, -a * (d * w) = -σ₀ * d := fun d => by
      rw [← haw]
      ring
    rw [hθl, hmul, mul_pow, neg_sq, div_pow, ha_sq, hsin2]
    push_cast
    field_simp [hcn]
    ring
  have hθ0 : constantShearExpansion σ₀ 0 = 0 := by simp [constantShearExpansion]
  have hθL : constantShearExpansion σ₀ L < 0 := by
    have hsin_pos : 0 < Real.sin (w * L) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hw_pos hL) (by linarith [Real.pi_pos, hbw])
    have hcosL_pos : 0 < Real.cos (w * L) := hcos_pos L (right_mem_Icc.2 hL.le)
    have htan_pos : 0 < Real.tan (w * L) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos hsin_pos hcosL_pos
    change -a * Real.tan (w * L) < 0
    exact mul_neg_of_neg_of_pos (neg_lt_zero.2 ha_pos) htan_pos
  exact ⟨hray, hθ0, hθL⟩

end VacuumShearCaustic

end

assert_no_sorry reversible_fanout_fiber_injection
assert_no_sorry reversible_nand_fanout_history_lower_bound
assert_no_sorry reversible_nand_fanout_no_one_bit_history
assert_no_sorry reversible_nand_fanout_toffoli_witness
assert_no_sorry canonicalSymplecticForm_eq_sum_modeSymplecticForm
assert_no_sorry symplectic_fanout_idler_action_law
assert_no_sorry bogoliubov_three_mode_fanout_witness
assert_no_sorry linearized_gr_tt_superposition_restoration_obstruction
assert_no_sorry linearized_gr_tt_nand_sign_witness
assert_no_sorry vacuum_null_shear_caustic_bound
assert_no_sorry vacuum_null_constant_shear_witness

assert_pure_kernel reversible_fanout_fiber_injection
assert_pure_kernel reversible_nand_fanout_history_lower_bound
assert_pure_kernel reversible_nand_fanout_no_one_bit_history
assert_pure_kernel reversible_nand_fanout_toffoli_witness
assert_pure_kernel canonicalSymplecticForm_eq_sum_modeSymplecticForm
assert_pure_kernel symplectic_fanout_idler_action_law
assert_pure_kernel bogoliubov_three_mode_fanout_witness
assert_pure_kernel linearized_gr_tt_superposition_restoration_obstruction
assert_pure_kernel linearized_gr_tt_nand_sign_witness
assert_pure_kernel vacuum_null_shear_caustic_bound
assert_pure_kernel vacuum_null_constant_shear_witness

assert_statement_coupled reversible_fanout_fiber_injection
  [Function.Injective, Fintype.card]
assert_statement_coupled reversible_nand_fanout_history_lower_bound
  [Function.Injective, nandBool, Fintype.card]
assert_statement_coupled reversible_nand_fanout_no_one_bit_history
  [Function.Injective, nandBool]
assert_statement_coupled reversible_nand_fanout_toffoli_witness
  [Function.Bijective, nandFanoutToffoli, nandBool]
assert_statement_coupled canonicalSymplecticForm_eq_sum_modeSymplecticForm
  [canonicalSymplecticForm, modeSymplecticForm, PhaseSpace]
assert_statement_coupled symplectic_fanout_idler_action_law
  [PreservesSymplecticForm, modeSymplecticForm, modeP, modeQ, PhaseSpace]
assert_statement_coupled bogoliubov_three_mode_fanout_witness
  [IsSymplecticMatrix, bogoliubovFanoutMatrix, PreservesSymplecticForm,
   matrixToPhaseCLM, modeSymplecticForm, modeP, modeQ]
assert_statement_coupled linearized_gr_tt_superposition_restoration_obstruction
  [ttSuperposedGate, einsteinMatrix, perturbedMetric,
   ttTidalR11, ttTidalR22, ttTidalR12, nandBool]
assert_statement_coupled linearized_gr_tt_nand_sign_witness
  [sinusoidalTTGate, sinusoidalInputProfile, sinusoidalBiasProfile, Real.cos,
   einsteinMatrix, perturbedMetric, loweredRiemann, nandBool]
assert_statement_coupled vacuum_null_shear_caustic_bound
  [NullRaychaudhuriOn]
assert_statement_coupled vacuum_null_constant_shear_witness
  [NullRaychaudhuriOn, constantShearExpansion, Real.sqrt, Real.pi]

end PhysProof.Physics.Gravity.GravitationalFanoutObstructions
