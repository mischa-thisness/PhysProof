import PhysProof.Util.AssertPureKernel

/-! Pure-Peano Landauer Erasure Certificates — Zero-Mathlib constructive finite pigeonhole and fiber-multiplicity bath lower bounds for irreversible gates. -/

namespace PhysProof.InformationThermodynamics.LandauerErasureCert

theorem pigeonhole_nat (n : Nat) :
    ∀ (m : Nat) (f : Nat → Nat),
      (∀ i, i < m → f i < n) →
      (∀ i j, i < m → j < m → f i = f j → i = j) →
      m ≤ n := by
  induction n with
  | zero =>
    intro m f hlt _
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m' => exact False.elim (Nat.not_lt_zero (f 0) (hlt 0 (Nat.zero_lt_succ m')))
  | succ n ih =>
    intro m f hlt hinj
    cases m with
    | zero => exact Nat.zero_le (n + 1)
    | succ m' =>
      let g : Nat → Nat := fun i => if f i = n then f m' else f i
      have hglt : ∀ i, i < m' → g i < n := by
        intro i hi
        have him : i < m' + 1 := Nat.lt_succ_of_lt hi
        have hfm : f m' < n + 1 := hlt m' (Nat.lt_succ_self m')
        have hfi : f i < n + 1 := hlt i him
        dsimp only [g]
        split
        · rename_i heq
          have hne : f m' ≠ n := by
            intro hm
            have hidx : i = m' := hinj i m' him (Nat.lt_succ_self m') (heq.trans hm.symm)
            omega
          omega
        · rename_i hne
          omega
      have hginj : ∀ i j, i < m' → j < m' → g i = g j → i = j := by
        intro i j hi hj hge
        have him : i < m' + 1 := Nat.lt_succ_of_lt hi
        have hjm : j < m' + 1 := Nat.lt_succ_of_lt hj
        dsimp only [g] at hge
        split at hge
        · rename_i hfi
          split at hge
          · rename_i hfj
            exact hinj i j him hjm (hfi.trans hfj.symm)
          · have hjm' : m' = j := hinj m' j (Nat.lt_succ_self m') hjm hge
            omega
        · split at hge
          · have him' : i = m' := hinj i m' him (Nat.lt_succ_self m') hge
            omega
          · exact hinj i j him hjm hge
      exact Nat.succ_le_succ (ih m' g hglt hginj)

def fiberIndicesAux (T : List Nat) (y : Nat) (offset : Nat) : List Nat :=
  match T with
  | [] => []
  | v :: vs =>
    if v = y then offset :: fiberIndicesAux vs y (offset + 1)
    else fiberIndicesAux vs y (offset + 1)

def fiberIndices (T : List Nat) (y : Nat) : List Nat :=
  fiberIndicesAux T y 0

def fiberCount (T : List Nat) (y : Nat) : Nat :=
  (fiberIndices T y).length

def ReversibleGateEmbedding (T : List Nat) (bIn bOut : Nat) : Prop :=
  ∃ phi : Nat → Nat → Nat,
    (∀ i b, i < T.length → b < bIn → phi i b < bOut) ∧
    (∀ i₁ b₁ i₂ b₂,
      i₁ < T.length → b₁ < bIn → i₂ < T.length → b₂ < bIn →
      T.getD i₁ 0 = T.getD i₂ 0 →
      phi i₁ b₁ = phi i₂ b₂ →
      i₁ = i₂ ∧ b₁ = b₂)

private theorem fiberIndicesAux_spec (T : List Nat) (y offset : Nat) :
    ∀ k, k < (fiberIndicesAux T y offset).length →
      let idx := (fiberIndicesAux T y offset).getD k 0
      offset ≤ idx ∧ idx < offset + T.length ∧ T.getD (idx - offset) 0 = y := by
  induction T generalizing offset with
  | nil =>
    intro k hk
    exact False.elim (Nat.not_lt_zero k hk)
  | cons v vs ih =>
    intro k hk
    dsimp only [fiberIndicesAux] at hk ⊢
    split at hk
    · rename_i hvy
      simp only [hvy, ↓reduceIte]
      cases k with
      | zero =>
        refine ⟨by simp only [List.getD_cons_zero]; exact Nat.le_refl offset, ?_, ?_⟩
        · simp only [List.length_cons, List.getD_cons_zero]; omega
        · simp [Nat.sub_self]
      | succ k' =>
        have hk' : k' < (fiberIndicesAux vs y (offset + 1)).length := by
          simpa [List.length_cons] using hk
        have hrec := ih (offset + 1) k' hk'
        dsimp only at hrec ⊢
        simp only [List.getD_cons_succ]
        have hgt : offset < (fiberIndicesAux vs y (offset + 1)).getD k' 0 := by omega
        refine ⟨by omega, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · have hsub : (fiberIndicesAux vs y (offset + 1)).getD k' 0 - offset =
              ((fiberIndicesAux vs y (offset + 1)).getD k' 0 - (offset + 1)) + 1 := by omega
          rw [hsub]
          simpa [List.getD_cons_succ] using hrec.2.2
    · rename_i hvy
      simp only [hvy, ↓reduceIte]
      have hrec := ih (offset + 1) k hk
      dsimp only at hrec ⊢
      refine ⟨by omega, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · have hsub : (fiberIndicesAux vs y (offset + 1)).getD k 0 - offset =
            ((fiberIndicesAux vs y (offset + 1)).getD k 0 - (offset + 1)) + 1 := by omega
        rw [hsub]
        simpa [List.getD_cons_succ] using hrec.2.2

private theorem fiberIndicesAux_strictMono (T : List Nat) (y offset : Nat) :
    ∀ k₁ k₂, k₁ < k₂ → k₂ < (fiberIndicesAux T y offset).length →
      (fiberIndicesAux T y offset).getD k₁ 0 < (fiberIndicesAux T y offset).getD k₂ 0 := by
  induction T generalizing offset with
  | nil =>
    intro _ k₂ _ hk₂
    exact False.elim (Nat.not_lt_zero k₂ hk₂)
  | cons v vs ih =>
    intro k₁ k₂ hlt hk₂
    dsimp only [fiberIndicesAux] at hk₂ ⊢
    split at hk₂
    · rename_i hvy
      simp only [hvy, ↓reduceIte]
      cases k₂ with
      | zero => exact False.elim (Nat.not_lt_zero k₁ hlt)
      | succ k₂' =>
        have hk₂' : k₂' < (fiberIndicesAux vs y (offset + 1)).length := by
          simpa [List.length_cons] using hk₂
        cases k₁ with
        | zero =>
          have hspec := fiberIndicesAux_spec vs y (offset + 1) k₂' hk₂'
          dsimp only at hspec
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          omega
        | succ k₁' =>
          simp only [List.getD_cons_succ]
          exact ih (offset + 1) k₁' k₂' (Nat.lt_of_succ_lt_succ hlt) hk₂'
    · rename_i hvy
      simp only [hvy, ↓reduceIte]
      exact ih (offset + 1) k₁ k₂ hlt hk₂

private theorem fiberIndices_injective (T : List Nat) (y : Nat) {k₁ k₂ : Nat}
    (hk₁ : k₁ < (fiberIndices T y).length) (hk₂ : k₂ < (fiberIndices T y).length)
    (heq : (fiberIndices T y).getD k₁ 0 = (fiberIndices T y).getD k₂ 0) :
    k₁ = k₂ := by
  unfold fiberIndices at heq
  cases Nat.lt_trichotomy k₁ k₂ with
  | inl hlt =>
    have := fiberIndicesAux_strictMono T y 0 k₁ k₂ hlt hk₂
    omega
  | inr hrest =>
    cases hrest with
    | inl h => exact h
    | inr hgt =>
      have := fiberIndicesAux_strictMono T y 0 k₂ k₁ hgt hk₁
      omega

theorem landauer_fiber_bath_bound (T : List Nat) (y bIn bOut : Nat)
    (hRev : ReversibleGateEmbedding T bIn bOut) :
    fiberCount T y * bIn ≤ bOut := by
  cases bIn with
  | zero =>
    rw [Nat.mul_zero]
    exact Nat.zero_le bOut
  | succ bIn' =>
    let B := bIn' + 1
    have hBpos : 0 < B := Nat.zero_lt_succ bIn'
    cases hRev with
    | intro phi hphi =>
      let f : Nat → Nat := fun p =>
        phi ((fiberIndices T y).getD (p / B) 0) (p % B)
      apply pigeonhole_nat bOut (fiberCount T y * B) f
      · intro p hp
        have hk : p / B < (fiberIndices T y).length := (Nat.div_lt_iff_lt_mul hBpos).mpr hp
        have hb : p % B < B := Nat.mod_lt p hBpos
        have hspec := fiberIndicesAux_spec T y 0 (p / B) hk
        dsimp only at hspec
        have hltT : (fiberIndices T y).getD (p / B) 0 < T.length := by
          simpa [fiberIndices, Nat.zero_add] using hspec.2.1
        exact hphi.1 _ _ hltT hb
      · intro p₁ p₂ hp₁ hp₂ hfeq
        have hk₁ : p₁ / B < (fiberIndices T y).length := (Nat.div_lt_iff_lt_mul hBpos).mpr hp₁
        have hk₂ : p₂ / B < (fiberIndices T y).length := (Nat.div_lt_iff_lt_mul hBpos).mpr hp₂
        have hb₁ : p₁ % B < B := Nat.mod_lt p₁ hBpos
        have hb₂ : p₂ % B < B := Nat.mod_lt p₂ hBpos
        have hs₁ := fiberIndicesAux_spec T y 0 (p₁ / B) hk₁
        have hs₂ := fiberIndicesAux_spec T y 0 (p₂ / B) hk₂
        dsimp only at hs₁ hs₂
        have hlt₁ : (fiberIndices T y).getD (p₁ / B) 0 < T.length := by
          simpa [fiberIndices, Nat.zero_add] using hs₁.2.1
        have hlt₂ : (fiberIndices T y).getD (p₂ / B) 0 < T.length := by
          simpa [fiberIndices, Nat.zero_add] using hs₂.2.1
        have hout₁ : T.getD ((fiberIndices T y).getD (p₁ / B) 0) 0 = y := by
          simpa [fiberIndices, Nat.sub_zero] using hs₁.2.2
        have hout₂ : T.getD ((fiberIndices T y).getD (p₂ / B) 0) 0 = y := by
          simpa [fiberIndices, Nat.sub_zero] using hs₂.2.2
        have hpair := hphi.2 _ _ _ _ hlt₁ hb₁ hlt₂ hb₂ (hout₁.trans hout₂.symm) hfeq
        have hdiv : p₁ / B = p₂ / B := fiberIndices_injective T y hk₁ hk₂ hpair.1
        have hmod : p₁ % B = p₂ % B := hpair.2
        have heq₁ : B * (p₁ / B) + p₁ % B = p₁ := Nat.div_add_mod p₁ B
        have heq₂ : B * (p₂ / B) + p₂ % B = p₂ := Nat.div_add_mod p₂ B
        rw [← heq₁, ← heq₂, hdiv, hmod]

theorem landauer_refutes_sub_threshold_bath (T : List Nat) (y bIn bOut : Nat)
    (hlt : bOut < fiberCount T y * bIn) :
    ¬ ReversibleGateEmbedding T bIn bOut :=
  fun hRev => Nat.not_le_of_gt hlt (landauer_fiber_bath_bound T y bIn bOut hRev)

def gateReset1Bit : List Nat := [0, 0]
def gateNand2Bit : List Nat := [1, 1, 1, 0]
def gateMajority3Bit : List Nat := [0, 0, 0, 1, 0, 1, 1, 1]
def gateClear4Bit : List Nat := List.replicate 16 0
def gateNot1Bit : List Nat := [1, 0]

theorem cert_landauer_1bit_reset_refutes_bath1 :
    ¬ ReversibleGateEmbedding gateReset1Bit 1 1 :=
  landauer_refutes_sub_threshold_bath gateReset1Bit 0 1 1 (by decide)

theorem cert_landauer_2bit_nand_refutes_bath2 :
    ¬ ReversibleGateEmbedding gateNand2Bit 1 2 :=
  landauer_refutes_sub_threshold_bath gateNand2Bit 1 1 2 (by decide)

theorem cert_landauer_3bit_majority_refutes_bath3 :
    ¬ ReversibleGateEmbedding gateMajority3Bit 1 3 :=
  landauer_refutes_sub_threshold_bath gateMajority3Bit 0 1 3 (by decide)

theorem cert_landauer_4bit_clear_refutes_bath15 :
    ¬ ReversibleGateEmbedding gateClear4Bit 1 15 :=
  landauer_refutes_sub_threshold_bath gateClear4Bit 0 1 15 (by decide)

theorem control_reversible_not_gate_admits_bath1 :
    ReversibleGateEmbedding gateNot1Bit 1 1 := by
  refine ⟨fun _ _ => 0, fun _ _ _ _ => Nat.zero_lt_one, ?_⟩
  intro i₁ b₁ i₂ b₂ hi₁ hb₁ hi₂ hb₂ hout _
  have hb₁0 : b₁ = 0 := by omega
  have hb₂0 : b₂ = 0 := by omega
  have hi : i₁ = i₂ := by
    have h1 : i₁ = 0 ∨ i₁ = 1 := by simp [gateNot1Bit] at hi₁; omega
    have h2 : i₂ = 0 ∨ i₂ = 1 := by simp [gateNot1Bit] at hi₂; omega
    cases h1 with
    | inl h10 =>
      subst h10
      cases h2 with
      | inl h20 => exact h20.symm
      | inr h21 => subst h21; simp [gateNot1Bit] at hout
    | inr h11 =>
      subst h11
      cases h2 with
      | inl h20 => subst h20; simp [gateNot1Bit] at hout
      | inr h21 => exact h21.symm
  exact ⟨hi, hb₁0.trans hb₂0.symm⟩

theorem control_landauer_2bit_nand_admits_bath3 :
    ReversibleGateEmbedding gateNand2Bit 1 3 := by
  refine ⟨fun i _ => if i < 3 then i else 0, ?_, ?_⟩
  · intro i _ _ _
    dsimp only
    split <;> omega
  · intro i₁ b₁ i₂ b₂ hi₁ hb₁ hi₂ hb₂ hout hphi
    have hb₁0 : b₁ = 0 := by omega
    have hb₂0 : b₂ = 0 := by omega
    have hi : i₁ = i₂ := by
      simp only [gateNand2Bit, List.length_cons, List.length_nil] at hi₁ hi₂
      by_cases h1 : i₁ < 3 <;> by_cases h2 : i₂ < 3
      · simp only [h1, h2, ↓reduceIte] at hphi; exact hphi
      · have hi₂3 : i₂ = 3 := by omega
        subst hi₂3
        have h1cases : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 := by omega
        cases h1cases with
        | inl h => subst h; simp [gateNand2Bit] at hout
        | inr hr =>
          cases hr with
          | inl h => subst h; simp [gateNand2Bit] at hout
          | inr h => subst h; simp [gateNand2Bit] at hout
      · have hi₁3 : i₁ = 3 := by omega
        subst hi₁3
        have h2cases : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 := by omega
        cases h2cases with
        | inl h => subst h; simp [gateNand2Bit] at hout
        | inr hr =>
          cases hr with
          | inl h => subst h; simp [gateNand2Bit] at hout
          | inr h => subst h; simp [gateNand2Bit] at hout
      · omega
    exact ⟨hi, hb₁0.trans hb₂0.symm⟩

assert_pure_kernel pigeonhole_nat
assert_pure_kernel landauer_fiber_bath_bound
assert_pure_kernel landauer_refutes_sub_threshold_bath
assert_pure_kernel cert_landauer_1bit_reset_refutes_bath1
assert_pure_kernel cert_landauer_2bit_nand_refutes_bath2
assert_pure_kernel cert_landauer_3bit_majority_refutes_bath3
assert_pure_kernel cert_landauer_4bit_clear_refutes_bath15
assert_pure_kernel control_reversible_not_gate_admits_bath1
assert_pure_kernel control_landauer_2bit_nand_admits_bath3

end PhysProof.InformationThermodynamics.LandauerErasureCert
