import PhysProof.Targets.SpectralGapUndecidability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PhysProof.Util.AssertPureKernel

/-! Wang-Tile Defect Energies, Clock Laplacian and Spectral-Gap Undecidability — Energy floor of a grid without a valid tiling and a clock trial vector (real vectors), a clock gap set by formula, the undecidable gap; no link proved. -/

namespace PhysProof.Targets.SpectralGapTilingBridge

open scoped BigOperators

structure WangTileSet (C : Type*) where
  north : C
  east : C
  south : C
  west : C
  deriving DecidableEq, Repr

def horizontalMatch {C : Type*} [DecidableEq C] (left right : WangTileSet C) : Bool :=
  left.east == right.west

def verticalMatch {C : Type*} [DecidableEq C] (bottom top : WangTileSet C) : Bool :=
  bottom.north == top.south

def bondDefectPenalty (matched : Bool) : ℕ :=
  if matched then 0 else 1

def horizontalBondPenalty {C : Type*} [DecidableEq C] (left right : WangTileSet C) : ℕ :=
  bondDefectPenalty (horizontalMatch left right)

def verticalBondPenalty {C : Type*} [DecidableEq C] (bottom top : WangTileSet C) : ℕ :=
  bondDefectPenalty (verticalMatch bottom top)

theorem frustrationFree_iff_zero_defect_sum (defects : List ℕ) :
    defects.sum = 0 ↔ ∀ d ∈ defects, d = 0 := by
  induction defects with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem mismatched_tiling_has_unit_energy_gap (defects : List ℕ)
    (hmis : ∃ d ∈ defects, 1 ≤ d) :
    1 ≤ defects.sum := by
  induction defects with
  | nil =>
    rcases hmis with ⟨_, hmem, _⟩
    cases hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmis
    simp only [List.sum_cons]
    rcases hmis with ⟨d, rfl | hmem, hd⟩
    · omega
    · have := ih ⟨d, hmem, hd⟩
      omega

noncomputable def feynmanKitaevClockUpperGap (clockSteps : ℕ) : ℝ :=
  Real.pi ^ 2 / ((clockSteps : ℝ) + 1) ^ 2

theorem feynmanKitaevClock_gap_vanishes_with_run_length (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → feynmanKitaevClockUpperGap T < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / Real.sqrt ε)
  refine ⟨N, fun T hT => ?_⟩
  unfold feynmanKitaevClockUpperGap
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hpi_lt : Real.pi < (N : ℝ) * Real.sqrt ε := (div_lt_iff₀ hsqrt_pos).mp hN
  have hNT : (N : ℝ) < (T : ℝ) + 1 := by
    have : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hpi_lt' : Real.pi < ((T : ℝ) + 1) * Real.sqrt ε :=
    lt_trans hpi_lt (mul_lt_mul_of_pos_right hNT hsqrt_pos)
  have hsq : Real.pi ^ 2 < (((T : ℝ) + 1) * Real.sqrt ε) ^ 2 :=
    pow_lt_pow_left₀ hpi_lt' Real.pi_pos.le (by decide : 2 ≠ 0)
  have hrhs : (((T : ℝ) + 1) * Real.sqrt ε) ^ 2 = ((T : ℝ) + 1) ^ 2 * ε := by
    rw [mul_pow, Real.sq_sqrt hε.le]
  rw [hrhs, mul_comm] at hsq
  have hden : 0 < ((T : ℝ) + 1) ^ 2 := by positivity
  exact (div_lt_iff₀ hden).mpr hsq

theorem finite_volume_decidable_vs_thermodynamic_undecidable :
    (∀ L : ℕ, 0 < L →
      ComputablePred (fun desc : LatticeHamiltonianDesc => desc.finiteVolumeHasGap L)) ∧
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc => desc.hasSpectralGap) :=
  ⟨fun L hL => finite_lattice_gap_decidable L hL,
   spectral_gap_undecidable cubitt_perez_wolf_encoding cubitt_perez_wolf_encoding_computable
     cubitt_perez_wolf_encoding_halting⟩

def IsValidGridTiling {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) (cfg : Fin L → Fin L → Fin d) : Prop :=
  (∀ (i j : Fin L) (hj : j.val + 1 < L),
      horizontalMatch (tiles (cfg i j)) (tiles (cfg i ⟨j.val + 1, hj⟩)) = true) ∧
  (∀ (i : Fin L) (hi : i.val + 1 < L) (j : Fin L),
      verticalMatch (tiles (cfg i j)) (tiles (cfg ⟨i.val + 1, hi⟩ j)) = true)

def gridHorizontalDefectEnergy {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) (cfg : Fin L → Fin L → Fin d) : ℕ :=
  ∑ i : Fin L, ∑ j : Fin L,
    if hj : j.val + 1 < L then
      horizontalBondPenalty (tiles (cfg i j)) (tiles (cfg i ⟨j.val + 1, hj⟩))
    else 0

def gridVerticalDefectEnergy {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) (cfg : Fin L → Fin L → Fin d) : ℕ :=
  ∑ i : Fin L, ∑ j : Fin L,
    if hi : i.val + 1 < L then
      verticalBondPenalty (tiles (cfg i j)) (tiles (cfg ⟨i.val + 1, hi⟩ j))
    else 0

def gridTilingDefectEnergy {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) (cfg : Fin L → Fin L → Fin d) : ℕ :=
  gridHorizontalDefectEnergy tiles L cfg + gridVerticalDefectEnergy tiles L cfg

private theorem bondDefectPenalty_eq_zero_iff (b : Bool) :
    bondDefectPenalty b = 0 ↔ b = true := by
  cases b <;> simp [bondDefectPenalty]

theorem gridTilingDefectEnergy_eq_zero_iff {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) (cfg : Fin L → Fin L → Fin d) :
    gridTilingDefectEnergy tiles L cfg = 0 ↔ IsValidGridTiling tiles L cfg := by
  unfold gridTilingDefectEnergy gridHorizontalDefectEnergy
  unfold gridVerticalDefectEnergy IsValidGridTiling
  rw [Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, Finset.sum_eq_zero_iff,
    dite_eq_right_iff, horizontalBondPenalty, verticalBondPenalty, bondDefectPenalty_eq_zero_iff]
  constructor
  · rintro ⟨hh, hv⟩
    exact ⟨fun i j hj => hh i j hj, fun i hi j => hv i j hi⟩
  · rintro ⟨hh, hv⟩
    exact ⟨fun i j hj => hh i j hj, fun i j hi => hv i hi j⟩

theorem gridTilingDefectEnergy_ge_one_of_invalid {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) (cfg : Fin L → Fin L → Fin d)
    (hinv : ¬ IsValidGridTiling tiles L cfg) :
    1 ≤ gridTilingDefectEnergy tiles L cfg := by
  have hne : gridTilingDefectEnergy tiles L cfg ≠ 0 :=
    mt (gridTilingDefectEnergy_eq_zero_iff tiles L cfg).mp hinv
  omega

def gridTilingHamiltonian {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) :
    Matrix (Fin L → Fin L → Fin d) (Fin L → Fin L → Fin d) ℝ :=
  Matrix.diagonal (fun cfg => (gridTilingDefectEnergy tiles L cfg : ℝ))

theorem gridTilingHamiltonian_isHermitian {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) :
    (gridTilingHamiltonian tiles L).IsHermitian := by
  unfold gridTilingHamiltonian
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [h, h']

theorem gridTilingHamiltonian_frustrationFree_iff {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ) :
    (∃ cfg : Fin L → Fin L → Fin d, gridTilingHamiltonian tiles L cfg cfg = 0) ↔
      ∃ cfg : Fin L → Fin L → Fin d, IsValidGridTiling tiles L cfg := by
  refine exists_congr fun cfg => ?_
  unfold gridTilingHamiltonian
  simp only [Matrix.diagonal_apply_eq, Nat.cast_eq_zero]
  exact gridTilingDefectEnergy_eq_zero_iff tiles L cfg

theorem gridTilingHamiltonian_frustrated_floor {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ)
    (hno : ¬ ∃ cfg : Fin L → Fin L → Fin d, IsValidGridTiling tiles L cfg) :
    ∀ cfg : Fin L → Fin L → Fin d, 1 ≤ gridTilingHamiltonian tiles L cfg cfg := by
  intro cfg
  unfold gridTilingHamiltonian
  simp only [Matrix.diagonal_apply_eq]
  have hinv : ¬ IsValidGridTiling tiles L cfg := fun h => hno ⟨cfg, h⟩
  exact_mod_cast gridTilingDefectEnergy_ge_one_of_invalid tiles L cfg hinv

theorem gridTilingHamiltonian_rayleigh_ground_floor {C : Type*} [DecidableEq C] {d : ℕ}
    (tiles : Fin d → WangTileSet C) (L : ℕ)
    (hno : ¬ ∃ cfg : Fin L → Fin L → Fin d, IsValidGridTiling tiles L cfg)
    (v : (Fin L → Fin L → Fin d) → ℝ)
    (hunit : ∑ cfg : Fin L → Fin L → Fin d, v cfg ^ 2 = 1) :
    1 ≤ dotProduct v ((gridTilingHamiltonian tiles L).mulVec v) := by
  unfold dotProduct gridTilingHamiltonian
  have hdiag : ∀ cfg : Fin L → Fin L → Fin d,
      v cfg * (Matrix.diagonal (fun c => (gridTilingDefectEnergy tiles L c : ℝ))).mulVec v cfg =
        v cfg ^ 2 * (gridTilingDefectEnergy tiles L cfg : ℝ) := fun cfg => by
    rw [Matrix.mulVec_diagonal]
    ring
  simp_rw [hdiag]
  have hge : ∀ cfg : Fin L → Fin L → Fin d,
      v cfg ^ 2 ≤ v cfg ^ 2 * (gridTilingDefectEnergy tiles L cfg : ℝ) := fun cfg => by
    have h1 : (1 : ℝ) ≤ (gridTilingDefectEnergy tiles L cfg : ℝ) := by
      have hinv : ¬ IsValidGridTiling tiles L cfg := fun h => hno ⟨cfg, h⟩
      exact_mod_cast gridTilingDefectEnergy_ge_one_of_invalid tiles L cfg hinv
    nlinarith [sq_nonneg (v cfg)]
  calc
    (1 : ℝ) = ∑ cfg : Fin L → Fin L → Fin d, v cfg ^ 2 := hunit.symm
    _ ≤ ∑ cfg : Fin L → Fin L → Fin d, v cfg ^ 2 * (gridTilingDefectEnergy tiles L cfg : ℝ) :=
      Finset.sum_le_sum fun cfg _ => hge cfg

def uniformZeroTile : WangTileSet Bool := ⟨false, false, false, false⟩

def frustratedSingleTile : WangTileSet Bool := ⟨true, true, false, false⟩

theorem wangTile_2x2_frustration_separation :
    (∃ cfg : Fin 2 → Fin 2 → Fin 1,
        gridTilingHamiltonian (fun _ => uniformZeroTile) 2 cfg cfg = 0) ∧
    (¬ ∃ cfg : Fin 2 → Fin 2 → Fin 1,
        IsValidGridTiling (fun _ => frustratedSingleTile) 2 cfg) ∧
    (∀ cfg : Fin 2 → Fin 2 → Fin 1,
        1 ≤ gridTilingHamiltonian (fun _ => frustratedSingleTile) 2 cfg cfg) := by
  have hvalid : IsValidGridTiling (fun _ : Fin 1 => uniformZeroTile) 2 (fun _ _ => 0) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hno : ¬ ∃ cfg : Fin 2 → Fin 2 → Fin 1,
      IsValidGridTiling (fun _ : Fin 1 => frustratedSingleTile) 2 cfg := by
    rintro ⟨cfg, hh, _⟩
    have h0 := hh 0 0 (by decide)
    simp [horizontalMatch, frustratedSingleTile] at h0
  exact ⟨(gridTilingHamiltonian_frustrationFree_iff (fun _ : Fin 1 => uniformZeroTile) 2).mpr
      ⟨fun _ _ => 0, hvalid⟩,
    hno,
    gridTilingHamiltonian_frustrated_floor (fun _ : Fin 1 => frustratedSingleTile) 2 hno⟩

def fkEdgeVec (T : ℕ) (t : Fin T) : Fin (T + 1) → ℝ :=
  fun i => (if i = t.castSucc then 1 else 0) - (if i = t.succ then 1 else 0)

def fkClockLaplacian (T : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ :=
  ∑ t : Fin T, Matrix.vecMulVec (fkEdgeVec T t) (fkEdgeVec T t)

def fkUniformState {T : ℕ} : Fin (T + 1) → ℝ :=
  fun _ => 1

def fkExcitedRamp (T : ℕ) : Fin (T + 1) → ℝ :=
  fun i => 2 * (i.val : ℝ) - (T : ℝ)

private theorem fkEdgeVec_dot (T : ℕ) (t : Fin T) (v : Fin (T + 1) → ℝ) :
    ∑ i : Fin (T + 1), fkEdgeVec T t i * v i = v t.castSucc - v t.succ := by
  unfold fkEdgeVec
  have hterm : ∀ i : Fin (T + 1),
      ((if i = t.castSucc then (1 : ℝ) else 0) - (if i = t.succ then 1 else 0)) * v i =
        (if i = t.castSucc then v i else 0) - (if i = t.succ then v i else 0) := fun i => by
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem fkClockLaplacian_isHermitian (T : ℕ) :
    (fkClockLaplacian T).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [fkClockLaplacian, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, mul_comm]

theorem fkClockLaplacian_mulVec_apply (T : ℕ) (v : Fin (T + 1) → ℝ) (i : Fin (T + 1)) :
    (fkClockLaplacian T).mulVec v i =
      ∑ t : Fin T, fkEdgeVec T t i * (v t.castSucc - v t.succ) := by
  unfold fkClockLaplacian Matrix.mulVec dotProduct
  simp_rw [Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, fkEdgeVec_dot]

theorem fkClockLaplacian_quadForm (T : ℕ) (v : Fin (T + 1) → ℝ) :
    dotProduct v ((fkClockLaplacian T).mulVec v) =
      ∑ t : Fin T, (v t.castSucc - v t.succ) ^ 2 := by
  unfold dotProduct
  simp_rw [fkClockLaplacian_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hterm : ∀ i : Fin (T + 1),
      v i * (fkEdgeVec T t i * (v t.castSucc - v t.succ)) =
        (fkEdgeVec T t i * v i) * (v t.castSucc - v t.succ) := fun i => by ring
  simp_rw [hterm, ← Finset.sum_mul, fkEdgeVec_dot, sq]

theorem fkClockLaplacian_psd (T : ℕ) (v : Fin (T + 1) → ℝ) :
    0 ≤ dotProduct v ((fkClockLaplacian T).mulVec v) := by
  rw [fkClockLaplacian_quadForm]
  exact Finset.sum_nonneg fun t _ => sq_nonneg _

theorem fkClockLaplacian_uniform_ground (T : ℕ) :
    (fkClockLaplacian T).mulVec (fkUniformState (T := T)) = 0 ∧
    dotProduct (fkUniformState (T := T)) (fkUniformState (T := T)) = (T : ℝ) + 1 := by
  constructor
  · ext i
    rw [fkClockLaplacian_mulVec_apply]
    simp [fkUniformState]
  · unfold dotProduct fkUniformState
    simp [Nat.cast_add]

theorem fkClockLaplacian_ramp_orthog (T : ℕ) :
    dotProduct (fkUniformState (T := T)) (fkExcitedRamp T) = 0 := by
  unfold dotProduct fkUniformState fkExcitedRamp
  simp only [one_mul]
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit : ∑ i : Fin (n + 1),
        (2 * ((i.castSucc : Fin (n + 2)).val : ℝ) - ((n + 1 : ℕ) : ℝ)) =
        (∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ))) - ((n : ℝ) + 1) := by
      have hterm : ∀ i : Fin (n + 1),
          2 * ((i.castSucc : Fin (n + 2)).val : ℝ) - ((n + 1 : ℕ) : ℝ) =
            (2 * (i.val : ℝ) - (n : ℝ)) - 1 := fun i => by
        simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hsplit, ih]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

theorem fkExcitedRamp_norm_sq (T : ℕ) :
    dotProduct (fkExcitedRamp T) (fkExcitedRamp T) =
      (T : ℝ) * ((T : ℝ) + 1) * ((T : ℝ) + 2) / 3 := by
  induction T with
  | zero => simp [dotProduct, fkExcitedRamp]
  | succ n ih =>
    unfold dotProduct fkExcitedRamp at ih ⊢
    rw [Fin.sum_univ_castSucc]
    have hsum0 : ∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ)) = 0 := by
      have h := fkClockLaplacian_ramp_orthog n
      simpa only [dotProduct, fkUniformState, fkExcitedRamp, one_mul] using h
    have hsplit : ∑ i : Fin (n + 1),
        (2 * ((i.castSucc : Fin (n + 2)).val : ℝ) - ((n + 1 : ℕ) : ℝ)) *
          (2 * ((i.castSucc : Fin (n + 2)).val : ℝ) - ((n + 1 : ℕ) : ℝ)) =
        (∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ)) * (2 * (i.val : ℝ) - (n : ℝ))) -
          2 * (∑ i : Fin (n + 1), (2 * (i.val : ℝ) - (n : ℝ))) + ((n : ℝ) + 1) := by
      have hterm : ∀ i : Fin (n + 1),
          (2 * ((i.castSucc : Fin (n + 2)).val : ℝ) - ((n + 1 : ℕ) : ℝ)) *
            (2 * ((i.castSucc : Fin (n + 2)).val : ℝ) - ((n + 1 : ℕ) : ℝ)) =
          (2 * (i.val : ℝ) - (n : ℝ)) * (2 * (i.val : ℝ) - (n : ℝ)) -
            2 * (2 * (i.val : ℝ) - (n : ℝ)) + 1 := fun i => by
        simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, ih, hsum0]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

theorem fkClockLaplacian_ramp_quadForm (T : ℕ) :
    dotProduct (fkExcitedRamp T) ((fkClockLaplacian T).mulVec (fkExcitedRamp T)) = 4 * (T : ℝ) := by
  rw [fkClockLaplacian_quadForm]
  have hterm : ∀ t : Fin T, (fkExcitedRamp T t.castSucc - fkExcitedRamp T t.succ) ^ 2 = 4 := by
    intro t
    unfold fkExcitedRamp
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem fkClockLaplacian_rayleigh_exact (T : ℕ) (hT : 1 ≤ T) :
    0 < dotProduct (fkExcitedRamp T) (fkExcitedRamp T) ∧
    dotProduct (fkExcitedRamp T) ((fkClockLaplacian T).mulVec (fkExcitedRamp T)) /
      dotProduct (fkExcitedRamp T) (fkExcitedRamp T) =
      12 / (((T : ℝ) + 1) * ((T : ℝ) + 2)) := by
  rw [fkClockLaplacian_ramp_quadForm, fkExcitedRamp_norm_sq]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h1 : (T : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (T : ℝ) + 2 ≠ 0 := by linarith
  refine ⟨by positivity, ?_⟩
  field_simp [hTpos.ne', h1, h2]
  ring

theorem fkClockLaplacian_rayleigh_vanishes (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T : ℕ, max 1 T₀ ≤ T →
      dotProduct (fkUniformState (T := T)) (fkExcitedRamp T) = 0 ∧
      0 < dotProduct (fkExcitedRamp T) (fkExcitedRamp T) ∧
      dotProduct (fkExcitedRamp T) ((fkClockLaplacian T).mulVec (fkExcitedRamp T)) /
        dotProduct (fkExcitedRamp T) (fkExcitedRamp T) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (12 / ε)
  refine ⟨N, fun T hT => ?_⟩
  have h1 : 1 ≤ T := le_trans (le_max_left 1 N) hT
  have hNT : N ≤ T := le_trans (le_max_right 1 N) hT
  obtain ⟨hpos, hexact⟩ := fkClockLaplacian_rayleigh_exact T h1
  refine ⟨fkClockLaplacian_ramp_orthog T, hpos, ?_⟩
  rw [hexact]
  have hNle : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hNT
  have hden : 0 < ((T : ℝ) + 1) * ((T : ℝ) + 2) := by positivity
  have h12 : 12 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have hgrow : (N : ℝ) < ((T : ℝ) + 1) * ((T : ℝ) + 2) := by nlinarith
  have hlt : 12 < ε * (((T : ℝ) + 1) * ((T : ℝ) + 2)) := by nlinarith
  exact (div_lt_iff₀ hden).mpr hlt

assert_pure_kernel frustrationFree_iff_zero_defect_sum
assert_pure_kernel mismatched_tiling_has_unit_energy_gap
assert_pure_kernel feynmanKitaevClock_gap_vanishes_with_run_length
assert_pure_kernel finite_volume_decidable_vs_thermodynamic_undecidable
assert_pure_kernel gridTilingDefectEnergy_eq_zero_iff
assert_pure_kernel gridTilingDefectEnergy_ge_one_of_invalid
assert_pure_kernel gridTilingHamiltonian_isHermitian
assert_pure_kernel gridTilingHamiltonian_frustrationFree_iff
assert_pure_kernel gridTilingHamiltonian_frustrated_floor
assert_pure_kernel gridTilingHamiltonian_rayleigh_ground_floor
assert_pure_kernel wangTile_2x2_frustration_separation
assert_pure_kernel fkClockLaplacian_isHermitian
assert_pure_kernel fkClockLaplacian_mulVec_apply
assert_pure_kernel fkClockLaplacian_quadForm
assert_pure_kernel fkClockLaplacian_psd
assert_pure_kernel fkClockLaplacian_uniform_ground
assert_pure_kernel fkClockLaplacian_ramp_orthog
assert_pure_kernel fkExcitedRamp_norm_sq
assert_pure_kernel fkClockLaplacian_ramp_quadForm
assert_pure_kernel fkClockLaplacian_rayleigh_exact
assert_pure_kernel fkClockLaplacian_rayleigh_vanishes

end PhysProof.Targets.SpectralGapTilingBridge
