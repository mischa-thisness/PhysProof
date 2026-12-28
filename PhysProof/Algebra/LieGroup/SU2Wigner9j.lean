import PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling
import Mathlib.Data.Fintype.Perm

/-! SU(2) Wigner 9j Symbols — 72-element symmetry, orthogonality, and norm bound. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.SU2Wigner9j
open PhysProof.SU2Irreps PhysProof.SU2Racah6j PhysProof.SU2Wigner6j PhysProof.Pregeometry

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem wigner9j_diag_cycle (a b c d e f g h i : SpinLabel) :
    wigner9j f d e i g h c a b = wigner9j a b c d e f g h i := by
  rw [wigner9j_eq_sum_range_bf a b c d e f g h i]
  unfold wigner9j
  rw [clebschGordanRange_comm f b]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wigner6j_cycle_cols c f i m a b,
      wigner6j_cycle_cols a d g h i m,
      wigner6j_cycle_cols b e h d m f]
  ring

theorem wigner9j_swap_col12 (a b c d e f g h i : SpinLabel) :
    wigner9j b a c e d f h g i =
      (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        wigner9j a b c d e f g h i := by
  calc wigner9j b a c e d f h g i
      = wigner9j f e d i h g c b a := (wigner9j_diag_cycle b a c e d f h g i).symm
    _ = (-1 : ℝ) ^ ((f + d + e + i + g + h + c + a + b) / 2) *
          wigner9j f d e i g h c a b := wigner9j_swap_col23 f d e i g h c a b
    _ = (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
          wigner9j a b c d e f g h i := by
        rw [wigner9j_diag_cycle a b c d e f g h i]
        have hs : f + d + e + i + g + h + c + a + b =
            a + b + c + d + e + f + g + h + i := by unfold SpinLabel; omega
        rw [hs]

theorem wigner9j_swap_col13 (a b c d e f g h i : SpinLabel) :
    wigner9j c b a f e d i h g =
      (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        wigner9j a b c d e f g h i := by
  have hs1 : a + c + b + d + f + e + g + i + h = a + b + c + d + e + f + g + h + i := by
    unfold SpinLabel; omega
  have hs2 : c + a + b + f + d + e + i + g + h = a + b + c + d + e + f + g + h + i := by
    unfold SpinLabel; omega
  rw [wigner9j_swap_col23 c a b f d e i g h,
      wigner9j_swap_col12 a c b d f e g i h,
      wigner9j_swap_col23 a b c d e f g h i,
      hs1, hs2, ← mul_assoc, ← mul_assoc, neg_one_pow_sq, one_mul]

theorem wigner9j_cycle_cols (a b c d e f g h i : SpinLabel) :
    wigner9j b c a e f d h i g = wigner9j a b c d e f g h i := by
  have hs : b + a + c + e + d + f + h + g + i = a + b + c + d + e + f + g + h + i := by
    unfold SpinLabel; omega
  rw [wigner9j_swap_col23 b a c e d f h g i,
      wigner9j_swap_col12 a b c d e f g h i,
      hs, ← mul_assoc, neg_one_pow_sq, one_mul]

theorem wigner9j_swap_row23 (a b c d e f g h i : SpinLabel) :
    wigner9j a b c g h i d e f =
      (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        wigner9j a b c d e f g h i := by
  have hs : a + d + g + b + e + h + c + f + i = a + b + c + d + e + f + g + h + i := by
    unfold SpinLabel; omega
  calc wigner9j a b c g h i d e f
      = wigner9j a g d b h e c i f := (wigner9j_transpose a b c g h i d e f).symm
    _ = (-1 : ℝ) ^ ((a + d + g + b + e + h + c + f + i) / 2) *
          wigner9j a d g b e h c f i := wigner9j_swap_col23 a d g b e h c f i
    _ = (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
          wigner9j a b c d e f g h i := by rw [wigner9j_transpose, hs]

theorem wigner9j_swap_row12 (a b c d e f g h i : SpinLabel) :
    wigner9j d e f a b c g h i =
      (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        wigner9j a b c d e f g h i := by
  have hs : a + d + g + b + e + h + c + f + i = a + b + c + d + e + f + g + h + i := by
    unfold SpinLabel; omega
  calc wigner9j d e f a b c g h i
      = wigner9j d a g e b h f c i := (wigner9j_transpose d e f a b c g h i).symm
    _ = (-1 : ℝ) ^ ((a + d + g + b + e + h + c + f + i) / 2) *
          wigner9j a d g b e h c f i := wigner9j_swap_col12 a d g b e h c f i
    _ = (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
          wigner9j a b c d e f g h i := by rw [wigner9j_transpose, hs]

theorem wigner9j_swap_row13 (a b c d e f g h i : SpinLabel) :
    wigner9j g h i d e f a b c =
      (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        wigner9j a b c d e f g h i := by
  have hs : a + d + g + b + e + h + c + f + i = a + b + c + d + e + f + g + h + i := by
    unfold SpinLabel; omega
  calc wigner9j g h i d e f a b c
      = wigner9j g d a h e b i f c := (wigner9j_transpose g h i d e f a b c).symm
    _ = (-1 : ℝ) ^ ((a + d + g + b + e + h + c + f + i) / 2) *
          wigner9j a d g b e h c f i := wigner9j_swap_col13 a d g b e h c f i
    _ = (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
          wigner9j a b c d e f g h i := by rw [wigner9j_transpose, hs]

theorem wigner9j_cycle_rows (a b c d e f g h i : SpinLabel) :
    wigner9j d e f g h i a b c = wigner9j a b c d e f g h i := by
  calc wigner9j d e f g h i a b c
      = wigner9j d g a e h b f i c := (wigner9j_transpose d e f g h i a b c).symm
    _ = wigner9j a d g b e h c f i := wigner9j_cycle_cols a d g b e h c f i
    _ = wigner9j a b c d e f g h i := wigner9j_transpose a b c d e f g h i

def wigner9jMatrix (M : Fin 3 → Fin 3 → SpinLabel) : ℝ :=
  wigner9j (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)

def matrixSpinSum (M : Fin 3 → Fin 3 → SpinLabel) : ℕ :=
  ∑ r : Fin 3, ∑ c : Fin 3, M r c

private lemma matrixSpinSum_expand (M : Fin 3 → Fin 3 → SpinLabel) :
    matrixSpinSum M =
      M 0 0 + M 0 1 + M 0 2 + M 1 0 + M 1 1 + M 1 2 + M 2 0 + M 2 1 + M 2 2 := by
  unfold matrixSpinSum
  simp only [Fin.sum_univ_three]
  unfold SpinLabel; omega

private lemma matrixSpinSum_perm_cols (M : Fin 3 → Fin 3 → SpinLabel) (τ : Equiv.Perm (Fin 3)) :
    matrixSpinSum (fun r c => M r (τ c)) = matrixSpinSum M := by
  unfold matrixSpinSum
  refine Finset.sum_congr rfl fun r _ => Equiv.sum_comp τ (fun c => M r c)

private lemma matrixSpinSum_transpose (M : Fin 3 → Fin 3 → SpinLabel) :
    matrixSpinSum (fun r c => M c r) = matrixSpinSum M := by
  unfold matrixSpinSum
  exact Finset.sum_comm

def parityFactor (ε : ℤˣ) (s : ℕ) : ℝ :=
  if ε = 1 then 1 else (-1 : ℝ) ^ (s / 2)

private lemma parityFactor_one (s : ℕ) : parityFactor 1 s = 1 := rfl

private lemma parityFactor_neg_one (s : ℕ) : parityFactor (-1) s = (-1 : ℝ) ^ (s / 2) := by
  unfold parityFactor
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  simp [h]

private lemma parityFactor_mul (ε₁ ε₂ : ℤˣ) (s : ℕ) :
    parityFactor (ε₁ * ε₂) s = parityFactor ε₁ s * parityFactor ε₂ s := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · simp [parityFactor]
  · simp [parityFactor]
  · simp [parityFactor]
  · simp only [mul_neg, mul_one, neg_neg, parityFactor_one, parityFactor_neg_one]
    exact (neg_one_pow_sq (s / 2)).symm

private lemma wigner9jMatrix_swap_cols (M : Fin 3 → Fin 3 → SpinLabel) {x y : Fin 3} (hxy : x ≠ y) :
    wigner9jMatrix (fun r c => M r (Equiv.swap x y c)) =
      (-1 : ℝ) ^ (matrixSpinSum M / 2) * wigner9jMatrix M := by
  rw [matrixSpinSum_expand]
  unfold wigner9jMatrix
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · simpa [Equiv.swap_apply_def] using
      wigner9j_swap_col12 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · simpa [Equiv.swap_apply_def] using
      wigner9j_swap_col13 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · rw [Equiv.swap_comm]
    simpa [Equiv.swap_apply_def] using
      wigner9j_swap_col12 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · exact absurd rfl hxy
  · simpa [Equiv.swap_apply_def] using
      wigner9j_swap_col23 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · rw [Equiv.swap_comm]
    simpa [Equiv.swap_apply_def] using
      wigner9j_swap_col13 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · rw [Equiv.swap_comm]
    simpa [Equiv.swap_apply_def] using
      wigner9j_swap_col23 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  · exact absurd rfl hxy

theorem wigner9jMatrix_perm_cols (M : Fin 3 → Fin 3 → SpinLabel) (τ : Equiv.Perm (Fin 3)) :
    wigner9jMatrix (fun r c => M r (τ c)) =
      parityFactor (Equiv.Perm.sign τ) (matrixSpinSum M) * wigner9jMatrix M := by
  induction τ using Equiv.Perm.swap_induction_on generalizing M with
  | one =>
    simp [parityFactor_one]
  | swap_mul f x y hxy ih =>
    have hcomp : (fun r c => M r ((Equiv.swap x y * f) c)) =
        (fun r c => (fun r' c' => M r' (Equiv.swap x y c')) r (f c)) := rfl
    rw [hcomp, ih (fun r' c' => M r' (Equiv.swap x y c')),
        wigner9jMatrix_swap_cols M hxy, matrixSpinSum_perm_cols M (Equiv.swap x y),
        map_mul, Equiv.Perm.sign_swap hxy, parityFactor_mul, parityFactor_neg_one]
    ring

theorem wigner9jMatrix_transpose (M : Fin 3 → Fin 3 → SpinLabel) :
    wigner9jMatrix (fun r c => M c r) = wigner9jMatrix M :=
  wigner9j_transpose (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)

theorem wigner9jMatrix_perm_rows (M : Fin 3 → Fin 3 → SpinLabel) (σ : Equiv.Perm (Fin 3)) :
    wigner9jMatrix (fun r c => M (σ r) c) =
      parityFactor (Equiv.Perm.sign σ) (matrixSpinSum M) * wigner9jMatrix M := by
  calc wigner9jMatrix (fun r c => M (σ r) c)
      = wigner9jMatrix (fun r c => M (σ c) r) := (wigner9jMatrix_transpose _).symm
    _ = parityFactor (Equiv.Perm.sign σ) (matrixSpinSum (fun r c => M c r)) *
          wigner9jMatrix (fun r c => M c r) :=
        wigner9jMatrix_perm_cols (fun r c => M c r) σ
    _ = parityFactor (Equiv.Perm.sign σ) (matrixSpinSum M) * wigner9jMatrix M := by
        rw [matrixSpinSum_transpose, wigner9jMatrix_transpose]

def wigner9jCoordPerm (g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool) :
    Equiv.Perm (Fin 3 × Fin 3) :=
  if g.2.2 then (Equiv.prodComm (Fin 3) (Fin 3)).trans (Equiv.prodCongr g.1 g.2.1)
  else Equiv.prodCongr g.1 g.2.1

def wigner9jGroupMul (g₁ g₂ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool) :
    Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool :=
  if g₂.2.2 then (g₂.1 * g₁.2.1, g₂.2.1 * g₁.1, !g₁.2.2)
  else (g₂.1 * g₁.1, g₂.2.1 * g₁.2.1, g₁.2.2)

def wigner9jSymmAction (g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool)
    (M : Fin 3 → Fin 3 → SpinLabel) : Fin 3 → Fin 3 → SpinLabel :=
  fun r c => M (wigner9jCoordPerm g (r, c)).1 (wigner9jCoordPerm g (r, c)).2

theorem wigner9jSymmAction_eq_apply
    (g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool)
    (M : Fin 3 → Fin 3 → SpinLabel) (r c : Fin 3) :
    wigner9jSymmAction g M r c =
      M (wigner9jCoordPerm g (r, c)).1 (wigner9jCoordPerm g (r, c)).2 := rfl

theorem wigner9jSymmAction_mul
    (g₁ g₂ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool)
    (M : Fin 3 → Fin 3 → SpinLabel) :
    wigner9jSymmAction g₁ (wigner9jSymmAction g₂ M) =
      wigner9jSymmAction (wigner9jGroupMul g₁ g₂) M := by
  rcases g₁ with ⟨σ₁, τ₁, tr₁⟩
  rcases g₂ with ⟨σ₂, τ₂, tr₂⟩
  cases tr₁ <;> cases tr₂ <;> rfl

theorem wigner9jCoordPerm_injective : Function.Injective wigner9jCoordPerm := by
  rintro ⟨σ₁, τ₁, tr₁⟩ ⟨σ₂, τ₂, tr₂⟩ h
  have happ : ∀ r c : Fin 3,
      wigner9jCoordPerm (σ₁, τ₁, tr₁) (r, c) = wigner9jCoordPerm (σ₂, τ₂, tr₂) (r, c) :=
    fun r c => congrArg (fun e => e (r, c)) h
  cases tr₁ <;> cases tr₂
  · have hσ : σ₁ = σ₂ := Equiv.ext fun r => congrArg Prod.fst (happ r 0)
    have hτ : τ₁ = τ₂ := Equiv.ext fun c => congrArg Prod.snd (happ 0 c)
    subst hσ; subst hτ; rfl
  · exfalso
    have h0 := congrArg Prod.fst (happ 0 0)
    have h1 := congrArg Prod.fst (happ 0 1)
    change σ₁ 0 = σ₂ 0 at h0
    change σ₁ 0 = σ₂ 1 at h1
    have h01 : (0 : Fin 3) = 1 := σ₂.injective (h0.symm.trans h1)
    exact (by decide : (0 : Fin 3) ≠ 1) h01
  · exfalso
    have h0 := congrArg Prod.fst (happ 0 0)
    have h1 := congrArg Prod.fst (happ 0 1)
    change σ₁ 0 = σ₂ 0 at h0
    change σ₁ 1 = σ₂ 0 at h1
    have h01 : (0 : Fin 3) = 1 := σ₁.injective (h0.trans h1.symm)
    exact (by decide : (0 : Fin 3) ≠ 1) h01
  · have hσ : σ₁ = σ₂ := Equiv.ext fun c => congrArg Prod.fst (happ 0 c)
    have hτ : τ₁ = τ₂ := Equiv.ext fun r => congrArg Prod.snd (happ r 0)
    subst hσ; subst hτ; rfl

theorem wigner9jSymmAction_faithful
    {g₁ g₂ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool}
    (h : ∀ M : Fin 3 → Fin 3 → SpinLabel, wigner9jSymmAction g₁ M = wigner9jSymmAction g₂ M) :
    g₁ = g₂ := by
  apply wigner9jCoordPerm_injective
  apply Equiv.ext
  rintro ⟨r, c⟩
  apply Prod.ext
  · have hrow := congrFun (congrFun (h fun r' _ => r'.val) r) c
    exact Fin.ext hrow
  · have hcol := congrFun (congrFun (h fun _ c' => c'.val) r) c
    exact Fin.ext hcol

theorem wigner9j_symmetry_group_72
    (g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool)
    (M : Fin 3 → Fin 3 → SpinLabel) :
    wigner9jMatrix (wigner9jSymmAction g M) =
      parityFactor (Equiv.Perm.sign g.1 * Equiv.Perm.sign g.2.1) (matrixSpinSum M) *
        wigner9jMatrix M := by
  rcases g with ⟨σ, τ, tr⟩
  cases tr
  · change wigner9jMatrix (fun r c => M (σ r) (τ c)) = _
    rw [wigner9jMatrix_perm_rows (fun r c => M r (τ c)) σ,
        wigner9jMatrix_perm_cols M τ, matrixSpinSum_perm_cols M τ,
        parityFactor_mul, mul_assoc]
  · change wigner9jMatrix (fun r c => M (σ c) (τ r)) = _
    rw [wigner9jMatrix_transpose (fun r c => M (σ r) (τ c)),
        wigner9jMatrix_perm_rows (fun r c => M r (τ c)) σ,
        wigner9jMatrix_perm_cols M τ, matrixSpinSum_perm_cols M τ,
        parityFactor_mul, mul_assoc]

theorem wigner9jGroup_card :
    Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Bool) = 72 := by
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
  decide

theorem wigner9jCoordPerm_image_card :
    (Finset.univ.image wigner9jCoordPerm).card = 72 := by
  rw [Finset.card_image_of_injective _ wigner9jCoordPerm_injective, Finset.card_univ]
  exact wigner9jGroup_card

private lemma sum_g_collapse (a d h i m m' b e f : SpinLabel)
    (hm : m ∈ clebschGordanRange a i) :
    (∑ g ∈ clebschGordanRange a d,
      ((g : ℝ) + 1) * ((m : ℝ) + 1) *
        wigner6j a d g h i m * wigner6j a d g h i m') * wigner6j b e h d m f =
      (if m = m' then 1 else 0) * wigner6j b e h d m f := by
  by_cases hdh : triangleAdmissible d h m
  · have ham : triangleAdmissible a m i := by
      have h' := (triangleAdmissible_iff_mem_clebschGordanRange a i m).mpr hm
      obtain ⟨t1, t2, t3, t4⟩ := h'
      unfold triangleAdmissible SpinLabel at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    rw [wigner6j_orthogonality_left a d h i m m' hdh ham]
  · have hnt : ¬ tetAdmissible b e h d m f := by
      intro ht
      apply hdh
      obtain ⟨t1, t2, t3, t4⟩ := ht.2.2.2
      unfold triangleAdmissible SpinLabel at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt, mul_zero, mul_zero]

private lemma sum_h_collapse (b e d m f f' c i a : SpinLabel)
    (h2 : triangleAdmissible d e f) :
    (∑ h ∈ clebschGordanRange b e,
      ((h : ℝ) + 1) * ((f : ℝ) + 1) *
        wigner6j b e h d m f * wigner6j b e h d m f') * wigner6j c f i m a b =
      (if f = f' then 1 else 0) * wigner6j c f i m a b := by
  by_cases hbf : triangleAdmissible b f m
  · have hed : triangleAdmissible e d f := by
      obtain ⟨t1, t2, t3, t4⟩ := h2
      unfold triangleAdmissible SpinLabel at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    rw [wigner6j_orthogonality_left b e d m f f' hed hbf]
  · have hnt : ¬ tetAdmissible c f i m a b := by
      intro ht
      apply hbf
      obtain ⟨t1, t2, t3, t4⟩ := ht.2.2.1
      unfold triangleAdmissible SpinLabel at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt, mul_zero, mul_zero]

private lemma wigner6j_rearrange_9j (c f i m a b : SpinLabel) :
    wigner6j c f i m a b = wigner6j a i m f b c := by
  calc wigner6j c f i m a b
      = wigner6j f i c a b m := (wigner6j_cycle_cols c f i m a b).symm
    _ = wigner6j a i m f b c := wigner6j_flip13 a i m f b c

theorem wigner9j_orthogonality_cols (a b d e i c c' f f' : SpinLabel)
    (h1 : triangleAdmissible a b c) (h2 : triangleAdmissible d e f)
    (h3 : triangleAdmissible c f i) :
    (∑ g ∈ clebschGordanRange a d, ∑ h ∈ clebschGordanRange b e,
      ((g : ℝ) + 1) * ((h : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
        wigner9j a b c d e f g h i * wigner9j a b c' d e f' g h i) =
      if c = c' ∧ f = f' then 1 else 0 := by
  have hstep1 :
      (∑ g ∈ clebschGordanRange a d, ∑ h ∈ clebschGordanRange b e,
        ((g : ℝ) + 1) * ((h : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
          wigner9j a b c d e f g h i * wigner9j a b c' d e f' g h i) =
      ∑ h ∈ clebschGordanRange b e, ∑ m ∈ clebschGordanRange a i,
        ((h : ℝ) + 1) * ((m : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
          wigner6j b e h d m f * wigner6j b e h d m f' *
          wigner6j c f i m a b * wigner6j c' f' i m a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    calc (∑ g ∈ clebschGordanRange a d,
            ((g : ℝ) + 1) * ((h : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
              wigner9j a b c d e f g h i * wigner9j a b c' d e f' g h i)
        = ∑ g ∈ clebschGordanRange a d,
            ∑ m ∈ clebschGordanRange a i, ∑ m' ∈ clebschGordanRange a i,
              ((h : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
                ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m' * ((m' : ℝ) + 1) *
                  wigner6j b e h d m' f' * wigner6j c f i m a b * wigner6j c' f' i m' a b) *
                (((g : ℝ) + 1) * ((m : ℝ) + 1) *
                  wigner6j a d g h i m * wigner6j a d g h i m') * wigner6j b e h d m f := by
            refine Finset.sum_congr rfl fun g _ => ?_
            unfold wigner9j
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
      _ = ∑ m ∈ clebschGordanRange a i, ∑ m' ∈ clebschGordanRange a i,
            ((h : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
              ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m' * ((m' : ℝ) + 1) *
                wigner6j b e h d m' f' * wigner6j c f i m a b * wigner6j c' f' i m' a b) *
              ((∑ g ∈ clebschGordanRange a d,
                ((g : ℝ) + 1) * ((m : ℝ) + 1) *
                  wigner6j a d g h i m * wigner6j a d g h i m') * wigner6j b e h d m f) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m' _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            ring
      _ = ∑ m ∈ clebschGordanRange a i, ∑ m' ∈ clebschGordanRange a i,
            if m = m' then
              ((h : ℝ) + 1) * ((m : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
                wigner6j b e h d m f * wigner6j b e h d m f' *
                wigner6j c f i m a b * wigner6j c' f' i m a b
            else 0 := by
            refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun m' _ => ?_
            rw [sum_g_collapse a d h i m m' b e f hm]
            split_ifs with heq
            · subst heq
              have hs : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := neg_one_pow_sq m
              calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
                    (((h : ℝ) + 1) * ((m : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
                      wigner6j b e h d m f * wigner6j b e h d m f' *
                      wigner6j c f i m a b * wigner6j c' f' i m a b) := by ring
                _ = _ := by rw [hs, one_mul]
            · ring
      _ = ∑ m ∈ clebschGordanRange a i,
            ((h : ℝ) + 1) * ((m : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
              wigner6j b e h d m f * wigner6j b e h d m f' *
              wigner6j c f i m a b * wigner6j c' f' i m a b := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.sum_ite_eq (clebschGordanRange a i) m]
            simp [hm]
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      (∑ m ∈ clebschGordanRange a i, ∑ h ∈ clebschGordanRange b e,
        ((h : ℝ) + 1) * ((m : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
          wigner6j b e h d m f * wigner6j b e h d m f' *
          wigner6j c f i m a b * wigner6j c' f' i m a b) =
      (if f = f' then 1 else 0) *
        ∑ m ∈ clebschGordanRange a i,
          ((m : ℝ) + 1) * ((c : ℝ) + 1) *
            wigner6j c f i m a b * wigner6j c' f' i m a b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc (∑ h ∈ clebschGordanRange b e,
            ((h : ℝ) + 1) * ((m : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
              wigner6j b e h d m f * wigner6j b e h d m f' *
              wigner6j c f i m a b * wigner6j c' f' i m a b)
        = (((m : ℝ) + 1) * ((c : ℝ) + 1) * wigner6j c' f' i m a b) *
            ((∑ h ∈ clebschGordanRange b e,
              ((h : ℝ) + 1) * ((f : ℝ) + 1) *
                wigner6j b e h d m f * wigner6j b e h d m f') * wigner6j c f i m a b) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            ring
      _ = (((m : ℝ) + 1) * ((c : ℝ) + 1) * wigner6j c' f' i m a b) *
            ((if f = f' then 1 else 0) * wigner6j c f i m a b) := by
            rw [sum_h_collapse b e d m f f' c i a h2]
      _ = _ := by ring
  rw [hstep2]
  by_cases hff : f = f'
  · subst hff
    simp only [ite_true, and_true, one_mul]
    have hif : triangleAdmissible i f c := by
      obtain ⟨t1, t2, t3, t4⟩ := h3
      unfold triangleAdmissible SpinLabel at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hac : triangleAdmissible a c b := by
      obtain ⟨t1, t2, t3, t4⟩ := h1
      unfold triangleAdmissible SpinLabel at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hrew :
        (∑ m ∈ clebschGordanRange a i,
          ((m : ℝ) + 1) * ((c : ℝ) + 1) *
            wigner6j c f i m a b * wigner6j c' f i m a b) =
        ∑ m ∈ clebschGordanRange a i,
          ((m : ℝ) + 1) * ((c : ℝ) + 1) *
            wigner6j a i m f b c * wigner6j a i m f b c' := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [wigner6j_rearrange_9j c f i m a b, wigner6j_rearrange_9j c' f i m a b]
    rw [hrew]
    exact wigner6j_orthogonality_left a i f b c c' hif hac
  · simp [hff]

theorem wigner9j_orthogonality_rows (a d b e i g g' h h' : SpinLabel)
    (h1 : triangleAdmissible a d g) (h2 : triangleAdmissible b e h)
    (h3 : triangleAdmissible g h i) :
    (∑ c ∈ clebschGordanRange a b, ∑ f ∈ clebschGordanRange d e,
      ((c : ℝ) + 1) * ((f : ℝ) + 1) * ((g : ℝ) + 1) * ((h : ℝ) + 1) *
        wigner9j a b c d e f g h i * wigner9j a b c d e f g' h' i) =
      if g = g' ∧ h = h' then 1 else 0 := by
  have hrew :
      (∑ c ∈ clebschGordanRange a b, ∑ f ∈ clebschGordanRange d e,
        ((c : ℝ) + 1) * ((f : ℝ) + 1) * ((g : ℝ) + 1) * ((h : ℝ) + 1) *
          wigner9j a b c d e f g h i * wigner9j a b c d e f g' h' i) =
      ∑ c ∈ clebschGordanRange a b, ∑ f ∈ clebschGordanRange d e,
        ((c : ℝ) + 1) * ((f : ℝ) + 1) * ((g : ℝ) + 1) * ((h : ℝ) + 1) *
          wigner9j a d g b e h c f i * wigner9j a d g' b e h' c f i := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => ?_
    rw [wigner9j_transpose a b c d e f g h i, wigner9j_transpose a b c d e f g' h' i]
  rw [hrew]
  exact wigner9j_orthogonality_cols a d b e i g g' h h' h1 h2 h3

theorem wigner9j_eq_zero_of_not_row_col_admissible {a b c d e f g h i : SpinLabel}
    (hnot : ¬ (triangleAdmissible a b c ∧ triangleAdmissible d e f ∧
      triangleAdmissible g h i ∧ triangleAdmissible a d g ∧
      triangleAdmissible b e h ∧ triangleAdmissible c f i)) :
    wigner9j a b c d e f g h i = 0 := by
  unfold wigner9j
  apply Finset.sum_eq_zero
  intro m _
  by_cases h1 : tetAdmissible a d g h i m
  · by_cases h2 : tetAdmissible b e h d m f
    · by_cases h3 : tetAdmissible c f i m a b
      · exfalso
        apply hnot
        refine ⟨?_, h2.2.2.1, ?_, h1.1, h2.1, h3.1⟩
        · obtain ⟨t1, t2, t3, t4⟩ := h3.2.1
          unfold triangleAdmissible SpinLabel at *
          exact ⟨by omega, by omega, by omega, by omega⟩
        · obtain ⟨t1, t2, t3, t4⟩ := h1.2.2.2
          unfold triangleAdmissible SpinLabel at *
          exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [wigner6j_eq_zero_of_not_tetAdmissible h3]; ring
    · rw [wigner6j_eq_zero_of_not_tetAdmissible h2]; ring
  · rw [wigner6j_eq_zero_of_not_tetAdmissible h1]; ring

theorem wigner9j_sq_le_inv_dim (a b c d e f g h i : SpinLabel) :
    ((c : ℝ) + 1) * ((f : ℝ) + 1) * ((g : ℝ) + 1) * ((h : ℝ) + 1) *
      (wigner9j a b c d e f g h i) ^ 2 ≤ 1 := by
  by_cases hadm : triangleAdmissible a b c ∧ triangleAdmissible d e f ∧
      triangleAdmissible g h i ∧ triangleAdmissible a d g ∧
      triangleAdmissible b e h ∧ triangleAdmissible c f i
  · obtain ⟨h1, h2, _, h4, h5, h6⟩ := hadm
    have horth := wigner9j_orthogonality_cols a b d e i c c f f h1 h2 h6
    simp only [and_self, ite_true] at horth
    have hg : g ∈ clebschGordanRange a d :=
      (triangleAdmissible_iff_mem_clebschGordanRange a d g).mp h4
    have hh : h ∈ clebschGordanRange b e :=
      (triangleAdmissible_iff_mem_clebschGordanRange b e h).mp h5
    have hnonneg : ∀ x y : SpinLabel,
        0 ≤ ((x : ℝ) + 1) * ((y : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
          wigner9j a b c d e f x y i * wigner9j a b c d e f x y i := by
      intro x y
      have heq : ((x : ℝ) + 1) * ((y : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
          wigner9j a b c d e f x y i * wigner9j a b c d e f x y i =
          ((x : ℝ) + 1) * ((y : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
            (wigner9j a b c d e f x y i) ^ 2 := by ring
      rw [heq]; positivity
    calc ((c : ℝ) + 1) * ((f : ℝ) + 1) * ((g : ℝ) + 1) * ((h : ℝ) + 1) *
          (wigner9j a b c d e f g h i) ^ 2
        = ((g : ℝ) + 1) * ((h : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
            wigner9j a b c d e f g h i * wigner9j a b c d e f g h i := by ring
      _ ≤ ∑ y ∈ clebschGordanRange b e,
            ((g : ℝ) + 1) * ((y : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
              wigner9j a b c d e f g y i * wigner9j a b c d e f g y i :=
          Finset.single_le_sum (fun y _ => hnonneg g y) hh
      _ ≤ ∑ x ∈ clebschGordanRange a d, ∑ y ∈ clebschGordanRange b e,
            ((x : ℝ) + 1) * ((y : ℝ) + 1) * ((c : ℝ) + 1) * ((f : ℝ) + 1) *
              wigner9j a b c d e f x y i * wigner9j a b c d e f x y i :=
          Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnonneg x y) hg
      _ = 1 := horth
  · rw [wigner9j_eq_zero_of_not_row_col_admissible hadm]
    norm_num

theorem wigner9j_half_all_singlet : wigner9j 1 1 0 1 1 0 0 0 0 = 1 / 2 := by
  have h1 := wigner9j_swap_row13 0 0 0 1 1 0 1 1 0
  have h2 := wigner9j_swap_col13 0 0 0 0 1 1 0 1 1
  have h3 := wigner9j_zero_top_left 0 0 1 1 1 1
  have htri : triangleAdmissible 1 1 0 := by
    unfold triangleAdmissible SpinLabel; decide
  have h6 := wigner6j_zero_left htri
  have hsq4 : Real.sqrt (1 / (((1 : ℝ) + 1) * ((1 : ℝ) + 1))) = 1 / 2 := by
    rw [show (1 : ℝ) / (((1 : ℝ) + 1) * ((1 : ℝ) + 1)) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  have hsq1 : Real.sqrt (1 / (((0 : ℝ) + 1) * ((0 : ℝ) + 1))) = 1 := by
    rw [show (1 : ℝ) / (((0 : ℝ) + 1) * ((0 : ℝ) + 1)) = 1 by norm_num, Real.sqrt_one]
  rw [h1, h2, h3, h6]
  simp only [Nat.cast_zero, Nat.cast_one]
  rw [hsq4, hsq1]
  norm_num [triPeri]

theorem wigner9j_half_singlet_triplet_sq :
    (wigner9j 1 1 0 1 1 0 2 2 0) ^ 2 = 1 / 12 := by
  have h1 := wigner9j_swap_row13 2 2 0 1 1 0 1 1 0
  have h2 := wigner9j_swap_col13 0 2 2 0 1 1 0 1 1
  have h3 := wigner9j_sq_zero_top_left 2 0 1 1 1 1
  have hflip : wigner6j 2 1 1 0 1 1 = wigner6j 0 1 1 2 1 1 :=
    wigner6j_flip12 0 1 1 2 1 1
  have htri : triangleAdmissible 1 1 2 := by
    unfold triangleAdmissible SpinLabel; decide
  have h6 := wigner6j_zero_left htri
  have hsq1 : (wigner9j 1 1 0 1 1 0 2 2 0) ^ 2 = (wigner9j 0 2 2 0 1 1 0 1 1) ^ 2 := by
    rw [h1, h2]
    norm_num
  have h6sq : (wigner6j 0 1 1 2 1 1) ^ 2 = 1 / 4 := by
    rw [h6, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by positivity)]
    norm_num
  rw [hsq1, h3, hflip, h6sq]
  norm_num

theorem wigner9j_half_orthogonality_witness :
    (1 : ℝ) * (wigner9j 1 1 0 1 1 0 0 0 0) ^ 2 +
      9 * (wigner9j 1 1 0 1 1 0 2 2 0) ^ 2 = 1 := by
  rw [wigner9j_half_all_singlet, wigner9j_half_singlet_triplet_sq]
  norm_num

theorem wigner9j_negative_control :
    wigner9j 1 1 1 1 1 0 0 0 0 = 0 := by
  apply wigner9j_eq_zero_of_not_row_col_admissible
  intro h
  have hpar := h.1.2.2.2
  unfold SpinLabel at hpar
  omega

assert_pure_kernel wigner9j_diag_cycle
assert_pure_kernel wigner9j_swap_col12
assert_pure_kernel wigner9j_swap_col13
assert_pure_kernel wigner9j_cycle_cols
assert_pure_kernel wigner9j_swap_row23
assert_pure_kernel wigner9j_swap_row12
assert_pure_kernel wigner9j_swap_row13
assert_pure_kernel wigner9j_cycle_rows
assert_pure_kernel wigner9jMatrix_perm_cols
assert_pure_kernel wigner9jMatrix_transpose
assert_pure_kernel wigner9jMatrix_perm_rows
assert_pure_kernel wigner9jSymmAction_mul
assert_pure_kernel wigner9jCoordPerm_injective
assert_pure_kernel wigner9jSymmAction_faithful
assert_pure_kernel wigner9j_symmetry_group_72
assert_pure_kernel wigner9jGroup_card
assert_pure_kernel wigner9jCoordPerm_image_card
assert_pure_kernel wigner9j_orthogonality_cols
assert_pure_kernel wigner9j_orthogonality_rows
assert_pure_kernel wigner9j_eq_zero_of_not_row_col_admissible
assert_pure_kernel wigner9j_sq_le_inv_dim
assert_pure_kernel wigner9j_half_all_singlet
assert_pure_kernel wigner9j_half_singlet_triplet_sq
assert_pure_kernel wigner9j_half_orthogonality_witness
assert_pure_kernel wigner9j_negative_control

assert_no_sorry wigner9jSymmAction_mul
assert_no_sorry wigner9jCoordPerm_injective
assert_no_sorry wigner9jSymmAction_faithful
assert_no_sorry wigner9j_symmetry_group_72
assert_no_sorry wigner9jGroup_card
assert_no_sorry wigner9jCoordPerm_image_card
assert_no_sorry wigner9j_orthogonality_cols
assert_no_sorry wigner9j_orthogonality_rows
assert_no_sorry wigner9j_sq_le_inv_dim
assert_no_sorry wigner9j_half_all_singlet
assert_no_sorry wigner9j_half_singlet_triplet_sq
assert_no_sorry wigner9j_half_orthogonality_witness
assert_no_sorry wigner9j_negative_control

end PhysProof.SU2Wigner9j
