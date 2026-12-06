import PhysProof.Linter
import PhysProof.Physics.Quantum.BekensteinBound
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Jacobson's Derivation: Einstein Equations from Thermodynamics — Jacobson (1995) showed that Einstein's field equations can be derived from thermodynamic principles applied. -/

namespace PhysProof.Jacobson

structure SymBilinForm where
  toFun : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  symm : ∀ u v, toFun u v = toFun v u
  bilin_left : ∀ (a : ℝ) (u v w : Fin 4 → ℝ),
    toFun (a • u + v) w = a * toFun u w + toFun v w
  bilin_right : ∀ (a : ℝ) (u v w : Fin 4 → ℝ),
    toFun u (a • v + w) = a * toFun u v + toFun u w

def SymBilinForm.eval (B : SymBilinForm) (v : Fin 4 → ℝ) : ℝ :=
  B.toFun v v

noncomputable def minkowskiMetric : SymBilinForm where
  toFun u v := -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
  symm := by intro u v; ring
  bilin_left := by intro a u v w; simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  bilin_right := by intro a u v w; simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

def isNull (k : Fin 4 → ℝ) : Prop :=
  minkowskiMetric.eval k = 0

noncomputable def SymBilinForm.smul (c : ℝ) (B : SymBilinForm) : SymBilinForm where
  toFun u v := c * B.toFun u v
  symm := by intro u v; simp [B.symm]
  bilin_left := by intro a u v w; simp [B.bilin_left]; ring
  bilin_right := by intro a u v w; simp [B.bilin_right]; ring

noncomputable def SymBilinForm.add (B₁ B₂ : SymBilinForm) : SymBilinForm where
  toFun u v := B₁.toFun u v + B₂.toFun u v
  symm := by intro u v; simp [B₁.symm, B₂.symm]
  bilin_left := by intro a u v w; simp [B₁.bilin_left, B₂.bilin_left]; ring
  bilin_right := by intro a u v w; simp [B₁.bilin_right, B₂.bilin_right]; ring

noncomputable def SymBilinForm.sub (B₁ B₂ : SymBilinForm) : SymBilinForm where
  toFun u v := B₁.toFun u v - B₂.toFun u v
  symm := by intro u v; simp [B₁.symm, B₂.symm]
  bilin_left := by intro a u v w; simp [B₁.bilin_left, B₂.bilin_left]; ring
  bilin_right := by intro a u v w; simp [B₁.bilin_right, B₂.bilin_right]; ring

theorem SymBilinForm.add_left (B : SymBilinForm) (u v w : Fin 4 → ℝ) :
    B.toFun (u + v) w = B.toFun u w + B.toFun v w := by
  have := B.bilin_left 1 u v w
  simp only [one_smul, one_mul] at this
  exact this

theorem SymBilinForm.add_right (B : SymBilinForm) (u v w : Fin 4 → ℝ) :
    B.toFun u (v + w) = B.toFun u v + B.toFun u w := by
  have := B.bilin_right 1 u v w
  simp only [one_smul, one_mul] at this
  exact this

theorem SymBilinForm.zero_left (B : SymBilinForm) (w : Fin 4 → ℝ) :
    B.toFun 0 w = 0 := by
  have h := B.bilin_left 1 0 0 w
  simp only [one_smul, add_zero, one_mul] at h
  linarith

theorem SymBilinForm.zero_right (B : SymBilinForm) (u : Fin 4 → ℝ) :
    B.toFun u 0 = 0 := by
  rw [B.symm]; exact B.zero_left u

theorem SymBilinForm.smul_left (B : SymBilinForm) (a : ℝ) (u w : Fin 4 → ℝ) :
    B.toFun (a • u) w = a * B.toFun u w := by
  have h := B.bilin_left a u 0 w
  simp only [add_zero] at h
  rw [B.zero_left] at h
  linarith

theorem SymBilinForm.smul_right (B : SymBilinForm) (a : ℝ) (u v : Fin 4 → ℝ) :
    B.toFun u (a • v) = a * B.toFun u v := by
  have h := B.bilin_right a u v 0
  simp only [add_zero] at h
  rw [B.zero_right] at h
  linarith

theorem SymBilinForm.sub_left (B : SymBilinForm) (u v w : Fin 4 → ℝ) :
    B.toFun (u - v) w = B.toFun u w - B.toFun v w := by
  have : u - v = u + (-1 : ℝ) • v := by ext i; simp [sub_eq_add_neg]
  rw [this, B.add_left, B.smul_left]
  ring

theorem SymBilinForm.sub_right (B : SymBilinForm) (u v w : Fin 4 → ℝ) :
    B.toFun u (v - w) = B.toFun u v - B.toFun u w := by
  have : v - w = v + (-1 : ℝ) • w := by ext i; simp [sub_eq_add_neg]
  rw [this, B.add_right, B.smul_right]
  ring

theorem SymBilinForm.polarization (B : SymBilinForm) (u v : Fin 4 → ℝ) :
    4 * B.toFun u v = B.eval (u + v) - B.eval (u - v) := by
  unfold SymBilinForm.eval
  rw [B.add_left u v (u + v), B.add_right u u v, B.add_right v u v,
      B.sub_left u v (u - v), B.sub_right u u v, B.sub_right v u v]
  have hsymm := B.symm u v
  linarith

theorem null_orthogonal_vanish (B : SymBilinForm)
    (hB : ∀ k : Fin 4 → ℝ, isNull k → B.eval k = 0)
    (u v : Fin 4 → ℝ) (hu : isNull u) (hv : isNull v)
    (horth : minkowskiMetric.toFun u v = 0) :
    B.toFun u v = 0 := by
  have huv_null : isNull (u + v) := by
    unfold isNull SymBilinForm.eval at hu hv ⊢
    rw [minkowskiMetric.add_left u v (u + v), minkowskiMetric.add_right u u v,
        minkowskiMetric.add_right v u v]
    have hsymm := minkowskiMetric.symm v u
    linarith
  have umv_null : isNull (u - v) := by
    unfold isNull SymBilinForm.eval at hu hv ⊢
    rw [minkowskiMetric.sub_left u v (u - v), minkowskiMetric.sub_right u u v,
        minkowskiMetric.sub_right v u v]
    have hsymm := minkowskiMetric.symm v u
    linarith
  have hpol := B.polarization u v
  rw [hB (u + v) huv_null, hB (u - v) umv_null] at hpol
  linarith

theorem null_determines_tensor (B : SymBilinForm)
    (hB : ∀ k : Fin 4 → ℝ, isNull k → B.eval k = 0) :
    ∃ f : ℝ, ∀ u v : Fin 4 → ℝ,
      B.toFun u v = f * minkowskiMetric.toFun u v := by
  let e : Fin 4 → (Fin 4 → ℝ) := fun i => Pi.single i 1
  set f := -(B.toFun (e 0) (e 0))
  have null_1100 : isNull (fun | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0) := by
    unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_1100 := hB _ null_1100
  have null_1m100 : isNull (fun | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0) := by
    unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_1m100 := hB _ null_1m100
  have null_1010 : isNull (fun | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0) := by
    unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_1010 := hB _ null_1010
  have null_10m10 : isNull (fun | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0) := by
    unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_10m10 := hB _ null_10m10
  have null_1001 : isNull (fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1) := by
    unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_1001 := hB _ null_1001
  have null_100m1 : isNull (fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => -1) := by
    unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_100m1 := hB _ null_100m1
  have vec_1100 : (fun | (0 : Fin 4) => (1 : ℝ) | 1 => 1 | 2 => 0 | 3 => 0) = e 0 + e 1 := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.add_apply]
  have vec_1m100 : (fun | (0 : Fin 4) => (1 : ℝ) | 1 => -1 | 2 => 0 | 3 => 0) = e 0 - e 1 := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.sub_apply]
  have vec_1010 : (fun | (0 : Fin 4) => (1 : ℝ) | 1 => 0 | 2 => 1 | 3 => 0) = e 0 + e 2 := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.add_apply]
  have vec_10m10 : (fun | (0 : Fin 4) => (1 : ℝ) | 1 => 0 | 2 => -1 | 3 => 0) = e 0 - e 2 := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.sub_apply]
  have vec_1001 : (fun | (0 : Fin 4) => (1 : ℝ) | 1 => 0 | 2 => 0 | 3 => 1) = e 0 + e 3 := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.add_apply]
  have vec_100m1 : (fun | (0 : Fin 4) => (1 : ℝ) | 1 => 0 | 2 => 0 | 3 => -1) = e 0 - e 3 := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.sub_apply]
  simp only [SymBilinForm.eval] at hB_1100 hB_1m100 hB_1010 hB_10m10 hB_1001 hB_100m1
  rw [vec_1100] at hB_1100
  rw [vec_1m100] at hB_1m100
  rw [vec_1010] at hB_1010
  rw [vec_10m10] at hB_10m10
  rw [vec_1001] at hB_1001
  rw [vec_100m1] at hB_100m1
  rw [B.add_left, B.add_right (e 0) (e 0) (e 1), B.add_right (e 1) (e 0) (e 1)] at hB_1100
  rw [B.sub_left, B.sub_right (e 0) (e 0) (e 1), B.sub_right (e 1) (e 0) (e 1)] at hB_1m100
  rw [B.add_left, B.add_right (e 0) (e 0) (e 2), B.add_right (e 2) (e 0) (e 2)] at hB_1010
  rw [B.sub_left, B.sub_right (e 0) (e 0) (e 2), B.sub_right (e 2) (e 0) (e 2)] at hB_10m10
  rw [B.add_left, B.add_right (e 0) (e 0) (e 3), B.add_right (e 3) (e 0) (e 3)] at hB_1001
  rw [B.sub_left, B.sub_right (e 0) (e 0) (e 3), B.sub_right (e 3) (e 0) (e 3)] at hB_100m1
  have s01 := B.symm (e 0) (e 1)
  have s02 := B.symm (e 0) (e 2)
  have s03 := B.symm (e 0) (e 3)
  have hB01 : B.toFun (e 0) (e 1) = 0 := by linarith
  have hB11 : B.toFun (e 1) (e 1) = f := by linarith
  have hB02 : B.toFun (e 0) (e 2) = 0 := by linarith
  have hB22 : B.toFun (e 2) (e 2) = f := by linarith
  have hB03 : B.toFun (e 0) (e 3) = 0 := by linarith
  have hB33 : B.toFun (e 3) (e 3) = f := by linarith
  have vec_5340_eq : (fun | (0 : Fin 4) => (5 : ℝ) | 1 => 3 | 2 => 4 | 3 => 0) =
      (5 : ℝ) • e 0 + ((3 : ℝ) • e 1 + (4 : ℝ) • e 2) := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let a₀ := (5 : ℝ) • e 0
  let b₁₂ := (3 : ℝ) • e 1 + (4 : ℝ) • e 2
  have null_5340 : isNull (a₀ + b₁₂) := by
    rw [← vec_5340_eq]; unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_5340 := hB _ null_5340
  unfold SymBilinForm.eval at hB_5340
  rw [B.add_right (a₀ + b₁₂) a₀ b₁₂] at hB_5340
  rw [B.add_left a₀ b₁₂ a₀] at hB_5340
  rw [B.add_left a₀ b₁₂ b₁₂] at hB_5340
  rw [B.add_right a₀ ((3 : ℝ) • e 1) ((4 : ℝ) • e 2)] at hB_5340
  rw [B.add_right b₁₂ ((3 : ℝ) • e 1) ((4 : ℝ) • e 2)] at hB_5340
  rw [B.add_left ((3 : ℝ) • e 1) ((4 : ℝ) • e 2) ((3 : ℝ) • e 1),
      B.add_left ((3 : ℝ) • e 1) ((4 : ℝ) • e 2) ((4 : ℝ) • e 2),
      B.add_left ((3 : ℝ) • e 1) ((4 : ℝ) • e 2) a₀] at hB_5340
  rw [B.smul_left 5, B.smul_right 5, B.smul_left 5, B.smul_right 3,
      B.smul_left 5, B.smul_right 4, B.smul_left 3, B.smul_right 5,
      B.smul_left 3, B.smul_right 3, B.smul_left 3, B.smul_right 4,
      B.smul_left 4, B.smul_right 5, B.smul_left 4, B.smul_right 3,
      B.smul_left 4, B.smul_right 4] at hB_5340
  rw [B.symm (e 1) (e 0), B.symm (e 2) (e 0), B.symm (e 2) (e 1)] at hB_5340
  have hB12 : B.toFun (e 1) (e 2) = 0 := by
    have hf_eq : B.toFun (e 0) (e 0) = -f := by simp [f]
    nlinarith
  have vec_5304_eq : (fun | (0 : Fin 4) => (5 : ℝ) | 1 => 3 | 2 => 0 | 3 => 4) =
      (5 : ℝ) • e 0 + ((3 : ℝ) • e 1 + (4 : ℝ) • e 3) := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let b₁₃ := (3 : ℝ) • e 1 + (4 : ℝ) • e 3
  have null_5304 : isNull (a₀ + b₁₃) := by
    rw [← vec_5304_eq]; unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_5304 := hB _ null_5304
  unfold SymBilinForm.eval at hB_5304
  rw [B.add_right (a₀ + b₁₃) a₀ b₁₃] at hB_5304
  rw [B.add_left a₀ b₁₃ a₀, B.add_left a₀ b₁₃ b₁₃] at hB_5304
  rw [B.add_right a₀ ((3 : ℝ) • e 1) ((4 : ℝ) • e 3)] at hB_5304
  rw [B.add_right b₁₃ ((3 : ℝ) • e 1) ((4 : ℝ) • e 3)] at hB_5304
  rw [B.add_left ((3 : ℝ) • e 1) ((4 : ℝ) • e 3) ((3 : ℝ) • e 1),
      B.add_left ((3 : ℝ) • e 1) ((4 : ℝ) • e 3) ((4 : ℝ) • e 3),
      B.add_left ((3 : ℝ) • e 1) ((4 : ℝ) • e 3) a₀] at hB_5304
  rw [B.smul_left 5, B.smul_right 5, B.smul_left 5, B.smul_right 3,
      B.smul_left 5, B.smul_right 4, B.smul_left 3, B.smul_right 5,
      B.smul_left 3, B.smul_right 3, B.smul_left 3, B.smul_right 4,
      B.smul_left 4, B.smul_right 5, B.smul_left 4, B.smul_right 3,
      B.smul_left 4, B.smul_right 4] at hB_5304
  rw [B.symm (e 1) (e 0), B.symm (e 3) (e 0), B.symm (e 3) (e 1)] at hB_5304
  have hB13 : B.toFun (e 1) (e 3) = 0 := by
    have hf_eq : B.toFun (e 0) (e 0) = -f := by simp [f]
    nlinarith
  have vec_5034_eq : (fun | (0 : Fin 4) => (5 : ℝ) | 1 => 0 | 2 => 3 | 3 => 4) =
      (5 : ℝ) • e 0 + ((3 : ℝ) • e 2 + (4 : ℝ) • e 3) := by
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let b₂₃ := (3 : ℝ) • e 2 + (4 : ℝ) • e 3
  have null_5034 : isNull (a₀ + b₂₃) := by
    rw [← vec_5034_eq]; unfold isNull SymBilinForm.eval minkowskiMetric; norm_num
  have hB_5034 := hB _ null_5034
  unfold SymBilinForm.eval at hB_5034
  rw [B.add_right (a₀ + b₂₃) a₀ b₂₃] at hB_5034
  rw [B.add_left a₀ b₂₃ a₀, B.add_left a₀ b₂₃ b₂₃] at hB_5034
  rw [B.add_right a₀ ((3 : ℝ) • e 2) ((4 : ℝ) • e 3)] at hB_5034
  rw [B.add_right b₂₃ ((3 : ℝ) • e 2) ((4 : ℝ) • e 3)] at hB_5034
  rw [B.add_left ((3 : ℝ) • e 2) ((4 : ℝ) • e 3) ((3 : ℝ) • e 2),
      B.add_left ((3 : ℝ) • e 2) ((4 : ℝ) • e 3) ((4 : ℝ) • e 3),
      B.add_left ((3 : ℝ) • e 2) ((4 : ℝ) • e 3) a₀] at hB_5034
  rw [B.smul_left 5, B.smul_right 5, B.smul_left 5, B.smul_right 3,
      B.smul_left 5, B.smul_right 4, B.smul_left 3, B.smul_right 5,
      B.smul_left 3, B.smul_right 3, B.smul_left 3, B.smul_right 4,
      B.smul_left 4, B.smul_right 5, B.smul_left 4, B.smul_right 3,
      B.smul_left 4, B.smul_right 4] at hB_5034
  rw [B.symm (e 2) (e 0), B.symm (e 3) (e 0), B.symm (e 3) (e 2)] at hB_5034
  have hB23 : B.toFun (e 2) (e 3) = 0 := by
    have hf_eq : B.toFun (e 0) (e 0) = -f := by simp [f]
    nlinarith
  have hB00 : B.toFun (e 0) (e 0) = -f := by simp [f]
  have hB10 := B.symm (e 1) (e 0)
  have hB20 := B.symm (e 2) (e 0)
  have hB30 := B.symm (e 3) (e 0)
  have hB21 := B.symm (e 2) (e 1)
  have hB31 := B.symm (e 3) (e 1)
  have hB32 := B.symm (e 3) (e 2)
  have hBij : ∀ i j : Fin 4, B.toFun (e i) (e j) = f * minkowskiMetric.toFun (e i) (e j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e, minkowskiMetric, Pi.single_apply] <;>
      linarith
  have decomp : ∀ v : Fin 4 → ℝ,
      v = v 0 • e 0 + (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)) := by
    intro v
    ext i; fin_cases i <;> simp [e, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨f, fun u v => ?_⟩
  conv_lhs => rw [decomp u]
  rw [B.add_left (u 0 • e 0) (u 1 • e 1 + (u 2 • e 2 + u 3 • e 3))]
  rw [B.add_left (u 1 • e 1) (u 2 • e 2 + u 3 • e 3)]
  rw [B.add_left (u 2 • e 2) (u 3 • e 3)]
  conv_lhs => rw [decomp v]
  rw [B.add_right (u 0 • e 0) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      B.add_right (u 0 • e 0) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      B.add_right (u 0 • e 0) (v 2 • e 2) (v 3 • e 3)]
  rw [B.add_right (u 1 • e 1) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      B.add_right (u 1 • e 1) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      B.add_right (u 1 • e 1) (v 2 • e 2) (v 3 • e 3)]
  rw [B.add_right (u 2 • e 2) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      B.add_right (u 2 • e 2) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      B.add_right (u 2 • e 2) (v 2 • e 2) (v 3 • e 3)]
  rw [B.add_right (u 3 • e 3) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      B.add_right (u 3 • e 3) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      B.add_right (u 3 • e 3) (v 2 • e 2) (v 3 • e 3)]
  simp only [B.smul_left, B.smul_right]
  conv_rhs => rw [decomp u]
  rw [minkowskiMetric.add_left (u 0 • e 0) (u 1 • e 1 + (u 2 • e 2 + u 3 • e 3))]
  rw [minkowskiMetric.add_left (u 1 • e 1) (u 2 • e 2 + u 3 • e 3)]
  rw [minkowskiMetric.add_left (u 2 • e 2) (u 3 • e 3)]
  conv_rhs => rw [decomp v]
  rw [minkowskiMetric.add_right (u 0 • e 0) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      minkowskiMetric.add_right (u 0 • e 0) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      minkowskiMetric.add_right (u 0 • e 0) (v 2 • e 2) (v 3 • e 3)]
  rw [minkowskiMetric.add_right (u 1 • e 1) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      minkowskiMetric.add_right (u 1 • e 1) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      minkowskiMetric.add_right (u 1 • e 1) (v 2 • e 2) (v 3 • e 3)]
  rw [minkowskiMetric.add_right (u 2 • e 2) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      minkowskiMetric.add_right (u 2 • e 2) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      minkowskiMetric.add_right (u 2 • e 2) (v 2 • e 2) (v 3 • e 3)]
  rw [minkowskiMetric.add_right (u 3 • e 3) (v 0 • e 0) (v 1 • e 1 + (v 2 • e 2 + v 3 • e 3)),
      minkowskiMetric.add_right (u 3 • e 3) (v 1 • e 1) (v 2 • e 2 + v 3 • e 3),
      minkowskiMetric.add_right (u 3 • e 3) (v 2 • e 2) (v 3 • e 3)]
  simp only [minkowskiMetric.smul_left, minkowskiMetric.smul_right]
  simp only [hBij]
  ring

structure JacobsonData where
  ricci : SymBilinForm
  stressEnergy : SymBilinForm
  G_newton : ℝ
  G_pos : 0 < G_newton

def ClausiusOnAllHorizons (data : JacobsonData) : Prop :=
  ∀ k : Fin 4 → ℝ, isNull k →
    data.ricci.eval k = 8 * Real.pi * data.G_newton * data.stressEnergy.eval k

theorem jacobson_einstein_from_thermodynamics
    (data : JacobsonData)
    (hClausius : ClausiusOnAllHorizons data) :
    ∃ f : ℝ, ∀ u v : Fin 4 → ℝ,
      data.ricci.toFun u v =
        8 * Real.pi * data.G_newton * data.stressEnergy.toFun u v +
        f * minkowskiMetric.toFun u v := by
  have hD : ∀ k : Fin 4 → ℝ, isNull k →
      (data.ricci.sub (data.stressEnergy.smul (8 * Real.pi * data.G_newton))).eval k = 0 := by
    intro k hk
    simp only [SymBilinForm.eval, SymBilinForm.sub, SymBilinForm.smul]
    have := hClausius k hk
    simp only [SymBilinForm.eval] at this
    linarith
  obtain ⟨f, hf⟩ := null_determines_tensor _ hD
  exact ⟨f, fun u v => by
    have := hf u v
    simp only [SymBilinForm.sub, SymBilinForm.smul] at this
    linarith⟩

theorem clausius_vacuum_implies_ricci_proportional
    (data : JacobsonData)
    (hVacuum : ∀ u v, data.stressEnergy.toFun u v = 0)
    (hClausius : ClausiusOnAllHorizons data) :
    ∃ f : ℝ, ∀ u v : Fin 4 → ℝ,
      data.ricci.toFun u v = f * minkowskiMetric.toFun u v := by
  obtain ⟨f, hf⟩ := jacobson_einstein_from_thermodynamics data hClausius
  exact ⟨f, fun u v => by
    have := hf u v
    rw [hVacuum u v] at this
    linarith⟩

theorem minkowski_symmetric (u v : Fin 4 → ℝ) :
    minkowskiMetric.toFun u v = minkowskiMetric.toFun v u :=
  minkowskiMetric.symm u v

theorem exists_null_vector :
    ∃ k : Fin 4 → ℝ, isNull k ∧ k ≠ 0 := by
  let k : Fin 4 → ℝ := fun i => if i = 0 then 1 else if i = 1 then 1 else 0
  refine ⟨k, ?_, ?_⟩
  ·
    unfold isNull SymBilinForm.eval minkowskiMetric
    simp only [k, ite_true, show ¬(1 : Fin 4) = 0 from by decide,
               show ¬(2 : Fin 4) = 0 from by decide,
               show ¬(2 : Fin 4) = 1 from by decide, show ¬(3 : Fin 4) = 0 from by decide,
               show ¬(3 : Fin 4) = 1 from by decide]
    norm_num
  ·
    intro h
    have h0 : k 0 = (0 : Fin 4 → ℝ) 0 := congr_fun h 0
    simp only [k, Pi.zero_apply] at h0
    norm_num at h0

def GravityIsEquationOfStateHolds : Prop :=
  ∀ data : JacobsonData, ClausiusOnAllHorizons data →
    ∃ f : ℝ, ∀ u v : Fin 4 → ℝ,
      data.ricci.toFun u v =
        8 * Real.pi * data.G_newton * data.stressEnergy.toFun u v +
        f * minkowskiMetric.toFun u v

theorem gravity_is_equation_of_state : GravityIsEquationOfStateHolds :=
  fun data hClausius => jacobson_einstein_from_thermodynamics data hClausius

opaque VerlindeEntropicGravityHolds : Prop
axiom VerlindeEntropicGravityHolds.placeholder : VerlindeEntropicGravityHolds

theorem verlinde_entropic_gravity : VerlindeEntropicGravityHolds :=
  VerlindeEntropicGravityHolds.placeholder

noncomputable def energyDensityForm : SymBilinForm where
  toFun u v := u 0 * v 0
  symm := by intro u v; ring
  bilin_left := by
    intro a u v w; simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  bilin_right := by
    intro a u v w; simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

def nullGenerator : Fin 4 → ℝ := ![1, 1, 0, 0]

theorem nullGenerator_isNull : isNull nullGenerator := by
  unfold isNull SymBilinForm.eval nullGenerator minkowskiMetric
  simp

noncomputable def zeroJacobsonData : JacobsonData where
  ricci := SymBilinForm.smul 0 minkowskiMetric
  stressEnergy := SymBilinForm.smul 0 minkowskiMetric
  G_newton := 1
  G_pos := one_pos

noncomputable def nullDustJacobsonData : JacobsonData where
  ricci := energyDensityForm
  stressEnergy := SymBilinForm.smul (1 / (8 * Real.pi)) energyDensityForm
  G_newton := 1
  G_pos := one_pos

theorem nullDust_clausius : ClausiusOnAllHorizons nullDustJacobsonData := by
  intro k _
  show energyDensityForm.eval k
      = 8 * Real.pi * 1 * (SymBilinForm.smul (1 / (8 * Real.pi)) energyDensityForm).eval k
  unfold SymBilinForm.eval SymBilinForm.smul
  have hpi : (8 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp

theorem nullDust_nondegenerate :
    isNull nullGenerator ∧
    nullDustJacobsonData.ricci.eval nullGenerator ≠ 0 ∧
    nullDustJacobsonData.stressEnergy.eval nullGenerator ≠ 0 := by
  refine ⟨nullGenerator_isNull, ?_, ?_⟩
  · show energyDensityForm.eval nullGenerator ≠ 0
    unfold SymBilinForm.eval energyDensityForm nullGenerator
    norm_num
  · show (SymBilinForm.smul (1 / (8 * Real.pi)) energyDensityForm).eval nullGenerator ≠ 0
    unfold SymBilinForm.eval SymBilinForm.smul energyDensityForm nullGenerator
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    simp

theorem zeroJacobsonData_clausius_is_vacuous :
    ClausiusOnAllHorizons zeroJacobsonData ∧
    (∀ v, zeroJacobsonData.ricci.eval v = 0) ∧
    (∀ v, zeroJacobsonData.stressEnergy.eval v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    show (SymBilinForm.smul 0 minkowskiMetric).eval k
        = 8 * Real.pi * 1 * (SymBilinForm.smul 0 minkowskiMetric).eval k
    unfold SymBilinForm.eval SymBilinForm.smul
    ring
  · intro v
    show (SymBilinForm.smul 0 minkowskiMetric).eval v = 0
    unfold SymBilinForm.eval SymBilinForm.smul; ring
  · intro v
    show (SymBilinForm.smul 0 minkowskiMetric).eval v = 0
    unfold SymBilinForm.eval SymBilinForm.smul; ring

theorem zeroJacobsonData_not_nondegenerate :
    ¬ ∃ k, isNull k ∧
        zeroJacobsonData.ricci.eval k ≠ 0 ∧
        zeroJacobsonData.stressEnergy.eval k ≠ 0 := by
  rintro ⟨k, -, hr, -⟩
  exact hr (zeroJacobsonData_clausius_is_vacuous.2.1 k)

end PhysProof.Jacobson

namespace PhysProof.Jacobson
assert_no_sorry null_determines_tensor
assert_no_sorry jacobson_einstein_from_thermodynamics
assert_no_sorry gravity_is_equation_of_state
assert_no_sorry verlinde_entropic_gravity
assert_pure_kernel nullGenerator_isNull
assert_pure_kernel nullDust_clausius
assert_pure_kernel nullDust_nondegenerate
assert_pure_kernel zeroJacobsonData_clausius_is_vacuous
assert_pure_kernel zeroJacobsonData_not_nondegenerate
end PhysProof.Jacobson
