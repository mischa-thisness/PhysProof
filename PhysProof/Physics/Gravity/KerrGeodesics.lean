import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Linter
import PhysProof.Physics.Gravity.KerrVacuum
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Util.AssertNoSorry

/-! Kerr Geodesics — Equatorial Kerr geodesics only, photon orbits, ISCO, and Penrose split at a single point (no claim that the extracted fragment escapes). -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.Physics.Gravity.KerrVacuum

namespace PhysProof.Physics.Gravity.KerrGeodesics

section GeodesicCore

def bilinearForm (g : Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * g i j * v j

theorem bilinearForm_self (g : Matrix (Fin 4) (Fin 4) ℝ) (v : Coord4) :
    bilinearForm g v v = quadForm g v := rfl

structure IsGeodesicOn (g : Coord4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set Coord4) (I : Set ℝ) (γ v : ℝ → Coord4) : Prop where
  stays : ∀ s ∈ I, γ s ∈ U
  pos_deriv : ∀ s ∈ I, ∀ p : Fin 4, HasDerivAt (fun τ => γ τ p) (v s p) s
  vel_deriv : ∀ s ∈ I, ∀ p : Fin 4,
    HasDerivAt (fun τ => v τ p)
      (-∑ q : Fin 4, ∑ w : Fin 4, christoffel g p q w (γ s) * v s q * v s w) s

def IsEquatorialKerrGeodesic (M a : ℝ) (I : Set ℝ) (γ v : ℝ → Coord4) : Prop :=
  IsGeodesicOn (kerrMetric M a) (kerrDomain M a) I γ v ∧
    ∀ s ∈ I, γ s 2 = Real.pi / 2

def kerrKillingEnergy (M a : ℝ) (x v : Coord4) : ℝ :=
  -(kerrMetric M a x 0 0 * v 0 + kerrMetric M a x 0 3 * v 3)

def kerrKillingAngMom (M a : ℝ) (x v : Coord4) : ℝ :=
  kerrMetric M a x 3 0 * v 0 + kerrMetric M a x 3 3 * v 3

def kerrRadialPoly (M a E L κ r : ℝ) : ℝ :=
  ((r ^ 2 + a ^ 2) * E - a * L) ^ 2 - kerrDelta M a r * (κ * r ^ 2 + (L - a * E) ^ 2)

def kerrRadialPolyDeriv (M a E L κ r : ℝ) : ℝ :=
  4 * r * ((r ^ 2 + a ^ 2) * E - a * L) * E -
    (2 * r - 2 * M) * (κ * r ^ 2 + (L - a * E) ^ 2) -
    2 * κ * r * kerrDelta M a r

def kerrRadialReduced (M a E L κ r : ℝ) : ℝ :=
  (E ^ 2 - κ) * r ^ 3 + 2 * M * κ * r ^ 2 +
    (a ^ 2 * (E ^ 2 - κ) - L ^ 2) * r + 2 * M * (L - a * E) ^ 2

def kerrRadialReducedDeriv (M a E L κ r : ℝ) : ℝ :=
  3 * (E ^ 2 - κ) * r ^ 2 + 4 * M * κ * r + (a ^ 2 * (E ^ 2 - κ) - L ^ 2)

def kerrRadialReducedDeriv2 (M E κ r : ℝ) : ℝ :=
  6 * (E ^ 2 - κ) * r + 4 * M * κ

theorem kerrRadialPoly_eq_mul_reduced (M a E L κ r : ℝ) :
    kerrRadialPoly M a E L κ r = r * kerrRadialReduced M a E L κ r := by
  unfold kerrRadialPoly kerrRadialReduced kerrDelta
  ring

theorem hasDerivAt_kerrRadialPoly (M a E L κ r : ℝ) :
    HasDerivAt (kerrRadialPoly M a E L κ) (kerrRadialPolyDeriv M a E L κ r) r := by
  unfold kerrRadialPoly kerrRadialPolyDeriv kerrDelta
  have h1 : HasDerivAt (fun x => (x ^ 2 + a ^ 2) * E - a * L) (2 * r * E) r := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hp.add_const (a ^ 2)).mul_const E).sub_const (a * L))
  have h1sq : HasDerivAt (fun x => ((x ^ 2 + a ^ 2) * E - a * L) ^ 2)
      (2 * ((r ^ 2 + a ^ 2) * E - a * L) * (2 * r * E)) r := by
    convert h1.mul h1 using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · ring
  have hΔ : HasDerivAt (fun x => x ^ 2 - 2 * M * x + a ^ 2) (2 * r - 2 * M) r := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hl : HasDerivAt (fun x : ℝ => 2 * M * x) (2 * M) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * M)
    simpa using (hp.sub hl).add_const (a ^ 2)
  have h2 : HasDerivAt (fun x => κ * x ^ 2 + (L - a * E) ^ 2) (2 * κ * r) r := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (hp.const_mul κ).add_const ((L - a * E) ^ 2)
  convert h1sq.sub (hΔ.mul h2) using 1
  ring

theorem hasDerivAt_kerrRadialReduced (M a E L κ r : ℝ) :
    HasDerivAt (kerrRadialReduced M a E L κ) (kerrRadialReducedDeriv M a E L κ r) r := by
  unfold kerrRadialReduced kerrRadialReducedDeriv
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  convert (((h3.const_mul (E ^ 2 - κ)).add (h2.const_mul (2 * M * κ))).add
    (h1.const_mul (a ^ 2 * (E ^ 2 - κ) - L ^ 2))).add_const (2 * M * (L - a * E) ^ 2) using 1
  ring

theorem hasDerivAt_kerrRadialReducedDeriv (M a E L κ r : ℝ) :
    HasDerivAt (kerrRadialReducedDeriv M a E L κ) (kerrRadialReducedDeriv2 M E κ r) r := by
  unfold kerrRadialReducedDeriv kerrRadialReducedDeriv2
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  convert ((h2.const_mul (3 * (E ^ 2 - κ))).add (h1.const_mul (4 * M * κ))).add_const
    (a ^ 2 * (E ^ 2 - κ) - L ^ 2) using 1
  ring

private theorem fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

private theorem eq_kerrSigma {a : ℝ} {x : Coord4} (hθ : x 2 = Real.pi / 2) :
    kerrSigma a (x 1) (x 2) = x 1 ^ 2 := by
  unfold kerrSigma
  rw [hθ, Real.cos_pi_div_two]
  ring

private theorem eq_r_ne_zero {M a : ℝ} {x : Coord4} (hx : x ∈ kerrDomain M a)
    (hθ : x 2 = Real.pi / 2) : x 1 ≠ 0 := by
  have hSg := hx.1
  rw [eq_kerrSigma hθ] at hSg
  intro h0
  rw [h0] at hSg
  norm_num at hSg

private theorem eq_kerrMetric_vals {M a : ℝ} {x : Coord4} (hθ : x 2 = Real.pi / 2)
    (hr : x 1 ≠ 0) :
    kerrMetric M a x 0 0 = -(1 - 2 * M / x 1) ∧
    kerrMetric M a x 0 3 = -(2 * M * a / x 1) ∧
    kerrMetric M a x 3 0 = -(2 * M * a / x 1) ∧
    kerrMetric M a x 1 1 = x 1 ^ 2 / kerrDelta M a (x 1) ∧
    kerrMetric M a x 2 2 = x 1 ^ 2 ∧
    kerrMetric M a x 3 3 = x 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 / x 1 := by
  have hSg : kerrSigma a (x 1) (x 2) = x 1 ^ 2 := eq_kerrSigma hθ
  have hs : Real.sin (x 2) = 1 := by rw [hθ, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kerrMetric, Matrix.of_apply, Fin.val_zero, hSg]
    field_simp [hr]
  · simp only [kerrMetric, Matrix.of_apply, Fin.val_zero, fin4_val_three, hSg, hs]
    field_simp [hr]
  · simp only [kerrMetric, Matrix.of_apply, Fin.val_zero, fin4_val_three, hSg, hs]
    field_simp [hr]
  · simp only [kerrMetric, Matrix.of_apply, Fin.val_one, hSg]
  · simp only [kerrMetric, Matrix.of_apply, Fin.val_two, hSg]
  · simp only [kerrMetric, Matrix.of_apply, fin4_val_three, hSg, hs]
    field_simp [hr]

private theorem eq_kerrMetric_offdiag_zero (M a : ℝ) (x : Coord4) :
    kerrMetric M a x 0 1 = 0 ∧ kerrMetric M a x 0 2 = 0 ∧
    kerrMetric M a x 1 0 = 0 ∧ kerrMetric M a x 1 2 = 0 ∧ kerrMetric M a x 1 3 = 0 ∧
    kerrMetric M a x 2 0 = 0 ∧ kerrMetric M a x 2 1 = 0 ∧ kerrMetric M a x 2 3 = 0 ∧
    kerrMetric M a x 3 1 = 0 ∧ kerrMetric M a x 3 2 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eq_quadForm {M a : ℝ} {x v : Coord4} (hθ : x 2 = Real.pi / 2)
    (hr : x 1 ≠ 0) (hv2 : v 2 = 0) :
    quadForm (kerrMetric M a x) v =
      -(1 - 2 * M / x 1) * v 0 ^ 2 - 4 * M * a / x 1 * v 0 * v 3 +
        (x 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 / x 1) * v 3 ^ 2 +
        x 1 ^ 2 / kerrDelta M a (x 1) * v 1 ^ 2 := by
  obtain ⟨h00, h03, h30, h11, h22, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr
  obtain ⟨z01, z02, z10, z12, z13, z20, z21, z23, z31, z32⟩ := eq_kerrMetric_offdiag_zero M a x
  unfold quadForm
  simp only [Fin.sum_univ_four, h00, h03, h30, h11, h22, h33,
    z01, z02, z10, z12, z13, z20, z21, z23, z31, z32, hv2]
  ring

private theorem eq_kerrDP1 {M a : ℝ} {x : Coord4} (hθ : x 2 = Real.pi / 2) (hr : x 1 ≠ 0) :
    kerrDP1 M a 0 0 x = 2 * M * (x 1 ^ 2 + a ^ 2) / x 1 ^ 2 ∧
    kerrDP1 M a 0 1 x = -(2 * M * a * (3 * x 1 ^ 2 + a ^ 2) / x 1 ^ 2) ∧
    kerrDP1 M a 1 0 x = 2 * M * a / x 1 ^ 2 ∧
    kerrDP1 M a 1 1 x = 2 * (x 1 ^ 3 - 2 * M * x 1 ^ 2 - M * a ^ 2) / x 1 ^ 2 := by
  have hSg : kerrSigma a (x 1) (x 2) = x 1 ^ 2 := eq_kerrSigma hθ
  have hs : Real.sin (x 2) = 1 := by rw [hθ, Real.sin_pi_div_two]
  have hc : Real.cos (x 2) = 0 := by rw [hθ, Real.cos_pi_div_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kerrDP1, kerrQ1, Fin.val_zero, hSg, hc]
    field_simp [hr]; ring
  · simp only [kerrDP1, kerrQ1, Fin.val_zero, Fin.val_one, hSg, hs, hc]
    field_simp [hr]; ring
  · simp only [kerrDP1, kerrQ1, Fin.val_zero, Fin.val_one, hSg, hc]
    field_simp [hr]; ring
  · simp only [kerrDP1, kerrQ1, Fin.val_one, hSg, hc]
    field_simp [hr]; ring

private theorem eq_kerrSP2_zero {M a : ℝ} {x : Coord4} (hθ : x 2 = Real.pi / 2)
    (i j : Fin 2) : kerrSP2 M a i j x = 0 := by
  have hc : Real.cos (x 2) = 0 := by rw [hθ, Real.cos_pi_div_two]
  fin_cases i <;> fin_cases j <;>
    simp [kerrSP2, kerrQ2, hc]

private theorem eq_kerrChristoffel_sums {M a : ℝ} {x v : Coord4}
    (hx : x ∈ kerrDomain M a) (hθ : x 2 = Real.pi / 2) (hv2 : v 2 = 0) :
    (∑ q : Fin 4, ∑ w : Fin 4, christoffel (kerrMetric M a) 0 q w x * v q * v w) =
      (2 * M * (x 1 ^ 2 + a ^ 2) * v 0 - 2 * M * a * (3 * x 1 ^ 2 + a ^ 2) * v 3) * v 1 /
        (x 1 ^ 2 * kerrDelta M a (x 1)) ∧
    (∑ q : Fin 4, ∑ w : Fin 4, christoffel (kerrMetric M a) 3 q w x * v q * v w) =
      (2 * M * a * v 0 + 2 * (x 1 ^ 3 - 2 * M * x 1 ^ 2 - M * a ^ 2) * v 3) * v 1 /
        (x 1 ^ 2 * kerrDelta M a (x 1)) ∧
    (∑ q : Fin 4, ∑ w : Fin 4, christoffel (kerrMetric M a) 1 q w x * v q * v w) =
      kerrDelta M a (x 1) / x 1 ^ 4 *
        (M * v 0 ^ 2 - 2 * M * a * v 0 * v 3 - (x 1 ^ 3 - M * a ^ 2) * v 3 ^ 2) +
        (1 / x 1 - (x 1 - M) / kerrDelta M a (x 1)) * v 1 ^ 2 ∧
    (∑ q : Fin 4, ∑ w : Fin 4, christoffel (kerrMetric M a) 2 q w x * v q * v w) = 0 := by
  have hr : x 1 ≠ 0 := eq_r_ne_zero hx hθ
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hSg : kerrSigma a (x 1) (x 2) = x 1 ^ 2 := eq_kerrSigma hθ
  have hc : Real.cos (x 2) = 0 := by rw [hθ, Real.cos_pi_div_two]
  obtain ⟨hd00, hd01, hd10, hd11⟩ := eq_kerrDP1 (M := M) (a := a) hθ hr
  obtain ⟨h00, h03, h30, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr
  have hch : ∀ p q w : Fin 4, christoffel (kerrMetric M a) p q w x =
      kerrChristoffel M a p q w x := fun p q w => christoffel_kerr M a hx p q w
  simp_rw [hch]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, hv2, mul_zero, zero_mul, add_zero]
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, fin4_val_three, hd00, hd01]
    field_simp [hr, hΔ]; ring
  · simp only [Fin.sum_univ_four, hv2, mul_zero, zero_mul, add_zero]
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, fin4_val_three, hd10, hd11]
    field_simp [hr, hΔ]; ring
  · simp only [Fin.sum_univ_four, hv2, mul_zero, zero_mul, add_zero]
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, fin4_val_three,
      kerrH, kIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      hSg, h00, h03, h30, h33, hd00, hd01, hd10, hd11]
    field_simp [hr, hΔ]
    unfold kerrDelta; ring
  · simp only [Fin.sum_univ_four, hv2, mul_zero, zero_mul, add_zero]
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      eq_kerrSP2_zero hθ, hc]
    ring

private theorem equatorial_kerr_theta_vel_zero {M a : ℝ} {I : Set ℝ} {γ v : ℝ → Coord4}
    (hI_open : IsOpen I) (heq : IsEquatorialKerrGeodesic M a I γ v) {s : ℝ} (hs : s ∈ I) :
    v s 2 = 0 := by
  have h0 : HasDerivAt (fun τ => γ τ 2) 0 s :=
    (hasDerivAt_const s (Real.pi / 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hs) (fun τ hτ => heq.2 τ hτ))
  exact (heq.1.pos_deriv s hs 2).unique h0

private theorem equatorial_kerr_killing_energy_deriv {M a : ℝ} {I : Set ℝ}
    {γ v : ℝ → Coord4} (hI_open : IsOpen I) (heq : IsEquatorialKerrGeodesic M a I γ v)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun τ => kerrKillingEnergy M a (γ τ) (v τ)) 0 s := by
  have hx := heq.1.stays s hs
  have hθ := heq.2 s hs
  have hr : γ s 1 ≠ 0 := eq_r_ne_zero hx hθ
  have hΔ : kerrDelta M a (γ s 1) ≠ 0 := hx.2.1
  have hv2 : v s 2 = 0 := equatorial_kerr_theta_vel_zero hI_open heq hs
  have hev : (fun τ => kerrKillingEnergy M a (γ τ) (v τ)) =ᶠ[𝓝 s]
      (fun τ => (1 - 2 * M / γ τ 1) * v τ 0 + (2 * M * a / γ τ 1) * v τ 3) := by
    refine Filter.eventually_of_mem (hI_open.mem_nhds hs) fun τ hτ => ?_
    have hrτ := eq_r_ne_zero (heq.1.stays τ hτ) (heq.2 τ hτ)
    obtain ⟨h00, h03, _, _, _, _⟩ := eq_kerrMetric_vals (M := M) (a := a) (heq.2 τ hτ) hrτ
    dsimp only
    unfold kerrKillingEnergy
    rw [h00, h03]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hdr := heq.1.pos_deriv s hs 1
  have hdv0 := heq.1.vel_deriv s hs 0
  have hdv3 := heq.1.vel_deriv s hs 3
  obtain ⟨hs0, hs3, _, _⟩ := eq_kerrChristoffel_sums hx hθ hv2
  rw [hs0] at hdv0
  rw [hs3] at hdv3
  have hinv : HasDerivAt (fun τ => (γ τ 1)⁻¹) (-(v s 1) / γ s 1 ^ 2) s := hdr.inv hr
  have hg00 : HasDerivAt (fun τ => 1 - 2 * M / γ τ 1)
      (2 * M * v s 1 / γ s 1 ^ 2) s := by
    have h1 : HasDerivAt (fun τ => 2 * M * (γ τ 1)⁻¹)
        (2 * M * (-(v s 1) / γ s 1 ^ 2)) s := hinv.const_mul (2 * M)
    convert (hasDerivAt_const s (1 : ℝ)).sub h1 using 1
    · ext τ; simp [div_eq_mul_inv]
    · ring
  have hg03 : HasDerivAt (fun τ => 2 * M * a / γ τ 1)
      (-(2 * M * a * v s 1 / γ s 1 ^ 2)) s := by
    have h1 : HasDerivAt (fun τ => 2 * M * a * (γ τ 1)⁻¹)
        (2 * M * a * (-(v s 1) / γ s 1 ^ 2)) s := hinv.const_mul (2 * M * a)
    convert h1 using 1
    · ext τ; simp [div_eq_mul_inv]
    · ring
  convert (hg00.mul hdv0).add (hg03.mul hdv3) using 1
  field_simp [hr, hΔ]
  unfold kerrDelta; ring

private theorem equatorial_kerr_killing_angMom_deriv {M a : ℝ} {I : Set ℝ}
    {γ v : ℝ → Coord4} (hI_open : IsOpen I) (heq : IsEquatorialKerrGeodesic M a I γ v)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun τ => kerrKillingAngMom M a (γ τ) (v τ)) 0 s := by
  have hx := heq.1.stays s hs
  have hθ := heq.2 s hs
  have hr : γ s 1 ≠ 0 := eq_r_ne_zero hx hθ
  have hΔ : kerrDelta M a (γ s 1) ≠ 0 := hx.2.1
  have hv2 : v s 2 = 0 := equatorial_kerr_theta_vel_zero hI_open heq hs
  have hev : (fun τ => kerrKillingAngMom M a (γ τ) (v τ)) =ᶠ[𝓝 s]
      (fun τ => -(2 * M * a / γ τ 1) * v τ 0 +
        (γ τ 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 / γ τ 1) * v τ 3) := by
    refine Filter.eventually_of_mem (hI_open.mem_nhds hs) fun τ hτ => ?_
    have hrτ := eq_r_ne_zero (heq.1.stays τ hτ) (heq.2 τ hτ)
    obtain ⟨_, _, h30, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) (heq.2 τ hτ) hrτ
    dsimp only
    unfold kerrKillingAngMom
    rw [h30, h33]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hdr := heq.1.pos_deriv s hs 1
  have hdv0 := heq.1.vel_deriv s hs 0
  have hdv3 := heq.1.vel_deriv s hs 3
  obtain ⟨hs0, hs3, _, _⟩ := eq_kerrChristoffel_sums hx hθ hv2
  rw [hs0] at hdv0
  rw [hs3] at hdv3
  have hinv : HasDerivAt (fun τ => (γ τ 1)⁻¹) (-(v s 1) / γ s 1 ^ 2) s := hdr.inv hr
  have hg30 : HasDerivAt (fun τ => -(2 * M * a / γ τ 1))
      (2 * M * a * v s 1 / γ s 1 ^ 2) s := by
    have h1 : HasDerivAt (fun τ => -(2 * M * a) * (γ τ 1)⁻¹)
        (-(2 * M * a) * (-(v s 1) / γ s 1 ^ 2)) s := hinv.const_mul (-(2 * M * a))
    convert h1 using 1
    · ext τ; simp [div_eq_mul_inv]
    · ring
  have hg33 : HasDerivAt (fun τ => γ τ 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 / γ τ 1)
      (2 * γ s 1 * v s 1 - 2 * M * a ^ 2 * v s 1 / γ s 1 ^ 2) s := by
    have hsq : HasDerivAt (fun τ => γ τ 1 ^ 2) (2 * γ s 1 * v s 1) s := by
      convert hdr.mul hdr using 1
      · ext τ; simp only [Pi.mul_apply]; ring
      · ring
    have h1 : HasDerivAt (fun τ => 2 * M * a ^ 2 * (γ τ 1)⁻¹)
        (2 * M * a ^ 2 * (-(v s 1) / γ s 1 ^ 2)) s := hinv.const_mul (2 * M * a ^ 2)
    convert (hsq.add_const (a ^ 2)).add h1 using 1
    · ext τ; simp [div_eq_mul_inv]
    · ring
  convert (hg30.mul hdv0).add (hg33.mul hdv3) using 1
  field_simp [hr, hΔ]
  unfold kerrDelta; ring

private theorem equatorial_kerr_norm_deriv {M a : ℝ} {I : Set ℝ}
    {γ v : ℝ → Coord4} (hI_open : IsOpen I) (heq : IsEquatorialKerrGeodesic M a I γ v)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun τ => quadForm (kerrMetric M a (γ τ)) (v τ)) 0 s := by
  have hx := heq.1.stays s hs
  have hθ := heq.2 s hs
  have hr : γ s 1 ≠ 0 := eq_r_ne_zero hx hθ
  have hΔ : kerrDelta M a (γ s 1) ≠ 0 := hx.2.1
  have hv2 : v s 2 = 0 := equatorial_kerr_theta_vel_zero hI_open heq hs
  have hev : (fun τ => quadForm (kerrMetric M a (γ τ)) (v τ)) =ᶠ[𝓝 s]
      (fun τ => -(kerrKillingEnergy M a (γ τ) (v τ)) * v τ 0 +
        kerrKillingAngMom M a (γ τ) (v τ) * v τ 3 +
        γ τ 1 ^ 2 / kerrDelta M a (γ τ 1) * v τ 1 ^ 2) := by
    refine Filter.eventually_of_mem (hI_open.mem_nhds hs) fun τ hτ => ?_
    have hrτ := eq_r_ne_zero (heq.1.stays τ hτ) (heq.2 τ hτ)
    have hv2τ := equatorial_kerr_theta_vel_zero hI_open heq hτ
    obtain ⟨h00, h03, h30, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) (heq.2 τ hτ) hrτ
    dsimp only
    rw [eq_quadForm (heq.2 τ hτ) hrτ hv2τ]
    unfold kerrKillingEnergy kerrKillingAngMom
    rw [h00, h03, h30, h33]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hdr := heq.1.pos_deriv s hs 1
  have hdv0 := heq.1.vel_deriv s hs 0
  have hdv1 := heq.1.vel_deriv s hs 1
  have hdv3 := heq.1.vel_deriv s hs 3
  obtain ⟨hs0, hs3, hs1, _⟩ := eq_kerrChristoffel_sums hx hθ hv2
  rw [hs0] at hdv0
  rw [hs3] at hdv3
  rw [hs1] at hdv1
  have hdE := equatorial_kerr_killing_energy_deriv hI_open heq hs
  have hdL := equatorial_kerr_killing_angMom_deriv hI_open heq hs
  have hsq : HasDerivAt (fun τ => γ τ 1 ^ 2) (2 * γ s 1 * v s 1) s := by
    convert hdr.mul hdr using 1
    · ext τ; simp only [Pi.mul_apply]; ring
    · ring
  have hdΔ : HasDerivAt (fun τ => kerrDelta M a (γ τ 1))
      ((2 * γ s 1 - 2 * M) * v s 1) s := by
    unfold kerrDelta
    convert (hsq.sub (hdr.const_mul (2 * M))).add_const (a ^ 2) using 1
    ring
  have hg11 : HasDerivAt (fun τ => γ τ 1 ^ 2 / kerrDelta M a (γ τ 1))
      ((2 * γ s 1 * v s 1 * kerrDelta M a (γ s 1) -
        γ s 1 ^ 2 * ((2 * γ s 1 - 2 * M) * v s 1)) / kerrDelta M a (γ s 1) ^ 2) s :=
    hsq.div hdΔ hΔ
  have hv1sq : HasDerivAt (fun τ => v τ 1 ^ 2)
      (2 * v s 1 * (-(kerrDelta M a (γ s 1) / γ s 1 ^ 4 *
        (M * v s 0 ^ 2 - 2 * M * a * v s 0 * v s 3 - (γ s 1 ^ 3 - M * a ^ 2) * v s 3 ^ 2) +
        (1 / γ s 1 - (γ s 1 - M) / kerrDelta M a (γ s 1)) * v s 1 ^ 2))) s := by
    convert hdv1.mul hdv1 using 1
    · ext τ; simp only [Pi.mul_apply]; ring
    · ring
  have hcomb := ((hdE.neg.mul hdv0).add (hdL.mul hdv3)).add (hg11.mul hv1sq)
  convert hcomb using 1
  obtain ⟨h00, h03, h30, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr
  unfold kerrKillingEnergy kerrKillingAngMom
  simp only [Pi.neg_apply]
  rw [h00, h03, h30, h33]
  field_simp [hr, hΔ]
  unfold kerrDelta; ring

theorem equatorial_kerr_killing_conservation {M a : ℝ} {I : Set ℝ} {γ v : ℝ → Coord4}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (heq : IsEquatorialKerrGeodesic M a I γ v) :
    ∃ E L κ : ℝ, ∀ s ∈ I,
      kerrKillingEnergy M a (γ s) (v s) = E ∧
      kerrKillingAngMom M a (γ s) (v s) = L ∧
      quadForm (kerrMetric M a (γ s)) (v s) = -κ := by
  by_cases hne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨kerrKillingEnergy M a (γ s₀) (v s₀), kerrKillingAngMom M a (γ s₀) (v s₀),
      -quadForm (kerrMetric M a (γ s₀)) (v s₀), fun s hs => ?_⟩
    have hE := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ => (equatorial_kerr_killing_energy_deriv hI_open heq hτ)
        |>.differentiableAt.differentiableWithinAt)
      (fun τ hτ => (equatorial_kerr_killing_energy_deriv hI_open heq hτ).deriv) hs hs₀
    have hL := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ => (equatorial_kerr_killing_angMom_deriv hI_open heq hτ)
        |>.differentiableAt.differentiableWithinAt)
      (fun τ hτ => (equatorial_kerr_killing_angMom_deriv hI_open heq hτ).deriv) hs hs₀
    have hQ := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ => (equatorial_kerr_norm_deriv hI_open heq hτ)
        |>.differentiableAt.differentiableWithinAt)
      (fun τ hτ => (equatorial_kerr_norm_deriv hI_open heq hτ).deriv) hs hs₀
    exact ⟨hE, hL, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, 0, 0, fun s hs => by simp [hne] at hs⟩

theorem equatorial_kerr_velocities {M a E L : ℝ} {I : Set ℝ} {γ v : ℝ → Coord4}
    (heq : IsEquatorialKerrGeodesic M a I γ v) {s : ℝ} (hs : s ∈ I)
    (hE : kerrKillingEnergy M a (γ s) (v s) = E)
    (hL : kerrKillingAngMom M a (γ s) (v s) = L) :
    γ s 1 * kerrDelta M a (γ s 1) ≠ 0 ∧
    γ s 1 * kerrDelta M a (γ s 1) * v s 0 =
      γ s 1 * (γ s 1 ^ 2 + a ^ 2) * E + 2 * M * a * (a * E - L) ∧
    γ s 1 * kerrDelta M a (γ s 1) * v s 3 =
      2 * M * a * E + (γ s 1 - 2 * M) * L ∧
    v s 0 = (γ s 1 * (γ s 1 ^ 2 + a ^ 2) * E + 2 * M * a * (a * E - L)) /
      (γ s 1 * kerrDelta M a (γ s 1)) ∧
    v s 3 = (2 * M * a * E + (γ s 1 - 2 * M) * L) /
      (γ s 1 * kerrDelta M a (γ s 1)) := by
  have hx := heq.1.stays s hs
  have hθ := heq.2 s hs
  have hr : γ s 1 ≠ 0 := eq_r_ne_zero hx hθ
  have hΔ : kerrDelta M a (γ s 1) ≠ 0 := hx.2.1
  have hrΔ : γ s 1 * kerrDelta M a (γ s 1) ≠ 0 := mul_ne_zero hr hΔ
  obtain ⟨h00, h03, h30, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr
  unfold kerrKillingEnergy at hE
  unfold kerrKillingAngMom at hL
  rw [h00, h03] at hE
  rw [h30, h33] at hL
  have hv0_mul : γ s 1 * kerrDelta M a (γ s 1) * v s 0 =
      γ s 1 * (γ s 1 ^ 2 + a ^ 2) * E + 2 * M * a * (a * E - L) := by
    rw [← hE, ← hL]
    field_simp [hr]
    unfold kerrDelta; ring
  have hv3_mul : γ s 1 * kerrDelta M a (γ s 1) * v s 3 =
      2 * M * a * E + (γ s 1 - 2 * M) * L := by
    rw [← hE, ← hL]
    field_simp [hr]
    unfold kerrDelta; ring
  have hv0 : v s 0 = (γ s 1 * (γ s 1 ^ 2 + a ^ 2) * E + 2 * M * a * (a * E - L)) /
      (γ s 1 * kerrDelta M a (γ s 1)) := by
    rw [eq_div_iff hrΔ]; linarith
  have hv3 : v s 3 = (2 * M * a * E + (γ s 1 - 2 * M) * L) /
      (γ s 1 * kerrDelta M a (γ s 1)) := by
    rw [eq_div_iff hrΔ]; linarith
  exact ⟨hrΔ, hv0_mul, hv3_mul, hv0, hv3⟩

theorem equatorial_kerr_radial_equation {M a E L κ : ℝ} {I : Set ℝ} {γ v : ℝ → Coord4}
    (hI_open : IsOpen I) (heq : IsEquatorialKerrGeodesic M a I γ v)
    {s : ℝ} (hs : s ∈ I)
    (hE : kerrKillingEnergy M a (γ s) (v s) = E)
    (hL : kerrKillingAngMom M a (γ s) (v s) = L)
    (hκ : quadForm (kerrMetric M a (γ s)) (v s) = -κ) :
    2 * γ s 1 ^ 4 ≠ 0 ∧
    γ s 1 ^ 4 * v s 1 ^ 2 = kerrRadialPoly M a E L κ (γ s 1) ∧
    γ s 1 ^ 3 * v s 1 ^ 2 = kerrRadialReduced M a E L κ (γ s 1) ∧
    HasDerivAt (fun τ => v τ 1)
      ((kerrRadialPolyDeriv M a E L κ (γ s 1) - 4 * γ s 1 ^ 3 * v s 1 ^ 2) /
        (2 * γ s 1 ^ 4)) s := by
  have hx := heq.1.stays s hs
  have hθ := heq.2 s hs
  have hr : γ s 1 ≠ 0 := eq_r_ne_zero hx hθ
  have hΔ : kerrDelta M a (γ s 1) ≠ 0 := hx.2.1
  have hv2 : v s 2 = 0 := equatorial_kerr_theta_vel_zero hI_open heq hs
  have h2r4 : 2 * γ s 1 ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hr)
  obtain ⟨_, _, _, hv0, hv3⟩ := equatorial_kerr_velocities heq hs hE hL
  have hrad4 : γ s 1 ^ 4 * v s 1 ^ 2 = kerrRadialPoly M a E L κ (γ s 1) := by
    rw [eq_quadForm hθ hr hv2] at hκ
    have hEL : -(1 - 2 * M / γ s 1) * v s 0 ^ 2 - 4 * M * a / γ s 1 * v s 0 * v s 3 +
        (γ s 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 / γ s 1) * v s 3 ^ 2 =
        -E * v s 0 + L * v s 3 := by
      obtain ⟨h00, h03, h30, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr
      unfold kerrKillingEnergy at hE
      unfold kerrKillingAngMom at hL
      rw [h00, h03] at hE
      rw [h30, h33] at hL
      rw [← hE, ← hL]; ring
    rw [hEL, hv0, hv3] at hκ
    have h1 : γ s 1 ^ 2 / kerrDelta M a (γ s 1) * v s 1 ^ 2 =
        E * ((γ s 1 * (γ s 1 ^ 2 + a ^ 2) * E + 2 * M * a * (a * E - L)) /
          (γ s 1 * kerrDelta M a (γ s 1))) -
        L * ((2 * M * a * E + (γ s 1 - 2 * M) * L) /
          (γ s 1 * kerrDelta M a (γ s 1))) - κ := by linarith
    field_simp [hr, hΔ] at h1
    unfold kerrRadialPoly
    unfold kerrDelta at h1 ⊢
    linear_combination γ s 1 * h1
  have hrad3 : γ s 1 ^ 3 * v s 1 ^ 2 = kerrRadialReduced M a E L κ (γ s 1) := by
    have hmul : γ s 1 * (γ s 1 ^ 3 * v s 1 ^ 2) =
        γ s 1 * kerrRadialReduced M a E L κ (γ s 1) := by
      rw [← kerrRadialPoly_eq_mul_reduced, ← hrad4]; ring
    exact mul_left_cancel₀ hr hmul
  have hdv1 := heq.1.vel_deriv s hs 1
  obtain ⟨_, _, hs1, _⟩ := eq_kerrChristoffel_sums hx hθ hv2
  rw [hs1] at hdv1
  have hacc : -(kerrDelta M a (γ s 1) / γ s 1 ^ 4 *
      (M * v s 0 ^ 2 - 2 * M * a * v s 0 * v s 3 - (γ s 1 ^ 3 - M * a ^ 2) * v s 3 ^ 2) +
      (1 / γ s 1 - (γ s 1 - M) / kerrDelta M a (γ s 1)) * v s 1 ^ 2) =
      (kerrRadialPolyDeriv M a E L κ (γ s 1) - 4 * γ s 1 ^ 3 * v s 1 ^ 2) /
        (2 * γ s 1 ^ 4) := by
    have hv1_eq : v s 1 ^ 2 = kerrRadialPoly M a E L κ (γ s 1) / γ s 1 ^ 4 := by
      rw [eq_div_iff (pow_ne_zero 4 hr)]; linarith
    rw [hv0, hv3, hv1_eq]
    unfold kerrRadialPoly kerrRadialPolyDeriv
    field_simp [hr, hΔ]
    unfold kerrDelta; ring
  rw [hacc] at hdv1
  exact ⟨h2r4, hrad4, hrad3, hdv1⟩

theorem circular_equatorial_kerr_radial_conditions {M a E L κ r₀ : ℝ} {I : Set ℝ}
    {γ v : ℝ → Coord4} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (heq : IsEquatorialKerrGeodesic M a I γ v)
    (hcirc : ∀ s ∈ I, γ s 1 = r₀)
    (hcons : ∀ s ∈ I,
      kerrKillingEnergy M a (γ s) (v s) = E ∧
      kerrKillingAngMom M a (γ s) (v s) = L ∧
      quadForm (kerrMetric M a (γ s)) (v s) = -κ) :
    r₀ ≠ 0 ∧ kerrDelta M a r₀ ≠ 0 ∧
    kerrRadialPoly M a E L κ r₀ = 0 ∧
    kerrRadialPolyDeriv M a E L κ r₀ = 0 ∧
    kerrRadialReduced M a E L κ r₀ = 0 ∧
    kerrRadialReducedDeriv M a E L κ r₀ = 0 := by
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hx := heq.1.stays s₀ hs₀
  have hθ := heq.2 s₀ hs₀
  have hr₀_eq := hcirc s₀ hs₀
  have hr : r₀ ≠ 0 := by rw [← hr₀_eq]; exact eq_r_ne_zero hx hθ
  have hΔ : kerrDelta M a r₀ ≠ 0 := by rw [← hr₀_eq]; exact hx.2.1
  have hv1_zero : ∀ s ∈ I, v s 1 = 0 := fun s hs => by
    have h0 : HasDerivAt (fun τ => γ τ 1) 0 s :=
      (hasDerivAt_const s r₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds hs) (fun τ hτ => hcirc τ hτ))
    exact (heq.1.pos_deriv s hs 1).unique h0
  have ha1_zero : HasDerivAt (fun τ => v τ 1) 0 s₀ :=
    (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hs₀) (fun τ hτ => hv1_zero τ hτ))
  obtain ⟨hE, hL, hκ⟩ := hcons s₀ hs₀
  obtain ⟨h2r4, hrad4, hrad3, hdv1⟩ := equatorial_kerr_radial_equation hI_open heq hs₀ hE hL hκ
  have hv1s0 := hv1_zero s₀ hs₀
  have hR0 : kerrRadialPoly M a E L κ r₀ = 0 := by
    rw [← hr₀_eq, ← hrad4, hv1s0]; ring
  have hred0 : kerrRadialReduced M a E L κ r₀ = 0 := by
    rw [← hr₀_eq, ← hrad3, hv1s0]; ring
  have hacc0 : (kerrRadialPolyDeriv M a E L κ (γ s₀ 1) - 4 * γ s₀ 1 ^ 3 * v s₀ 1 ^ 2) /
      (2 * γ s₀ 1 ^ 4) = 0 := hdv1.unique ha1_zero
  have hRp0 : kerrRadialPolyDeriv M a E L κ r₀ = 0 := by
    rw [div_eq_zero_iff] at hacc0
    have hnum := hacc0.resolve_right h2r4
    rw [hr₀_eq, hv1s0] at hnum
    linarith
  have hredp0 : kerrRadialReducedDeriv M a E L κ r₀ = 0 := by
    have hmul : HasDerivAt (kerrRadialPoly M a E L κ)
        (1 * kerrRadialReduced M a E L κ r₀ + r₀ * kerrRadialReducedDeriv M a E L κ r₀) r₀ := by
      have h1 := (hasDerivAt_id r₀).mul (hasDerivAt_kerrRadialReduced M a E L κ r₀)
      convert h1 using 1
      · ext x
        exact kerrRadialPoly_eq_mul_reduced M a E L κ x
      · simp only [id_eq]
    have heq' := (hasDerivAt_kerrRadialPoly M a E L κ r₀).unique hmul
    rw [hRp0, hred0] at heq'
    have hmul0 : r₀ * kerrRadialReducedDeriv M a E L κ r₀ = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hr
  exact ⟨hr, hΔ, hR0, hRp0, hred0, hredp0⟩

theorem circular_equatorial_kerr_geodesic_of_radial {M a E L κ r₀ : ℝ}
    (hr : r₀ ≠ 0) (hΔ : kerrDelta M a r₀ ≠ 0)
    (hred : kerrRadialReduced M a E L κ r₀ = 0)
    (hredp : kerrRadialReducedDeriv M a E L κ r₀ = 0) :
    let v0 := (r₀ * (r₀ ^ 2 + a ^ 2) * E + 2 * M * a * (a * E - L)) / (r₀ * kerrDelta M a r₀)
    let v3 := (2 * M * a * E + (r₀ - 2 * M) * L) / (r₀ * kerrDelta M a r₀)
    let γ : ℝ → Coord4 := fun s => ![v0 * s, r₀, Real.pi / 2, v3 * s]
    let v : ℝ → Coord4 := fun _ => ![v0, 0, 0, v3]
    r₀ * kerrDelta M a r₀ ≠ 0 ∧
    IsEquatorialKerrGeodesic M a univ γ v ∧
    ∀ s : ℝ,
      kerrKillingEnergy M a (γ s) (v s) = E ∧
      kerrKillingAngMom M a (γ s) (v s) = L ∧
      quadForm (kerrMetric M a (γ s)) (v s) = -κ := by
  have hrΔ : r₀ * kerrDelta M a r₀ ≠ 0 := mul_ne_zero hr hΔ
  dsimp only
  set v0 := (r₀ * (r₀ ^ 2 + a ^ 2) * E + 2 * M * a * (a * E - L)) / (r₀ * kerrDelta M a r₀)
  set v3 := (2 * M * a * E + (r₀ - 2 * M) * L) / (r₀ * kerrDelta M a r₀)
  set γ : ℝ → Coord4 := fun s => ![v0 * s, r₀, Real.pi / 2, v3 * s]
  set v : ℝ → Coord4 := fun _ => ![v0, 0, 0, v3]
  have hstays : ∀ s : ℝ, γ s ∈ kerrDomain M a := fun s => by
    refine ⟨?_, hΔ, ?_⟩
    · simp only [γ, kerrSigma, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
        Real.cos_pi_div_two]
      nlinarith [sq_pos_of_ne_zero hr]
    · simp [γ, Real.sin_pi_div_two]
  have hRp0 : kerrRadialPolyDeriv M a E L κ r₀ = 0 := by
    have hmul : HasDerivAt (kerrRadialPoly M a E L κ)
        (1 * kerrRadialReduced M a E L κ r₀ + r₀ * kerrRadialReducedDeriv M a E L κ r₀) r₀ := by
      have h1 := (hasDerivAt_id r₀).mul (hasDerivAt_kerrRadialReduced M a E L κ r₀)
      convert h1 using 1
      · ext x
        exact kerrRadialPoly_eq_mul_reduced M a E L κ x
      · simp only [id_eq]
    rw [(hasDerivAt_kerrRadialPoly M a E L κ r₀).unique hmul, hred, hredp]; ring
  have hR0 : kerrRadialPoly M a E L κ r₀ = 0 := by
    rw [kerrRadialPoly_eq_mul_reduced, hred]; ring
  have hgeo : IsEquatorialKerrGeodesic M a univ γ v := by
    refine ⟨⟨fun s _ => hstays s, fun s _ p => ?_, fun s _ p => ?_⟩, fun s _ => rfl⟩
    · fin_cases p
      · simpa [γ, v] using (hasDerivAt_id s).const_mul v0
      · simpa [γ, v] using hasDerivAt_const s r₀
      · simpa [γ, v] using hasDerivAt_const s (Real.pi / 2)
      · simpa [γ, v] using (hasDerivAt_id s).const_mul v3
    · have hθ : γ s 2 = Real.pi / 2 := rfl
      have hv2 : v s 2 = 0 := rfl
      obtain ⟨hs0, hs3, hs1, hs2⟩ := eq_kerrChristoffel_sums (hstays s) hθ hv2
      have hv1 : v s 1 = 0 := rfl
      have hsum0 : ∑ q : Fin 4, ∑ w : Fin 4,
          christoffel (kerrMetric M a) p q w (γ s) * v s q * v s w = 0 := by
        fin_cases p
        · change ∑ q : Fin 4, ∑ w : Fin 4,
              christoffel (kerrMetric M a) 0 q w (γ s) * v s q * v s w = 0
          rw [hs0, hv1]; ring
        · change ∑ q : Fin 4, ∑ w : Fin 4,
              christoffel (kerrMetric M a) 1 q w (γ s) * v s q * v s w = 0
          rw [hs1, hv1]
          have h1eq : γ s 1 = r₀ := rfl
          have hv0eq : v s 0 = v0 := rfl
          have hv3eq : v s 3 = v3 := rfl
          rw [h1eq, hv0eq, hv3eq]
          have hpoly_id : kerrDelta M a r₀ / r₀ ^ 4 *
              (M * v0 ^ 2 - 2 * M * a * v0 * v3 - (r₀ ^ 3 - M * a ^ 2) * v3 ^ 2) =
              -(kerrRadialPolyDeriv M a E L κ r₀ -
                (2 / r₀ + 2 * (r₀ - M) / kerrDelta M a r₀) * kerrRadialPoly M a E L κ r₀) /
                (2 * r₀ ^ 4) := by
            simp only [v0, v3, kerrRadialPoly, kerrRadialPolyDeriv]
            field_simp [hr, hΔ]
            unfold kerrDelta; ring
          rw [hpoly_id, hRp0, hR0]; ring
        · exact hs2
        · change ∑ q : Fin 4, ∑ w : Fin 4,
              christoffel (kerrMetric M a) 3 q w (γ s) * v s q * v s w = 0
          rw [hs3, hv1]; ring
      rw [hsum0, neg_zero]
      exact hasDerivAt_const s (v s p)
  refine ⟨hrΔ, hgeo, fun s => ?_⟩
  have hθ : γ s 2 = Real.pi / 2 := rfl
  have hr_eq : γ s 1 = r₀ := rfl
  obtain ⟨h00, h03, h30, _, _, h33⟩ :=
    eq_kerrMetric_vals (M := M) (a := a) hθ (by rw [hr_eq]; exact hr)
  have hE : kerrKillingEnergy M a (γ s) (v s) = E := by
    unfold kerrKillingEnergy
    rw [h00, h03, hr_eq]
    change -(-(1 - 2 * M / r₀) * v0 + -(2 * M * a / r₀) * v3) = E
    simp only [v0, v3]
    field_simp [hr, hΔ]
    unfold kerrDelta; ring
  have hL : kerrKillingAngMom M a (γ s) (v s) = L := by
    unfold kerrKillingAngMom
    rw [h30, h33, hr_eq]
    change -(2 * M * a / r₀) * v0 + (r₀ ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r₀) * v3 = L
    simp only [v0, v3]
    field_simp [hr, hΔ]
    unfold kerrDelta; ring
  have hκ : quadForm (kerrMetric M a (γ s)) (v s) = -κ := by
    rw [eq_quadForm hθ (by rw [hr_eq]; exact hr) rfl, hr_eq]
    change -(1 - 2 * M / r₀) * v0 ^ 2 - 4 * M * a / r₀ * v0 * v3 +
      (r₀ ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r₀) * v3 ^ 2 +
      r₀ ^ 2 / kerrDelta M a r₀ * 0 ^ 2 = -κ
    have hpoly : r₀ ^ 2 * kerrDelta M a r₀ *
        (-(1 - 2 * M / r₀) * v0 ^ 2 - 4 * M * a / r₀ * v0 * v3 +
          (r₀ ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r₀) * v3 ^ 2 + κ) =
        -kerrRadialPoly M a E L κ r₀ := by
      simp only [v0, v3, kerrRadialPoly]
      field_simp [hr, hΔ]
      unfold kerrDelta; ring
    rw [hR0, neg_zero] at hpoly
    have hfac : r₀ ^ 2 * kerrDelta M a r₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) hΔ
    have h0 := (mul_eq_zero.mp hpoly).resolve_left hfac
    linarith
  exact ⟨hE, hL, hκ⟩

end GeodesicCore

section KerrPhotonOrbits

def kerrPhotonCubic (M a r : ℝ) : ℝ :=
  r * (r - 3 * M) ^ 2 - 4 * M * a ^ 2

def kerrPhotonRadiusPrograde (M a : ℝ) : ℝ :=
  2 * M * (1 + Real.cos (2 / 3 * Real.arccos (-(a / M))))

def kerrPhotonRadiusRetrograde (M a : ℝ) : ℝ :=
  2 * M * (1 + Real.cos (2 / 3 * Real.arccos (a / M)))

def kerrPhotonImpactParam (M a r : ℝ) : ℝ :=
  a + r ^ 2 * (3 * M - r) / (2 * M * a)

theorem circular_null_kerr_cubic {M a E L r₀ : ℝ} (hM : 0 < M)
    {I : Set ℝ} {γ v : ℝ → Coord4} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (heq : IsEquatorialKerrGeodesic M a I γ v)
    (hcirc : ∀ s ∈ I, γ s 1 = r₀) (hr0 : 0 < r₀)
    (hcons : ∀ s ∈ I,
      kerrKillingEnergy M a (γ s) (v s) = E ∧
      kerrKillingAngMom M a (γ s) (v s) = L ∧
      quadForm (kerrMetric M a (γ s)) (v s) = 0)
    (hnt : E ≠ 0 ∨ L ≠ 0) :
    E ≠ 0 ∧
    kerrPhotonCubic M a r₀ = 0 ∧
    L ^ 2 = (3 * r₀ ^ 2 + a ^ 2) * E ^ 2 ∧
    M * (L - a * E) ^ 2 = E ^ 2 * r₀ ^ 3 ∧
    2 * M * a * (L - a * E) = r₀ ^ 2 * (3 * M - r₀) * E ∧
    a * (r₀ - M) * L = -(r₀ ^ 3 - 3 * M * r₀ ^ 2 + a ^ 2 * r₀ + M * a ^ 2) * E ∧
    0 < kerrRadialReducedDeriv2 M E 0 r₀ := by
  have hcons0 : ∀ s ∈ I,
      kerrKillingEnergy M a (γ s) (v s) = E ∧
      kerrKillingAngMom M a (γ s) (v s) = L ∧
      quadForm (kerrMetric M a (γ s)) (v s) = -(0 : ℝ) := by
    intro s hs; simpa using hcons s hs
  obtain ⟨_, _, _, _, hred, hredp⟩ :=
    circular_equatorial_kerr_radial_conditions hI_open hI_ne heq hcirc hcons0
  unfold kerrRadialReduced at hred
  unfold kerrRadialReducedDeriv at hredp
  have hL2 : L ^ 2 = (3 * r₀ ^ 2 + a ^ 2) * E ^ 2 := by linarith
  have hE_ne : E ≠ 0 := by
    intro hE0
    rw [hE0] at hL2
    have hL0 : L = 0 := by nlinarith
    exact hnt.elim (fun h => h hE0) (fun h => h hL0)
  have hξ2 : M * (L - a * E) ^ 2 = E ^ 2 * r₀ ^ 3 := by
    have hsub : -2 * E ^ 2 * r₀ ^ 3 + 2 * M * (L - a * E) ^ 2 = 0 := by
      linear_combination hred - r₀ * hredp
    linarith
  have hlin : 2 * M * a * (L - a * E) = r₀ ^ 2 * (3 * M - r₀) * E := by
    have h1 : (L - a * E) ^ 2 + 2 * a * E * (L - a * E) = 3 * r₀ ^ 2 * E ^ 2 := by
      linear_combination hL2
    have h2 : E * (2 * M * a * (L - a * E) - r₀ ^ 2 * (3 * M - r₀) * E) = 0 := by
      linear_combination M * h1 - hξ2
    have h3 := (mul_eq_zero.mp h2).resolve_left hE_ne
    linarith
  have hcub : kerrPhotonCubic M a r₀ = 0 := by
    have hsq : (2 * M * a * (L - a * E)) ^ 2 = (r₀ ^ 2 * (3 * M - r₀) * E) ^ 2 :=
      congrArg (· ^ 2) hlin
    have hfac : E ^ 2 * r₀ ^ 3 * kerrPhotonCubic M a r₀ = 0 := by
      unfold kerrPhotonCubic
      linear_combination -hsq + 4 * M * a ^ 2 * hξ2
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hE_ne) (pow_ne_zero 3 hr0.ne'))
  have hrat : a * (r₀ - M) * L =
      -(r₀ ^ 3 - 3 * M * r₀ ^ 2 + a ^ 2 * r₀ + M * a ^ 2) * E := by
    have h2M : 2 * M * (a * (r₀ - M) * L +
        (r₀ ^ 3 - 3 * M * r₀ ^ 2 + a ^ 2 * r₀ + M * a ^ 2) * E) = 0 := by
      unfold kerrPhotonCubic at hcub
      linear_combination (r₀ - M) * hlin - r₀ * E * hcub
    have h0 := (mul_eq_zero.mp h2M).resolve_left (by linarith)
    linarith
  have hdd : 0 < kerrRadialReducedDeriv2 M E 0 r₀ := by
    unfold kerrRadialReducedDeriv2
    have hE2 : 0 < E ^ 2 := sq_pos_of_ne_zero hE_ne
    nlinarith
  exact ⟨hE_ne, hcub, hL2, hξ2, hlin, hrat, hdd⟩

private theorem kerrPhotonCubic_cos_root {M a : ℝ} (hM : 0 < M) (hsgn : ℝ)
    (h1 : hsgn ^ 2 = 1) (ha : |a| ≤ M) :
    kerrPhotonCubic M a (2 * M * (1 + Real.cos (2 / 3 * Real.arccos (hsgn * (a / M))))) = 0 := by
  set t := hsgn * (a / M)
  have ht_abs : |t| ≤ 1 := by
    rw [abs_mul, abs_div, abs_of_pos hM]
    have hs1 : |hsgn| = 1 := by
      have : |hsgn| ^ 2 = 1 := by rw [sq_abs]; exact h1
      nlinarith [abs_nonneg hsgn]
    rw [hs1, one_mul, div_le_one hM]
    exact ha
  set φ := Real.arccos t
  set ψ := 2 / 3 * φ
  have h3ψ : 3 * ψ = 2 * φ := by simp [ψ]; ring
  have hcos3 : Real.cos (3 * ψ) = 4 * Real.cos ψ ^ 3 - 3 * Real.cos ψ := Real.cos_three_mul ψ
  have hcos2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have hcosφ : Real.cos φ = t := Real.cos_arccos (neg_le_of_abs_le ht_abs) (le_of_abs_le ht_abs)
  have ht2 : t ^ 2 = a ^ 2 / M ^ 2 := by
    simp only [t, mul_pow, div_pow, h1, one_mul]
  have h4c : 4 * Real.cos ψ ^ 3 - 3 * Real.cos ψ + 1 = 2 * (a ^ 2 / M ^ 2) := by
    have hEq : Real.cos (3 * ψ) = Real.cos (2 * φ) := congrArg Real.cos h3ψ
    rw [hcos3, hcos2, hcosφ, ht2] at hEq
    linarith
  unfold kerrPhotonCubic
  have hpol : 2 * M * (1 + Real.cos ψ) * (2 * M * (1 + Real.cos ψ) - 3 * M) ^ 2 - 4 * M * a ^ 2 =
      2 * M ^ 3 * (4 * Real.cos ψ ^ 3 - 3 * Real.cos ψ + 1) - 4 * M * a ^ 2 := by ring
  rw [hpol, h4c]
  field_simp [hM.ne']
  ring

private theorem kerrPhotonCubic_at_rPlus {M a : ℝ} (ha : |a| ≤ M) :
    kerrPhotonCubic M a (kerrRPlus M a) = kerrRPlus M a * (kerrRPlus M a - M) ^ 2 := by
  have ha2 : a ^ 2 ≤ M ^ 2 := by
    have : |a| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg a]
    rwa [sq_abs] at this
  have hΔ : kerrRPlus M a ^ 2 - 2 * M * kerrRPlus M a + a ^ 2 = 0 := by
    unfold kerrRPlus
    have hsq := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 by linarith)
    linear_combination hsq
  unfold kerrPhotonCubic
  linear_combination -4 * M * hΔ

private theorem kerrPhotonCubic_strictAnti {M a x y : ℝ}
    (hxM : M ≤ x) (hxy : x < y) (hy3 : y ≤ 3 * M) :
    kerrPhotonCubic M a y < kerrPhotonCubic M a x := by
  unfold kerrPhotonCubic
  have hfac : x * (x - 3 * M) ^ 2 - y * (y - 3 * M) ^ 2 =
      (y - x) * ((3 * M - x) * (x - M) + (3 * M - y) * (y - M) +
        ((3 * M - x) * (y - M) + (3 * M - y) * (x - M)) / 2) := by ring
  have hpos : 0 < (3 * M - x) * (x - M) + (3 * M - y) * (y - M) +
      ((3 * M - x) * (y - M) + (3 * M - y) * (x - M)) / 2 := by
    have h1 : 0 ≤ (3 * M - x) * (x - M) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (3 * M - y) * (y - M) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 < (3 * M - x) * (y - M) := mul_pos (by linarith) (by linarith)
    have h4 : 0 ≤ (3 * M - y) * (x - M) := mul_nonneg (by linarith) (by linarith)
    linarith
  have := mul_pos (sub_pos.mpr hxy) hpos
  linarith

private theorem kerrPhotonCubic_strictMono {M a x y : ℝ}
    (hM : 0 < M) (hx3 : 3 * M ≤ x) (hxy : x < y) :
    kerrPhotonCubic M a x < kerrPhotonCubic M a y := by
  unfold kerrPhotonCubic
  have hfac : y * (y - 3 * M) ^ 2 - x * (x - 3 * M) ^ 2 =
      (y - x) * ((y - 3 * M) ^ 2 + (x - 3 * M) * (y - 3 * M) + (x - 3 * M) ^ 2 +
        3 * M * ((x - 3 * M) + (y - 3 * M))) := by ring
  have hpos : 0 < (y - 3 * M) ^ 2 + (x - 3 * M) * (y - 3 * M) + (x - 3 * M) ^ 2 +
      3 * M * ((x - 3 * M) + (y - 3 * M)) := by nlinarith
  have := mul_pos (sub_pos.mpr hxy) hpos
  linarith

theorem kerrPhotonRadius_roots_and_ordering {M a : ℝ} (hM : 0 < M) (ha0 : 0 < a) (haM : a < M) :
    kerrPhotonCubic M a (kerrPhotonRadiusPrograde M a) = 0 ∧
    kerrPhotonCubic M a (kerrPhotonRadiusRetrograde M a) = 0 ∧
    kerrRPlus M a < kerrPhotonRadiusPrograde M a ∧
    kerrPhotonRadiusPrograde M a < 3 * M ∧
    3 * M < kerrPhotonRadiusRetrograde M a ∧
    kerrPhotonRadiusRetrograde M a < 4 * M ∧
    (∀ r : ℝ, kerrRPlus M a < r → kerrPhotonCubic M a r = 0 →
      r = kerrPhotonRadiusPrograde M a ∨ r = kerrPhotonRadiusRetrograde M a) := by
  have habs : |a| ≤ M := by rw [abs_of_pos ha0]; exact haM.le
  have hpro_root : kerrPhotonCubic M a (kerrPhotonRadiusPrograde M a) = 0 := by
    simpa [kerrPhotonRadiusPrograde] using
      kerrPhotonCubic_cos_root hM (-1) (by norm_num) habs
  have hret_root : kerrPhotonCubic M a (kerrPhotonRadiusRetrograde M a) = 0 := by
    simpa [kerrPhotonRadiusRetrograde] using
      kerrPhotonCubic_cos_root hM 1 (by norm_num) habs
  have haM_div0 : 0 < a / M := div_pos ha0 hM
  have haM_div1 : a / M < 1 := (div_lt_one hM).mpr haM
  have harc_ret_pos : 0 < Real.arccos (a / M) := by
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) haM_div1 (le_refl 1)
  have harc_ret_lt : Real.arccos (a / M) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) haM_div0 haM_div1.le
  have harc_pro_gt : Real.pi / 2 < Real.arccos (-(a / M)) := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)
  have harc_pro_lt : Real.arccos (-(a / M)) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (le_refl (-1)) (by linarith) (by linarith)
  have hcos_ret_gt : (1 : ℝ) / 2 < Real.cos (2 / 3 * Real.arccos (a / M)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  have hcos_ret_lt : Real.cos (2 / 3 * Real.arccos (a / M)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_pro_gt : -(1 : ℝ) / 2 < Real.cos (2 / 3 * Real.arccos (-(a / M))) := by
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 : ℝ) / 2 := by
      have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    rw [← h2pi3]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  have hcos_pro_lt : Real.cos (2 / 3 * Real.arccos (-(a / M))) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hpro_gt_M : M < kerrPhotonRadiusPrograde M a := by
    unfold kerrPhotonRadiusPrograde; nlinarith
  have hpro_lt_3M : kerrPhotonRadiusPrograde M a < 3 * M := by
    unfold kerrPhotonRadiusPrograde; nlinarith
  have hret_gt_3M : 3 * M < kerrPhotonRadiusRetrograde M a := by
    unfold kerrPhotonRadiusRetrograde; nlinarith
  have hret_lt_4M : kerrPhotonRadiusRetrograde M a < 4 * M := by
    unfold kerrPhotonRadiusRetrograde; nlinarith
  have hrp_gt_M : M < kerrRPlus M a := by
    unfold kerrRPlus
    have : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    linarith
  have hrp_lt_2M : kerrRPlus M a < 2 * M := by
    unfold kerrRPlus
    have : Real.sqrt (M ^ 2 - a ^ 2) < M := by
      rw [Real.sqrt_lt' hM]; nlinarith
    linarith
  have hrp_pos_val : 0 < kerrPhotonCubic M a (kerrRPlus M a) := by
    rw [kerrPhotonCubic_at_rPlus habs]
    exact mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hrp_lt_pro : kerrRPlus M a < kerrPhotonRadiusPrograde M a := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hpro_root] at hrp_pos_val; linarith
    · have := kerrPhotonCubic_strictAnti (M := M) (a := a) hpro_gt_M.le hlt (by linarith)
      rw [hpro_root] at this; linarith
  have huniq : ∀ r : ℝ, kerrRPlus M a < r → kerrPhotonCubic M a r = 0 →
      r = kerrPhotonRadiusPrograde M a ∨ r = kerrPhotonRadiusRetrograde M a := by
    intro r hr_gt hroot
    rcases lt_trichotomy r (3 * M) with hlt | heq | hgt
    · left
      rcases lt_trichotomy r (kerrPhotonRadiusPrograde M a) with h1 | h1 | h1
      · have := kerrPhotonCubic_strictAnti (M := M) (a := a) (by linarith) h1 hpro_lt_3M.le
        rw [hroot, hpro_root] at this; linarith
      · exact h1
      · have := kerrPhotonCubic_strictAnti (M := M) (a := a) hpro_gt_M.le h1 hlt.le
        rw [hroot, hpro_root] at this; linarith
    · exfalso
      rw [heq] at hroot
      unfold kerrPhotonCubic at hroot
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha0
      ring_nf at hroot
      nlinarith
    · right
      rcases lt_trichotomy r (kerrPhotonRadiusRetrograde M a) with h1 | h1 | h1
      · have := kerrPhotonCubic_strictMono (a := a) hM hgt.le h1
        rw [hroot, hret_root] at this; linarith
      · exact h1
      · have := kerrPhotonCubic_strictMono (a := a) hM hret_gt_3M.le h1
        rw [hroot, hret_root] at this; linarith
  exact ⟨hpro_root, hret_root, hrp_lt_pro, hpro_lt_3M, hret_gt_3M, hret_lt_4M, huniq⟩

theorem kerrPhotonRadius_schwarzschild_limit (M : ℝ) :
    kerrPhotonRadiusPrograde M 0 = 3 * M ∧
    kerrPhotonRadiusRetrograde M 0 = 3 * M := by
  have h0 : (0 : ℝ) / M = 0 := zero_div M
  have harg : (2 : ℝ) / 3 * (Real.pi / 2) = Real.pi / 3 := by ring
  unfold kerrPhotonRadiusPrograde kerrPhotonRadiusRetrograde
  rw [h0, neg_zero, Real.arccos_zero, harg, Real.cos_pi_div_three]
  exact ⟨by ring, by ring⟩

theorem kerrPhotonRadius_extremal_limits {M : ℝ} (hM : 0 < M) :
    kerrPhotonRadiusPrograde M M = M ∧
    kerrPhotonRadiusRetrograde M M = 4 * M := by
  have h1 : M / M = 1 := div_self hM.ne'
  have h2pi3 : Real.cos (2 / 3 * Real.pi) = -(1 : ℝ) / 2 := by
    have hEq : 2 / 3 * Real.pi = Real.pi - Real.pi / 3 := by ring
    rw [hEq, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  unfold kerrPhotonRadiusPrograde kerrPhotonRadiusRetrograde
  rw [h1, Real.arccos_neg_one, Real.arccos_one, h2pi3, mul_zero, Real.cos_zero]
  exact ⟨by ring, by ring⟩

private theorem kerrDelta_pos_of_gt_rPlus {M a r : ℝ} (ha : |a| ≤ M) (hr : kerrRPlus M a < r) :
    0 < kerrDelta M a r := by
  have ha2 : a ^ 2 ≤ M ^ 2 := by
    have : |a| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg a]
    rwa [sq_abs] at this
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hs_nn : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  unfold kerrRPlus at hr
  unfold kerrDelta
  nlinarith

theorem kerr_photon_orbit_geodesics_exist {M a : ℝ} (hM : 0 < M) (ha0 : 0 < a) (haM : a < M) :
    let r_pro := kerrPhotonRadiusPrograde M a
    let r_ret := kerrPhotonRadiusRetrograde M a
    let b_pro := kerrPhotonImpactParam M a r_pro
    let b_ret := kerrPhotonImpactParam M a r_ret
    (0 < b_pro ∧ 0 < kerrRadialReducedDeriv2 M 1 0 r_pro ∧
      ∃ γ v : ℝ → Coord4,
        IsEquatorialKerrGeodesic M a univ γ v ∧
        ∀ s : ℝ,
          γ s 1 = r_pro ∧
          kerrKillingEnergy M a (γ s) (v s) = 1 ∧
          kerrKillingAngMom M a (γ s) (v s) = b_pro ∧
          quadForm (kerrMetric M a (γ s)) (v s) = 0) ∧
    (b_ret < 0 ∧ 0 < kerrRadialReducedDeriv2 M 1 0 r_ret ∧
      ∃ γ v : ℝ → Coord4,
        IsEquatorialKerrGeodesic M a univ γ v ∧
        ∀ s : ℝ,
          γ s 1 = r_ret ∧
          kerrKillingEnergy M a (γ s) (v s) = 1 ∧
          kerrKillingAngMom M a (γ s) (v s) = b_ret ∧
          quadForm (kerrMetric M a (γ s)) (v s) = 0) := by
  have habs : |a| ≤ M := by rw [abs_of_pos ha0]; exact haM.le
  obtain ⟨hpro_root, hret_root, hrp_lt_pro, hpro_lt_3M, hret_gt_3M, _, _⟩ :=
    kerrPhotonRadius_roots_and_ordering hM ha0 haM
  have hrp_pos : 0 < kerrRPlus M a := by
    unfold kerrRPlus; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hbuild : ∀ r₀ : ℝ, kerrRPlus M a < r₀ → kerrPhotonCubic M a r₀ = 0 →
      0 < kerrRadialReducedDeriv2 M 1 0 r₀ ∧
      ∃ γ v : ℝ → Coord4,
        IsEquatorialKerrGeodesic M a univ γ v ∧
        ∀ s : ℝ,
          γ s 1 = r₀ ∧
          kerrKillingEnergy M a (γ s) (v s) = 1 ∧
          kerrKillingAngMom M a (γ s) (v s) = kerrPhotonImpactParam M a r₀ ∧
          quadForm (kerrMetric M a (γ s)) (v s) = 0 := by
    intro r₀ hr₀ hcub
    have hr0_pos : 0 < r₀ := lt_trans hrp_pos hr₀
    have hΔ0 : 0 < kerrDelta M a r₀ := kerrDelta_pos_of_gt_rPlus habs hr₀
    have hredp : kerrRadialReducedDeriv M a 1 (kerrPhotonImpactParam M a r₀) 0 r₀ = 0 := by
      unfold kerrRadialReducedDeriv kerrPhotonImpactParam
      unfold kerrPhotonCubic at hcub
      field_simp [hM.ne', ha0.ne']
      linear_combination -r₀ ^ 3 * hcub
    have hred : kerrRadialReduced M a 1 (kerrPhotonImpactParam M a r₀) 0 r₀ = 0 := by
      unfold kerrRadialReduced kerrPhotonImpactParam
      unfold kerrPhotonCubic at hcub
      field_simp [hM.ne', ha0.ne']
      linear_combination (2 * M * r₀ ^ 3 - r₀ ^ 4) * hcub
    have hdd : 0 < kerrRadialReducedDeriv2 M 1 0 r₀ := by
      unfold kerrRadialReducedDeriv2; nlinarith
    obtain ⟨_, hgeo, hcons⟩ :=
      circular_equatorial_kerr_geodesic_of_radial hr0_pos.ne' hΔ0.ne' hred hredp
    refine ⟨hdd, _, _, hgeo, fun s => ?_⟩
    obtain ⟨hE, hL, hκ⟩ := hcons s
    exact ⟨rfl, hE, hL, by simpa using hκ⟩
  have hb_pro_pos : 0 < kerrPhotonImpactParam M a (kerrPhotonRadiusPrograde M a) := by
    unfold kerrPhotonImpactParam
    have hnum : 0 < kerrPhotonRadiusPrograde M a ^ 2 * (3 * M - kerrPhotonRadiusPrograde M a) :=
      mul_pos (sq_pos_of_pos (lt_trans hrp_pos hrp_lt_pro)) (sub_pos.mpr hpro_lt_3M)
    have hdiv : 0 < kerrPhotonRadiusPrograde M a ^ 2 * (3 * M - kerrPhotonRadiusPrograde M a) /
        (2 * M * a) := div_pos hnum (by positivity)
    linarith
  have hb_ret_neg : kerrPhotonImpactParam M a (kerrPhotonRadiusRetrograde M a) < 0 := by
    set r := kerrPhotonRadiusRetrograde M a
    unfold kerrPhotonImpactParam
    have hdiff_pos : 0 < r - 3 * M := sub_pos.mpr hret_gt_3M
    have hcub : r * (r - 3 * M) ^ 2 = 4 * M * a ^ 2 := by
      unfold kerrPhotonCubic at hret_root; linarith
    have h1 : 2 * M * a ^ 2 < r ^ 2 * (r - 3 * M) := by
      have hsq : (2 * M * a ^ 2) ^ 2 < (r ^ 2 * (r - 3 * M)) ^ 2 := by
        have hrhs : (r ^ 2 * (r - 3 * M)) ^ 2 = 4 * M * a ^ 2 * r ^ 3 := by
          linear_combination r ^ 3 * hcub
        rw [hrhs]
        have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha0
        have hM_lt_r : M < r := by linarith
        have ha2_lt : a ^ 2 < M ^ 2 := by nlinarith
        have hM3_lt : M ^ 3 < r ^ 3 := pow_lt_pow_left₀ hM_lt_r hM.le (by norm_num)
        have h1 : (2 * M * a ^ 2) ^ 2 < 4 * M * a ^ 2 * M ^ 3 := by
          have := mul_lt_mul_of_pos_left ha2_lt (show 0 < 4 * M ^ 2 * a ^ 2 by positivity)
          linarith
        have h2 : 4 * M * a ^ 2 * M ^ 3 < 4 * M * a ^ 2 * r ^ 3 :=
          mul_lt_mul_of_pos_left hM3_lt (show 0 < 4 * M * a ^ 2 by positivity)
        linarith
      nlinarith [mul_pos (sq_pos_of_pos (show 0 < r by linarith)) hdiff_pos]
    have h2 : a + r ^ 2 * (3 * M - r) / (2 * M * a) =
        (2 * M * a ^ 2 - r ^ 2 * (r - 3 * M)) / (2 * M * a) := by
      field_simp [hM.ne', ha0.ne']; ring
    rw [h2]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hpro_b := hbuild _ hrp_lt_pro hpro_root
  have hret_b := hbuild _ (by linarith [hrp_lt_pro, hpro_lt_3M, hret_gt_3M]) hret_root
  exact ⟨⟨hb_pro_pos, hpro_b⟩, ⟨hb_ret_neg, hret_b⟩⟩

end KerrPhotonOrbits

section KerrISCOAndEfficiency

def kerrCircDenom (M a σ r : ℝ) : ℝ :=
  r ^ 2 - 3 * M * r + 2 * σ * a * Real.sqrt (M * r)

def kerrCircEnergy (M a σ r : ℝ) : ℝ :=
  (r ^ 2 - 2 * M * r + σ * a * Real.sqrt (M * r)) /
    (r * Real.sqrt (kerrCircDenom M a σ r))

def kerrCircAngMom (M a σ r : ℝ) : ℝ :=
  σ * Real.sqrt (M * r) * (r ^ 2 - 2 * σ * a * Real.sqrt (M * r) + a ^ 2) /
    (r * Real.sqrt (kerrCircDenom M a σ r))

def kerrIscoPoly (M a σ r : ℝ) : ℝ :=
  r ^ 2 - 6 * M * r + 8 * σ * a * Real.sqrt (M * r) - 3 * a ^ 2

theorem circular_timelike_kerr_characterization {M a E L r₀ : ℝ}
    (hM : 0 < M) (ha : |a| < M)
    {I : Set ℝ} {γ v : ℝ → Coord4} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (heq : IsEquatorialKerrGeodesic M a I γ v)
    (hcirc : ∀ s ∈ I, γ s 1 = r₀) (hrp : kerrRPlus M a < r₀)
    (hcons : ∀ s ∈ I,
      kerrKillingEnergy M a (γ s) (v s) = E ∧
      kerrKillingAngMom M a (γ s) (v s) = L ∧
      quadForm (kerrMetric M a (γ s)) (v s) = -1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < kerrCircDenom M a σ r₀ ∧
      E ^ 2 = kerrCircEnergy M a σ r₀ ^ 2 ∧
      L ^ 2 = kerrCircAngMom M a σ r₀ ^ 2 ∧
      kerrRadialReducedDeriv2 M E 1 r₀ =
        -(2 * M * kerrIscoPoly M a σ r₀ / kerrCircDenom M a σ r₀) ∧
      (kerrRadialReducedDeriv2 M E 1 r₀ < 0 ↔ 0 < kerrIscoPoly M a σ r₀) ∧
      (kerrRadialReducedDeriv2 M E 1 r₀ = 0 ↔ kerrIscoPoly M a σ r₀ = 0) ∧
      (0 < kerrRadialReducedDeriv2 M E 1 r₀ ↔ kerrIscoPoly M a σ r₀ < 0) := by
  have ha2 : a ^ 2 < M ^ 2 := by
    have : |a| ^ 2 < M ^ 2 := by nlinarith [abs_nonneg a]
    rwa [sq_abs] at this
  have hr_gt_M : M < r₀ := by
    unfold kerrRPlus at hrp
    have : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hr0 : 0 < r₀ := lt_trans hM hr_gt_M
  obtain ⟨_, _, _, _, hred, hredp⟩ :=
    circular_equatorial_kerr_radial_conditions hI_open hI_ne heq hcirc hcons
  unfold kerrRadialReduced at hred
  unfold kerrRadialReducedDeriv at hredp
  set x := L - a * E
  have hE2_sub : (E ^ 2 - 1) * r₀ ^ 3 = M * (x ^ 2 - r₀ ^ 2) := by
    have h1 : -2 * (E ^ 2 - 1) * r₀ ^ 3 - 2 * M * r₀ ^ 2 + 2 * M * x ^ 2 = 0 := by
      linear_combination hred - r₀ * hredp
    linarith
  have h2axE : 2 * a * x * E * r₀ = (3 * M - r₀) * x ^ 2 + M * r₀ ^ 2 - a ^ 2 * r₀ := by
    have h1 : r₀ * (3 * (E ^ 2 - 1) * r₀ ^ 2 + 4 * M * r₀ + a ^ 2 * (E ^ 2 - 1) -
        (x + a * E) ^ 2) = 0 := by
      have : x + a * E = L := by simp [x]
      rw [this]; linear_combination r₀ * hredp
    linear_combination -h1 + 3 * hE2_sub
  set sMr := Real.sqrt (M * r₀)
  have hsMr_sq : sMr ^ 2 = M * r₀ := Real.sq_sqrt (mul_pos hM hr0).le
  have hfact : ((r₀ ^ 2 - 3 * M * r₀ + 2 * a * sMr) * x ^ 2 - r₀ ^ 2 * (sMr - a) ^ 2) *
      ((r₀ ^ 2 - 3 * M * r₀ - 2 * a * sMr) * x ^ 2 - r₀ ^ 2 * (sMr + a) ^ 2) = 0 := by
    have hsq : (2 * a * x * E * r₀) ^ 2 =
        ((3 * M - r₀) * x ^ 2 + M * r₀ ^ 2 - a ^ 2 * r₀) ^ 2 := congrArg (· ^ 2) h2axE
    have hdiff_sq : ((r₀ ^ 2 - 3 * M * r₀ + 2 * a * sMr) * x ^ 2 - r₀ ^ 2 * (sMr - a) ^ 2) *
        ((r₀ ^ 2 - 3 * M * r₀ - 2 * a * sMr) * x ^ 2 - r₀ ^ 2 * (sMr + a) ^ 2) =
        ((r₀ ^ 2 - 3 * M * r₀) * x ^ 2 - r₀ ^ 2 * (sMr ^ 2 + a ^ 2)) ^ 2 -
        4 * a ^ 2 * (x ^ 2 + r₀ ^ 2) ^ 2 * sMr ^ 2 := by ring
    rw [hdiff_sq, hsMr_sq]
    linear_combination -r₀ ^ 2 * hsq + 4 * a ^ 2 * x ^ 2 * r₀ * hE2_sub
  have hbranch : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      kerrCircDenom M a σ r₀ * x ^ 2 = r₀ ^ 2 * (σ * sMr - a) ^ 2 := by
    rcases mul_eq_zero.mp hfact with h1 | h2
    · refine ⟨1, Or.inl rfl, ?_⟩
      unfold kerrCircDenom; linear_combination h1
    · refine ⟨-1, Or.inr rfl, ?_⟩
      unfold kerrCircDenom; linear_combination h2
  obtain ⟨σ, hσ, hDx2⟩ := hbranch
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsMr_gt_a : |a| < sMr := by
    have : |a| ^ 2 < sMr ^ 2 := by rw [sq_abs, hsMr_sq]; nlinarith
    nlinarith [abs_nonneg a, Real.sqrt_nonneg (M * r₀)]
  have hqa_ne : σ * sMr - a ≠ 0 := by
    intro h0
    have : |σ * sMr| = |a| := by rw [show σ * sMr = a by linarith]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hσ_abs, one_mul] at this
    linarith
  have hrhs_pos : 0 < r₀ ^ 2 * (σ * sMr - a) ^ 2 :=
    mul_pos (sq_pos_of_pos hr0) (sq_pos_of_ne_zero hqa_ne)
  have hD_pos : 0 < kerrCircDenom M a σ r₀ := by
    have hmul_pos : 0 < kerrCircDenom M a σ r₀ * x ^ 2 := by linarith
    have hx2_pos : 0 < x ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg x) with h0 | hpos
      · rw [← h0, mul_zero] at hmul_pos; linarith
      · exact hpos
    exact pos_of_mul_pos_left hmul_pos hx2_pos.le
  set D := kerrCircDenom M a σ r₀
  set q := σ * sMr
  have hq2 : q ^ 2 = M * r₀ := by simp only [q, mul_pow, hσ2, one_mul, hsMr_sq]
  have hx2_eq : x ^ 2 = r₀ ^ 2 * (q - a) ^ 2 / D := by
    rw [eq_div_iff hD_pos.ne']; linarith
  have hD_def : D = r₀ ^ 2 - 3 * M * r₀ + 2 * a * q := by
    simp only [D, kerrCircDenom, q]; ring
  have hE2_sub_D : (E ^ 2 - 1) * (r₀ * D) =
      -M * (r₀ ^ 2 - 4 * M * r₀ + 4 * a * q - a ^ 2) := by
    have hmul : r₀ ^ 2 * ((E ^ 2 - 1) * (r₀ * D) +
        M * (r₀ ^ 2 - 4 * M * r₀ + 4 * a * q - a ^ 2)) = 0 := by
      have hDx2' : D * x ^ 2 = r₀ ^ 2 * (q - a) ^ 2 := by simpa [D, q] using hDx2
      linear_combination D * hE2_sub + M * hDx2' + M * r₀ ^ 2 * hq2 -
        M * r₀ ^ 2 * hD_def
    have h0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hr0.ne')
    linarith
  have hE2_eq : E ^ 2 = kerrCircEnergy M a σ r₀ ^ 2 := by
    unfold kerrCircEnergy
    rw [div_pow, mul_pow, Real.sq_sqrt hD_pos.le]
    have h1 : E ^ 2 * (r₀ ^ 2 * D) = (r₀ ^ 2 - 2 * M * r₀ + a * q) ^ 2 := by
      linear_combination r₀ * hE2_sub_D + r₀ ^ 2 * hD_def - a ^ 2 * hq2
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hr0.ne') hD_pos.ne')]
    simpa [q, mul_comm, mul_left_comm, mul_assoc] using h1
  have hL2_eq : L ^ 2 = kerrCircAngMom M a σ r₀ ^ 2 := by
    unfold kerrCircAngMom
    rw [div_pow, mul_pow r₀ (Real.sqrt D), Real.sq_sqrt hD_pos.le]
    have hL2_rD : L ^ 2 * (r₀ * D) = M * (r₀ ^ 2 - 2 * a * q + a ^ 2) ^ 2 := by
      linear_combination -(r₀ * D) * hredp + (3 * r₀ ^ 2 + a ^ 2) * hE2_sub_D +
        4 * M * r₀ ^ 2 * hD_def - 4 * M * a ^ 2 * hq2
    have h1 : L ^ 2 * (r₀ ^ 2 * D) = (q * (r₀ ^ 2 - 2 * a * q + a ^ 2)) ^ 2 := by
      linear_combination r₀ * hL2_rD - (r₀ ^ 2 - 2 * a * q + a ^ 2) ^ 2 * hq2
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hr0.ne') hD_pos.ne')]
    simpa [q, mul_comm, mul_left_comm, mul_assoc] using h1
  have hdd : kerrRadialReducedDeriv2 M E 1 r₀ =
      -(2 * M * kerrIscoPoly M a σ r₀ / D) := by
    unfold kerrRadialReducedDeriv2 kerrIscoPoly
    rw [← neg_div, eq_div_iff hD_pos.ne']
    have hmul : D * (6 * (E ^ 2 - 1) * r₀ + 4 * M) +
        2 * M * (r₀ ^ 2 - 6 * M * r₀ + 8 * a * q - 3 * a ^ 2) = 0 := by
      linear_combination 6 * hE2_sub_D + 4 * M * hD_def
    simp only [q] at hmul; linarith
  have hstab1 : kerrRadialReducedDeriv2 M E 1 r₀ < 0 ↔ 0 < kerrIscoPoly M a σ r₀ := by
    rw [hdd, neg_lt_zero, div_pos_iff_of_pos_right hD_pos]
    constructor <;> intro h <;> nlinarith
  have hstab2 : kerrRadialReducedDeriv2 M E 1 r₀ = 0 ↔ kerrIscoPoly M a σ r₀ = 0 := by
    rw [hdd, neg_eq_zero, div_eq_zero_iff]
    constructor
    · intro h
      have h0 := h.resolve_right hD_pos.ne'
      exact (mul_eq_zero.mp h0).resolve_left (by linarith)
    · intro h; left; rw [h]; ring
  have hstab3 : 0 < kerrRadialReducedDeriv2 M E 1 r₀ ↔ kerrIscoPoly M a σ r₀ < 0 := by
    rw [hdd, Left.neg_pos_iff, div_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · nlinarith
    · intro h; right; exact ⟨by nlinarith, hD_pos⟩
  exact ⟨σ, hσ, hD_pos, hE2_eq, hL2_eq, hdd, hstab1, hstab2, hstab3⟩

private theorem kerrCirc_radial_zero {M a σ r₀ : ℝ}
    (hM : 0 < M) (hσ : σ = 1 ∨ σ = -1) (hr0 : 0 < r₀)
    (hD : 0 < kerrCircDenom M a σ r₀) :
    kerrRadialReduced M a (kerrCircEnergy M a σ r₀) (kerrCircAngMom M a σ r₀) 1 r₀ = 0 ∧
    kerrRadialReducedDeriv M a (kerrCircEnergy M a σ r₀) (kerrCircAngMom M a σ r₀) 1 r₀ = 0 ∧
    kerrRadialReducedDeriv2 M (kerrCircEnergy M a σ r₀) 1 r₀ =
      -(2 * M * kerrIscoPoly M a σ r₀ / kerrCircDenom M a σ r₀) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set sMr := Real.sqrt (M * r₀)
  have hsMr_sq : sMr ^ 2 = M * r₀ := Real.sq_sqrt (mul_pos hM hr0).le
  set q := σ * sMr
  have hq2 : q ^ 2 = M * r₀ := by simp only [q, mul_pow, hσ2, one_mul, hsMr_sq]
  set D := kerrCircDenom M a σ r₀
  set sD := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hD.le
  have hD_def : D = r₀ ^ 2 - 3 * M * r₀ + 2 * a * q := by
    simp only [D, kerrCircDenom, q]; ring
  have hE_def : kerrCircEnergy M a σ r₀ = (r₀ ^ 2 - 2 * M * r₀ + a * q) / (r₀ * sD) := by
    unfold kerrCircEnergy; simp only [q, sD, D, sMr]; ring
  have hL_def : kerrCircAngMom M a σ r₀ = q * (r₀ ^ 2 - 2 * a * q + a ^ 2) / (r₀ * sD) := by
    unfold kerrCircAngMom; simp only [q, sD, D, sMr]; ring
  have hLaE : kerrCircAngMom M a σ r₀ - a * kerrCircEnergy M a σ r₀ =
      r₀ * (q - a) / sD := by
    rw [hE_def, hL_def]
    field_simp [hr0.ne', hsD_pos.ne']
    linear_combination -2 * a * hq2
  have hE2m1 : kerrCircEnergy M a σ r₀ ^ 2 - 1 =
      -(M * (r₀ ^ 2 - 4 * M * r₀ + 4 * a * q - a ^ 2)) / (r₀ * D) := by
    rw [hE_def, div_pow, mul_pow, hsD_sq]
    field_simp [hr0.ne', hD.ne']
    rw [hD_def]
    linear_combination a ^ 2 * hq2
  have hL2_val : kerrCircAngMom M a σ r₀ ^ 2 =
      M * (r₀ ^ 4 - 4 * a * q * r₀ ^ 2 + 2 * a ^ 2 * r₀ ^ 2 +
        4 * a ^ 2 * M * r₀ - 4 * a ^ 3 * q + a ^ 4) / (r₀ * D) := by
    have hsq_exp : (r₀ ^ 2 - 2 * a * q + a ^ 2) ^ 2 =
        r₀ ^ 4 - 4 * a * q * r₀ ^ 2 + 2 * a ^ 2 * r₀ ^ 2 +
          4 * a ^ 2 * M * r₀ - 4 * a ^ 3 * q + a ^ 4 := by
      linear_combination 4 * a ^ 2 * hq2
    rw [hL_def, div_pow, mul_pow q, mul_pow r₀, hq2, hsq_exp, hsD_sq]
    field_simp [hr0.ne', hD.ne']
  have hredp : kerrRadialReducedDeriv M a (kerrCircEnergy M a σ r₀)
      (kerrCircAngMom M a σ r₀) 1 r₀ = 0 := by
    unfold kerrRadialReducedDeriv
    rw [hE2m1, hL2_val]
    field_simp [hr0.ne', hD.ne']
    rw [hD_def]; ring
  have hred : kerrRadialReduced M a (kerrCircEnergy M a σ r₀)
      (kerrCircAngMom M a σ r₀) 1 r₀ = 0 := by
    have hsub : kerrRadialReduced M a (kerrCircEnergy M a σ r₀)
        (kerrCircAngMom M a σ r₀) 1 r₀ -
        r₀ * kerrRadialReducedDeriv M a (kerrCircEnergy M a σ r₀)
          (kerrCircAngMom M a σ r₀) 1 r₀ = 0 := by
      unfold kerrRadialReduced kerrRadialReducedDeriv
      have : (kerrCircEnergy M a σ r₀ ^ 2 - 1) * r₀ ^ 3 + 2 * M * 1 * r₀ ^ 2 +
          (a ^ 2 * (kerrCircEnergy M a σ r₀ ^ 2 - 1) - kerrCircAngMom M a σ r₀ ^ 2) * r₀ +
          2 * M * (kerrCircAngMom M a σ r₀ - a * kerrCircEnergy M a σ r₀) ^ 2 -
          r₀ * (3 * (kerrCircEnergy M a σ r₀ ^ 2 - 1) * r₀ ^ 2 + 4 * M * 1 * r₀ +
            (a ^ 2 * (kerrCircEnergy M a σ r₀ ^ 2 - 1) - kerrCircAngMom M a σ r₀ ^ 2)) =
          -2 * (kerrCircEnergy M a σ r₀ ^ 2 - 1) * r₀ ^ 3 - 2 * M * r₀ ^ 2 +
            2 * M * (kerrCircAngMom M a σ r₀ - a * kerrCircEnergy M a σ r₀) ^ 2 := by ring
      rw [this, hE2m1, hLaE, div_pow, hsD_sq]
      field_simp [hr0.ne', hD.ne']
      rw [hD_def]
      linear_combination 2 * M * r₀ ^ 2 * hq2
    rw [hredp] at hsub
    linarith
  have hdd : kerrRadialReducedDeriv2 M (kerrCircEnergy M a σ r₀) 1 r₀ =
      -(2 * M * kerrIscoPoly M a σ r₀ / D) := by
    unfold kerrRadialReducedDeriv2 kerrIscoPoly
    rw [hE2m1]
    field_simp [hr0.ne', hD.ne']
    rw [hD_def]
    simp only [q]; ring
  exact ⟨hred, hredp, hdd⟩

theorem circular_timelike_kerr_geodesic_exists {M a σ r₀ : ℝ}
    (hM : 0 < M) (ha : |a| ≤ M) (hσ : σ = 1 ∨ σ = -1)
    (hrp : kerrRPlus M a < r₀) (hD : 0 < kerrCircDenom M a σ r₀) :
    0 < kerrCircEnergy M a σ r₀ ∧
    0 < σ * kerrCircAngMom M a σ r₀ ∧
    kerrRadialReducedDeriv2 M (kerrCircEnergy M a σ r₀) 1 r₀ =
      -(2 * M * kerrIscoPoly M a σ r₀ / kerrCircDenom M a σ r₀) ∧
    ∃ γ v : ℝ → Coord4,
      IsEquatorialKerrGeodesic M a univ γ v ∧
      ∀ s : ℝ,
        γ s 1 = r₀ ∧
        kerrKillingEnergy M a (γ s) (v s) = kerrCircEnergy M a σ r₀ ∧
        kerrKillingAngMom M a (γ s) (v s) = kerrCircAngMom M a σ r₀ ∧
        quadForm (kerrMetric M a (γ s)) (v s) = -1 := by
  have hrp_ge_M : M ≤ kerrRPlus M a := by
    unfold kerrRPlus; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hr_gt_M : M < r₀ := lt_of_le_of_lt hrp_ge_M hrp
  have hr0 : 0 < r₀ := lt_trans hM hr_gt_M
  have hΔ0 : 0 < kerrDelta M a r₀ := kerrDelta_pos_of_gt_rPlus ha hrp
  obtain ⟨hred, hredp, hdd⟩ := kerrCirc_radial_zero hM hσ hr0 hD
  obtain ⟨_, hgeo, hcons⟩ :=
    circular_equatorial_kerr_geodesic_of_radial hr0.ne' hΔ0.ne' hred hredp
  have hsMr_pos : 0 < Real.sqrt (M * r₀) := Real.sqrt_pos.mpr (mul_pos hM hr0)
  have hsMr_lt_r : Real.sqrt (M * r₀) < r₀ := by
    rw [Real.sqrt_lt' hr0]; nlinarith
  have ha_lt_sMr : |a| < Real.sqrt (M * r₀) := by
    have ha2 : a ^ 2 ≤ M ^ 2 := by
      have : |a| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg a]
      rwa [sq_abs] at this
    have : |a| ^ 2 < Real.sqrt (M * r₀) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (mul_pos hM hr0).le]; nlinarith
    nlinarith [abs_nonneg a, hsMr_pos]
  have hE_pos : 0 < kerrCircEnergy M a σ r₀ := by
    unfold kerrCircEnergy
    refine div_pos ?_ (mul_pos hr0 (Real.sqrt_pos.mpr hD))
    rcases hσ with rfl | rfl
    · have ha_le : -Real.sqrt (M * r₀) < a := (abs_lt.mp ha_lt_sMr).1
      have ha_le2 : a < Real.sqrt (M * r₀) := (abs_lt.mp ha_lt_sMr).2
      have h1 : a ^ 2 < a * Real.sqrt (M * r₀) ∨ a ≤ 0 := by
        by_cases h : 0 < a
        · left; nlinarith
        · right; linarith
      unfold kerrDelta at hΔ0
      unfold kerrCircDenom at hD
      nlinarith [abs_le.mp ha]
    · unfold kerrCircDenom at hD
      have ha_abs := abs_lt.mp ha_lt_sMr
      have h1 : 0 < M * r₀ + a * Real.sqrt (M * r₀) := by
        have hsq : Real.sqrt (M * r₀) ^ 2 = M * r₀ := Real.sq_sqrt (mul_pos hM hr0).le
        nlinarith [hsMr_pos, ha_abs.1, ha_abs.2]
      linarith
  have hσL_pos : 0 < σ * kerrCircAngMom M a σ r₀ := by
    unfold kerrCircAngMom
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hEq : σ * (σ * Real.sqrt (M * r₀) * (r₀ ^ 2 - 2 * σ * a * Real.sqrt (M * r₀) + a ^ 2) /
        (r₀ * Real.sqrt (kerrCircDenom M a σ r₀))) =
        Real.sqrt (M * r₀) * (r₀ ^ 2 - 2 * σ * a * Real.sqrt (M * r₀) + a ^ 2) /
          (r₀ * Real.sqrt (kerrCircDenom M a σ r₀)) := by
      rw [← mul_div_assoc]
      congr 1
      linear_combination
        Real.sqrt (M * r₀) * (r₀ ^ 2 - 2 * σ * a * Real.sqrt (M * r₀) + a ^ 2) * hσ2
    rw [hEq]
    refine div_pos (mul_pos hsMr_pos ?_) (mul_pos hr0 (Real.sqrt_pos.mpr hD))
    have hbound : |2 * σ * a * Real.sqrt (M * r₀)| ≤ 2 * |a| * r₀ := by
      have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hσa, mul_one,
        abs_of_pos hsMr_pos]
      nlinarith [abs_nonneg a]
    have h2 : 2 * σ * a * Real.sqrt (M * r₀) ≤ 2 * |a| * r₀ := (abs_le.mp hbound).2
    have h3 : (r₀ - |a|) ^ 2 = r₀ ^ 2 - 2 * |a| * r₀ + a ^ 2 := by rw [sub_sq, sq_abs]; ring
    have h4 : |a| < r₀ := lt_trans ha_lt_sMr hsMr_lt_r
    nlinarith [sq_pos_of_pos (sub_pos.mpr h4)]
  refine ⟨hE_pos, hσL_pos, hdd, _, _, hgeo, fun s => ?_⟩
  obtain ⟨hE, hL, hκ⟩ := hcons s
  exact ⟨rfl, hE, hL, hκ⟩

private theorem kerrCircDenom_pos_of_gt_photon {M a σ r_ph r : ℝ}
    (hM : 0 < M) (hM_le : M ≤ r_ph) (hgt : r_ph < r)
    (hzero : kerrCircDenom M a σ r_ph = 0) :
    0 < kerrCircDenom M a σ r := by
  have hr_ph_pos : 0 < r_ph := lt_of_lt_of_le hM hM_le
  have hr_pos : 0 < r := lt_trans hr_ph_pos hgt
  set u := Real.sqrt r
  set u0 := Real.sqrt r_ph
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hr_pos
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr hr_ph_pos
  have hu_gt : u0 < u := Real.sqrt_lt_sqrt hr_ph_pos.le hgt
  have hu0_sq : u0 ^ 2 = r_ph := Real.sq_sqrt hr_ph_pos.le
  have hu_sq : u ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hu0_ge : M ≤ u0 ^ 2 := by linarith
  have hMr0 : Real.sqrt (M * r_ph) = Real.sqrt M * u0 := Real.sqrt_mul hM.le r_ph
  have hMr : Real.sqrt (M * r) = Real.sqrt M * u := Real.sqrt_mul hM.le r
  have hD0_u' : u0 ^ 3 - 3 * M * u0 + 2 * σ * a * Real.sqrt M = 0 := by
    have h1 : u0 ^ 4 - 3 * M * u0 ^ 2 + 2 * σ * a * (Real.sqrt M * u0) = 0 := by
      unfold kerrCircDenom at hzero
      rw [hMr0, ← hu0_sq] at hzero
      linarith
    have h2 : u0 * (u0 ^ 3 - 3 * M * u0 + 2 * σ * a * Real.sqrt M) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hu0_pos.ne'
  have hinc : 0 < (u ^ 3 - 3 * M * u) - (u0 ^ 3 - 3 * M * u0) := by
    have hfac : (u ^ 3 - 3 * M * u) - (u0 ^ 3 - 3 * M * u0) =
        (u - u0) * (u ^ 2 + u * u0 + u0 ^ 2 - 3 * M) := by ring
    rw [hfac]
    refine mul_pos (sub_pos.mpr hu_gt) ?_
    nlinarith
  have hpos_u : 0 < u ^ 3 - 3 * M * u + 2 * σ * a * Real.sqrt M := by linarith
  have hmul := mul_pos hu_pos hpos_u
  unfold kerrCircDenom
  rw [hMr, ← hu_sq]
  linarith

private theorem kerrCircDenom_zero_at_photon {M a : ℝ} (hM : 0 < M) (ha0 : 0 < a) (haM : a < M) :
    kerrCircDenom M a 1 (kerrPhotonRadiusPrograde M a) = 0 ∧
    kerrCircDenom M a (-1) (kerrPhotonRadiusRetrograde M a) = 0 := by
  obtain ⟨hpro_root, hret_root, hrp_lt_pro, hpro_lt_3M, hret_gt_3M, _, _⟩ :=
    kerrPhotonRadius_roots_and_ordering hM ha0 haM
  have hrp_pos : 0 < kerrRPlus M a := by
    unfold kerrRPlus; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  constructor
  · set r := kerrPhotonRadiusPrograde M a
    have hr_pos : 0 < r := lt_trans hrp_pos hrp_lt_pro
    have hsMr_pos : 0 < Real.sqrt (M * r) := Real.sqrt_pos.mpr (mul_pos hM hr_pos)
    have hcub : r * (3 * M - r) ^ 2 = 4 * M * a ^ 2 := by
      unfold kerrPhotonCubic at hpro_root; linarith
    have hsq : (r * (3 * M - r)) ^ 2 = (2 * a * Real.sqrt (M * r)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hM hr_pos).le]
      linear_combination r * hcub
    have hlhs : 0 < r * (3 * M - r) := mul_pos hr_pos (sub_pos.mpr hpro_lt_3M)
    have hrhs : 0 < 2 * a * Real.sqrt (M * r) := by positivity
    have heq : r * (3 * M - r) = 2 * a * Real.sqrt (M * r) := by nlinarith
    unfold kerrCircDenom; linarith
  · set r := kerrPhotonRadiusRetrograde M a
    have hr_pos : 0 < r := by linarith
    have hsMr_pos : 0 < Real.sqrt (M * r) := Real.sqrt_pos.mpr (mul_pos hM hr_pos)
    have hcub : r * (r - 3 * M) ^ 2 = 4 * M * a ^ 2 := by
      unfold kerrPhotonCubic at hret_root; linarith
    have hsq : (r * (r - 3 * M)) ^ 2 = (2 * a * Real.sqrt (M * r)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hM hr_pos).le]
      linear_combination r * hcub
    have hlhs : 0 < r * (r - 3 * M) := mul_pos hr_pos (sub_pos.mpr hret_gt_3M)
    have hrhs : 0 < 2 * a * Real.sqrt (M * r) := by positivity
    have heq : r * (r - 3 * M) = 2 * a * Real.sqrt (M * r) := by nlinarith
    unfold kerrCircDenom; linarith

private theorem hasDerivAt_kerrIscoPoly {M a σ r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    HasDerivAt (kerrIscoPoly M a σ) (2 * kerrCircDenom M a σ r / r) r := by
  unfold kerrIscoPoly
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ => 6 * M * x) (6 * M) r := by
    simpa using (hasDerivAt_id r).const_mul (6 * M)
  have hMr : HasDerivAt (fun x : ℝ => M * x) M r := by
    simpa using (hasDerivAt_id r).const_mul M
  have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (M * x)) (M / (2 * Real.sqrt (M * r))) r :=
    hMr.sqrt (mul_pos hM hr).ne'
  have hterm : HasDerivAt (fun x : ℝ => 8 * σ * a * Real.sqrt (M * x))
      (8 * σ * a * (M / (2 * Real.sqrt (M * r)))) r := hsq.const_mul (8 * σ * a)
  convert ((h2.sub h1).add hterm).sub_const (3 * a ^ 2) using 1
  have hsMr_pos : 0 < Real.sqrt (M * r) := Real.sqrt_pos.mpr (mul_pos hM hr)
  have hsMr_sq : Real.sqrt (M * r) ^ 2 = M * r := Real.sq_sqrt (mul_pos hM hr).le
  unfold kerrCircDenom
  field_simp [hr.ne', hsMr_pos.ne']
  simp only [mul_comm r M]
  linear_combination 8 * σ * a * hsMr_sq

private theorem kerrIscoPoly_strictMonoOn {M a σ r_ph : ℝ}
    (hM : 0 < M) (hM_le : M ≤ r_ph)
    (hzero : kerrCircDenom M a σ r_ph = 0) :
    StrictMonoOn (kerrIscoPoly M a σ) (Ici r_ph) := by
  have hr_ph_pos : 0 < r_ph := lt_of_lt_of_le hM hM_le
  refine strictMonoOn_of_deriv_pos (convex_Ici r_ph) ?_ ?_
  · intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr_ph_pos hr
    exact (hasDerivAt_kerrIscoPoly hM hr_pos).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := lt_trans hr_ph_pos hr
    rw [(hasDerivAt_kerrIscoPoly hM hr_pos).deriv]
    exact div_pos (mul_pos (by norm_num)
      (kerrCircDenom_pos_of_gt_photon hM hM_le hr hzero)) hr_pos

theorem kerr_isco_existence_uniqueness_and_ordering {M a : ℝ}
    (hM : 0 < M) (ha0 : 0 < a) (haM : a < M) :
    (∃! r_pro : ℝ, kerrPhotonRadiusPrograde M a < r_pro ∧ kerrIscoPoly M a 1 r_pro = 0) ∧
    (∃ r_pro : ℝ,
      kerrRPlus M a < kerrPhotonRadiusPrograde M a ∧
      kerrPhotonRadiusPrograde M a < r_pro ∧
      r_pro < 6 * M ∧
      kerrIscoPoly M a 1 r_pro = 0 ∧
      0 < kerrCircDenom M a 1 r_pro ∧
      (∀ r : ℝ, kerrPhotonRadiusPrograde M a < r →
        (r_pro < r ↔ 0 < kerrIscoPoly M a 1 r) ∧
        (r = r_pro ↔ kerrIscoPoly M a 1 r = 0) ∧
        (r < r_pro ↔ kerrIscoPoly M a 1 r < 0)) ∧
      ∃ γ v : ℝ → Coord4,
        IsEquatorialKerrGeodesic M a univ γ v ∧
        ∀ s : ℝ,
          γ s 1 = r_pro ∧
          kerrKillingEnergy M a (γ s) (v s) = kerrCircEnergy M a 1 r_pro ∧
          kerrKillingAngMom M a (γ s) (v s) = kerrCircAngMom M a 1 r_pro ∧
          quadForm (kerrMetric M a (γ s)) (v s) = -1) ∧
    (∃! r_ret : ℝ, kerrPhotonRadiusRetrograde M a < r_ret ∧ kerrIscoPoly M a (-1) r_ret = 0) ∧
    (∃ r_ret : ℝ,
      6 * M < r_ret ∧
      r_ret < 9 * M ∧
      kerrIscoPoly M a (-1) r_ret = 0 ∧
      0 < kerrCircDenom M a (-1) r_ret ∧
      (∀ r : ℝ, kerrPhotonRadiusRetrograde M a < r →
        (r_ret < r ↔ 0 < kerrIscoPoly M a (-1) r) ∧
        (r = r_ret ↔ kerrIscoPoly M a (-1) r = 0) ∧
        (r < r_ret ↔ kerrIscoPoly M a (-1) r < 0)) ∧
      ∃ γ v : ℝ → Coord4,
        IsEquatorialKerrGeodesic M a univ γ v ∧
        ∀ s : ℝ,
          γ s 1 = r_ret ∧
          kerrKillingEnergy M a (γ s) (v s) = kerrCircEnergy M a (-1) r_ret ∧
          kerrKillingAngMom M a (γ s) (v s) = kerrCircAngMom M a (-1) r_ret ∧
          quadForm (kerrMetric M a (γ s)) (v s) = -1) := by
  have habs : |a| ≤ M := by rw [abs_of_pos ha0]; exact haM.le
  obtain ⟨_, _, hrp_lt_pro, hpro_lt_3M, hret_gt_3M, hret_lt_4M, _⟩ :=
    kerrPhotonRadius_roots_and_ordering hM ha0 haM
  obtain ⟨hDpro0, hDret0⟩ := kerrCircDenom_zero_at_photon hM ha0 haM
  have hrp_ge_M : M ≤ kerrRPlus M a := by
    unfold kerrRPlus; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hpro_gt_M : M ≤ kerrPhotonRadiusPrograde M a := le_trans hrp_ge_M hrp_lt_pro.le
  have hret_gt_M : M ≤ kerrPhotonRadiusRetrograde M a := by linarith
  have hmono_pro := kerrIscoPoly_strictMonoOn hM hpro_gt_M hDpro0
  have hmono_ret := kerrIscoPoly_strictMonoOn hM hret_gt_M hDret0
  have hf_at_ph : ∀ σ r_ph : ℝ, kerrRPlus M a < r_ph → kerrCircDenom M a σ r_ph = 0 →
      kerrIscoPoly M a σ r_ph < 0 := by
    intro σ r_ph hr_gt hD0
    have hΔ0 : 0 < kerrDelta M a r_ph := kerrDelta_pos_of_gt_rPlus habs hr_gt
    unfold kerrIscoPoly
    unfold kerrCircDenom at hD0
    unfold kerrDelta at hΔ0
    linarith
  have hf_pro_ph_neg : kerrIscoPoly M a 1 (kerrPhotonRadiusPrograde M a) < 0 :=
    hf_at_ph 1 _ hrp_lt_pro hDpro0
  have hf_pro_6M_pos : 0 < kerrIscoPoly M a 1 (6 * M) := by
    unfold kerrIscoPoly
    have hs6 : 2 * M < Real.sqrt (M * (6 * M)) := by
      rw [Real.lt_sqrt (by linarith)]; nlinarith
    nlinarith
  have hcont_pro : ContinuousOn (kerrIscoPoly M a 1)
      (Icc (kerrPhotonRadiusPrograde M a) (6 * M)) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le hM hpro_gt_M) hr.1
    exact (hasDerivAt_kerrIscoPoly hM hr_pos).continuousAt.continuousWithinAt
  have hmem_pro : (0 : ℝ) ∈ kerrIscoPoly M a 1 '' Icc (kerrPhotonRadiusPrograde M a) (6 * M) :=
    intermediate_value_Icc (by linarith) hcont_pro ⟨hf_pro_ph_neg.le, hf_pro_6M_pos.le⟩
  obtain ⟨r_pro, ⟨hr_pro_ge, hr_pro_le⟩, hr_pro_root⟩ := hmem_pro
  have hr_pro_gt : kerrPhotonRadiusPrograde M a < r_pro :=
    lt_of_le_of_ne hr_pro_ge (fun h => by rw [h, hr_pro_root] at hf_pro_ph_neg; linarith)
  have hr_pro_lt : r_pro < 6 * M :=
    lt_of_le_of_ne hr_pro_le (fun h => by rw [← h, hr_pro_root] at hf_pro_6M_pos; linarith)
  have hD_pro_pos : 0 < kerrCircDenom M a 1 r_pro :=
    kerrCircDenom_pos_of_gt_photon hM hpro_gt_M hr_pro_gt hDpro0
  obtain ⟨_, _, _, γ_pro, v_pro, hgeo_pro, hcons_pro⟩ :=
    circular_timelike_kerr_geodesic_exists hM habs (Or.inl rfl) (lt_trans hrp_lt_pro hr_pro_gt)
      hD_pro_pos
  have hf_ret_6M_neg : kerrIscoPoly M a (-1) (6 * M) < 0 := by
    unfold kerrIscoPoly
    have hs6 : 0 < Real.sqrt (M * (6 * M)) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have hf_ret_9M_pos : 0 < kerrIscoPoly M a (-1) (9 * M) := by
    unfold kerrIscoPoly
    have hs9 : Real.sqrt (M * (9 * M)) = 3 * M := by
      have : M * (9 * M) = (3 * M) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    rw [hs9]; nlinarith
  have hcont_ret : ContinuousOn (kerrIscoPoly M a (-1)) (Icc (6 * M) (9 * M)) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    exact (hasDerivAt_kerrIscoPoly hM hr_pos).continuousAt.continuousWithinAt
  have hmem_ret : (0 : ℝ) ∈ kerrIscoPoly M a (-1) '' Icc (6 * M) (9 * M) :=
    intermediate_value_Icc (by linarith) hcont_ret ⟨hf_ret_6M_neg.le, hf_ret_9M_pos.le⟩
  obtain ⟨r_ret, ⟨hr_ret_ge, hr_ret_le⟩, hr_ret_root⟩ := hmem_ret
  have hr_ret_gt6 : 6 * M < r_ret :=
    lt_of_le_of_ne hr_ret_ge (fun h => by rw [h, hr_ret_root] at hf_ret_6M_neg; linarith)
  have hr_ret_lt9 : r_ret < 9 * M :=
    lt_of_le_of_ne hr_ret_le (fun h => by rw [← h, hr_ret_root] at hf_ret_9M_pos; linarith)
  have hr_ret_gt_ph : kerrPhotonRadiusRetrograde M a < r_ret := by linarith
  have hD_ret_pos : 0 < kerrCircDenom M a (-1) r_ret :=
    kerrCircDenom_pos_of_gt_photon hM hret_gt_M hr_ret_gt_ph hDret0
  obtain ⟨_, _, _, γ_ret, v_ret, hgeo_ret, hcons_ret⟩ :=
    circular_timelike_kerr_geodesic_exists hM habs (Or.inr rfl)
      (by linarith [hrp_lt_pro, hpro_lt_3M, hret_gt_3M]) hD_ret_pos
  have htri : ∀ (σ r_ph r_i : ℝ), StrictMonoOn (kerrIscoPoly M a σ) (Ici r_ph) →
      r_ph < r_i → kerrIscoPoly M a σ r_i = 0 →
      ∀ r : ℝ, r_ph < r →
        (r_i < r ↔ 0 < kerrIscoPoly M a σ r) ∧
        (r = r_i ↔ kerrIscoPoly M a σ r = 0) ∧
        (r < r_i ↔ kerrIscoPoly M a σ r < 0) := by
    intro σ r_ph r_i hmono hri_gt hri_root r hr_gt
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; rw [← hri_root]; exact hmono hri_gt.le hr_gt.le h
      · intro h; by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := hmono hr_gt.le hri_gt.le hlt; linarith
    · constructor
      · intro h; rw [h, hri_root]
      · intro h
        rcases lt_trichotomy r r_i with hlt | heq | hgt
        · have := hmono hr_gt.le hri_gt.le hlt; linarith
        · exact heq
        · have := hmono hri_gt.le hr_gt.le hgt; linarith
    · constructor
      · intro h; rw [← hri_root]; exact hmono hr_gt.le hri_gt.le h
      · intro h; by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · linarith
        · have := hmono hri_gt.le hr_gt.le hgt; linarith
  have htri_pro := htri 1 _ r_pro hmono_pro hr_pro_gt hr_pro_root
  have htri_ret := htri (-1) _ r_ret hmono_ret hr_ret_gt_ph hr_ret_root
  refine ⟨⟨r_pro, ⟨hr_pro_gt, hr_pro_root⟩, fun r ⟨hr1, hr2⟩ => (htri_pro r hr1).2.1.mpr hr2⟩,
    ⟨r_pro, hrp_lt_pro, hr_pro_gt, hr_pro_lt, hr_pro_root, hD_pro_pos, htri_pro,
      γ_pro, v_pro, hgeo_pro, hcons_pro⟩,
    ⟨r_ret, ⟨hr_ret_gt_ph, hr_ret_root⟩, fun r ⟨hr1, hr2⟩ => (htri_ret r hr1).2.1.mpr hr2⟩,
    ⟨r_ret, hr_ret_gt6, hr_ret_lt9, hr_ret_root, hD_ret_pos, htri_ret,
      γ_ret, v_ret, hgeo_ret, hcons_ret⟩⟩

theorem kerr_isco_schwarzschild_reduction {M σ : ℝ} (hM : 0 < M) :
    (∀ r : ℝ, 0 < r → (kerrIscoPoly M 0 σ r = 0 ↔ r = 6 * M)) ∧
    kerrCircEnergy M 0 σ (6 * M) = 2 * Real.sqrt 2 / 3 ∧
    (5 : ℝ) / 100 < 1 - kerrCircEnergy M 0 σ (6 * M) ∧
    1 - kerrCircEnergy M 0 σ (6 * M) < 6 / 100 := by
  have hpoly : ∀ r : ℝ, 0 < r → (kerrIscoPoly M 0 σ r = 0 ↔ r = 6 * M) := by
    intro r hr
    unfold kerrIscoPoly
    constructor
    · intro h
      have hfac : r * (r - 6 * M) = 0 := by linarith
      have := (mul_eq_zero.mp hfac).resolve_left hr.ne'
      linarith
    · intro h; rw [h]; ring
  have hE : kerrCircEnergy M 0 σ (6 * M) = 2 * Real.sqrt 2 / 3 := by
    unfold kerrCircEnergy kerrCircDenom
    have hD : (6 * M) ^ 2 - 3 * M * (6 * M) + 2 * σ * 0 * Real.sqrt (M * (6 * M)) =
        (3 * M) ^ 2 * 2 := by ring
    rw [hD, Real.sqrt_mul (sq_nonneg (3 * M)), Real.sqrt_sq (by linarith)]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hM.ne', hs2]
    rw [hs2_sq]; ring
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (5 : ℝ) / 100 < 1 - 2 * Real.sqrt 2 / 3 := by nlinarith
  have hhi : 1 - 2 * Real.sqrt 2 / 3 < 6 / 100 := by nlinarith
  exact ⟨hpoly, hE, by rw [hE]; exact hlo, by rw [hE]; exact hhi⟩

theorem kerr_isco_extremal_limits_and_efficiency {M : ℝ} (hM : 0 < M) :
    0 < Real.sqrt 3 ∧ 0 < 3 * Real.sqrt 3 ∧
    (∀ r : ℝ, M < r → (kerrIscoPoly M M (-1) r = 0 ↔ r = 9 * M)) ∧
    kerrCircEnergy M M (-1) (9 * M) = 5 / (3 * Real.sqrt 3) ∧
    kerrCircAngMom M M (-1) (9 * M) = -(22 * M / (3 * Real.sqrt 3)) ∧
    kerrIscoPoly M M 1 M = 0 ∧
    (∀ r : ℝ, M < r → 0 < kerrIscoPoly M M 1 r ∧ 0 < kerrCircDenom M M 1 r) ∧
    Tendsto (kerrCircEnergy M M 1) (𝓝[>] M) (𝓝 (1 / Real.sqrt 3)) ∧
    (42 : ℝ) / 100 < 1 - 1 / Real.sqrt 3 ∧
    1 - 1 / Real.sqrt 3 < 43 / 100 ∧
    7 * (1 - 2 * Real.sqrt 2 / 3) < 1 - 1 / Real.sqrt 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hret_iff : ∀ r : ℝ, M < r → (kerrIscoPoly M M (-1) r = 0 ↔ r = 9 * M) := by
    intro r hr
    set u := Real.sqrt (r / M)
    have hr_pos : 0 < r := lt_trans hM hr
    have hu_gt1 : 1 < u := by
      rw [Real.lt_sqrt (by norm_num)]; simpa using (one_lt_div hM).mpr hr
    have hu_sq : u ^ 2 = r / M := Real.sq_sqrt (div_pos hr_pos hM).le
    have hr_eq : r = M * u ^ 2 := by rw [hu_sq]; field_simp [hM.ne']
    have hMr : Real.sqrt (M * r) = M * u := by
      rw [hr_eq, show M * (M * u ^ 2) = (M * u) ^ 2 by ring]
      exact Real.sqrt_sq (by nlinarith)
    unfold kerrIscoPoly
    rw [hMr, hr_eq]
    have hfac : (M * u ^ 2) ^ 2 - 6 * M * (M * u ^ 2) + 8 * -1 * M * (M * u) - 3 * M ^ 2 =
        M ^ 2 * (u - 3) * (u + 1) ^ 3 := by ring
    rw [hfac]
    constructor
    · intro h
      have h1 : u - 3 = 0 := by
        have hpos : 0 < M ^ 2 * (u + 1) ^ 3 := by positivity
        nlinarith
      have hu3 : u = 3 := by linarith
      rw [hu3]; ring
    · intro h
      have hu2 : u ^ 2 = 9 := by nlinarith
      have hu3 : u = 3 := by nlinarith
      rw [hu3]; ring
  have hret_E : kerrCircEnergy M M (-1) (9 * M) = 5 / (3 * Real.sqrt 3) := by
    unfold kerrCircEnergy kerrCircDenom
    have hs9 : Real.sqrt (M * (9 * M)) = 3 * M := by
      rw [show M * (9 * M) = (3 * M) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [hs9]
    have hD : (9 * M) ^ 2 - 3 * M * (9 * M) + 2 * -1 * M * (3 * M) = (4 * M) ^ 2 * 3 := by ring
    rw [hD, Real.sqrt_mul (sq_nonneg (4 * M)), Real.sqrt_sq (by linarith)]
    field_simp [hM.ne', hs3_pos.ne']
    ring
  have hret_L : kerrCircAngMom M M (-1) (9 * M) = -(22 * M / (3 * Real.sqrt 3)) := by
    unfold kerrCircAngMom kerrCircDenom
    have hs9 : Real.sqrt (M * (9 * M)) = 3 * M := by
      rw [show M * (9 * M) = (3 * M) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [hs9]
    have hD : (9 * M) ^ 2 - 3 * M * (9 * M) + 2 * -1 * M * (3 * M) = (4 * M) ^ 2 * 3 := by ring
    rw [hD, Real.sqrt_mul (sq_nonneg (4 * M)), Real.sqrt_sq (by linarith)]
    field_simp [hM.ne', hs3_pos.ne']
    ring
  have hpro_M : kerrIscoPoly M M 1 M = 0 := by
    unfold kerrIscoPoly
    have : Real.sqrt (M * M) = M := by rw [← sq, Real.sqrt_sq hM.le]
    rw [this]; ring
  have hpro_pos : ∀ r : ℝ, M < r → 0 < kerrIscoPoly M M 1 r ∧ 0 < kerrCircDenom M M 1 r := by
    intro r hr
    set u := Real.sqrt (r / M)
    have hr_pos : 0 < r := lt_trans hM hr
    have hu_gt1 : 1 < u := by
      rw [Real.lt_sqrt (by norm_num)]; simpa using (one_lt_div hM).mpr hr
    have hu_sq : u ^ 2 = r / M := Real.sq_sqrt (div_pos hr_pos hM).le
    have hr_eq : r = M * u ^ 2 := by rw [hu_sq]; field_simp [hM.ne']
    have hMr : Real.sqrt (M * r) = M * u := by
      rw [hr_eq, show M * (M * u ^ 2) = (M * u) ^ 2 by ring]
      exact Real.sqrt_sq (by nlinarith)
    constructor
    · unfold kerrIscoPoly
      rw [hMr, hr_eq]
      have hfac : (M * u ^ 2) ^ 2 - 6 * M * (M * u ^ 2) + 8 * 1 * M * (M * u) - 3 * M ^ 2 =
          M ^ 2 * (u - 1) ^ 3 * (u + 3) := by ring
      rw [hfac]; positivity
    · unfold kerrCircDenom
      rw [hMr, hr_eq]
      have hfac : (M * u ^ 2) ^ 2 - 3 * M * (M * u ^ 2) + 2 * 1 * M * (M * u) =
          M ^ 2 * u * (u - 1) ^ 2 * (u + 2) := by ring
      rw [hfac]; positivity
  have hpro_tendsto : Tendsto (kerrCircEnergy M M 1) (𝓝[>] M) (𝓝 (1 / Real.sqrt 3)) := by
    let g : ℝ → ℝ := fun r =>
      let u := Real.sqrt (r / M)
      (u ^ 2 + u - 1) / (u * Real.sqrt (u * (u + 2)))
    have hev : kerrCircEnergy M M 1 =ᶠ[𝓝[>] M] g := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : M < r)
      set u := Real.sqrt (r / M)
      have hr_pos : 0 < r := lt_trans hM hr
      have hu_gt1 : 1 < u := by
        rw [Real.lt_sqrt (by norm_num)]; simpa using (one_lt_div hM).mpr hr
      have hu_sq : u ^ 2 = r / M := Real.sq_sqrt (div_pos hr_pos hM).le
      have hr_eq : r = M * u ^ 2 := by rw [hu_sq]; field_simp [hM.ne']
      have hMr : Real.sqrt (M * r) = M * u := by
        rw [hr_eq, show M * (M * u ^ 2) = (M * u) ^ 2 by ring]
        exact Real.sqrt_sq (by nlinarith)
      unfold kerrCircEnergy kerrCircDenom
      simp only [g]
      rw [hMr, hr_eq]
      have hD_fac : (M * u ^ 2) ^ 2 - 3 * M * (M * u ^ 2) + 2 * 1 * M * (M * u) =
          (M * (u - 1)) ^ 2 * (u * (u + 2)) := by ring
      rw [hD_fac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith)]
      have hnum : (M * u ^ 2) ^ 2 - 2 * M * (M * u ^ 2) + 1 * M * (M * u) =
          M ^ 2 * u * (u - 1) * (u ^ 2 + u - 1) := by ring
      rw [hnum]
      have hu_ne : u ≠ 0 := by linarith
      have hu1_ne : u - 1 ≠ 0 := by linarith
      have hs_ne : Real.sqrt (u * (u + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hdiv_M : M * u ^ 2 / M = u ^ 2 := by field_simp [hM.ne']
      rw [hdiv_M, Real.sqrt_sq (by linarith : 0 ≤ u)]
      field_simp [hM.ne', hu_ne, hu1_ne, hs_ne]
    have hg_cont : ContinuousAt g M := by
      have huM : Real.sqrt (M / M) = 1 := by rw [div_self hM.ne', Real.sqrt_one]
      have hden : Real.sqrt (M / M) *
          Real.sqrt (Real.sqrt (M / M) * (Real.sqrt (M / M) + 2)) ≠ 0 := by
        rw [huM]; norm_num
      change ContinuousAt (fun r =>
        (Real.sqrt (r / M) ^ 2 + Real.sqrt (r / M) - 1) /
          (Real.sqrt (r / M) * Real.sqrt (Real.sqrt (r / M) * (Real.sqrt (r / M) + 2)))) M
      fun_prop (disch := exact hden)
    have hg_val : g M = 1 / Real.sqrt 3 := by
      simp only [g, div_self hM.ne', Real.sqrt_one]
      norm_num
    rw [← hg_val]
    exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have h42 : (42 : ℝ) / 100 < 1 - 1 / Real.sqrt 3 := by
    have : 1 / Real.sqrt 3 < 58 / 100 := by
      rw [div_lt_div_iff₀ hs3_pos (by norm_num)]; nlinarith
    linarith
  have h43 : 1 - 1 / Real.sqrt 3 < 43 / 100 := by
    have : 57 / 100 < 1 / Real.sqrt 3 := by
      rw [div_lt_div_iff₀ (by norm_num) hs3_pos]; nlinarith
    linarith
  have h7x : 7 * (1 - 2 * Real.sqrt 2 / 3) < 1 - 1 / Real.sqrt 3 := by
    have hschw : 1 - 2 * Real.sqrt 2 / 3 < 6 / 100 := by nlinarith
    linarith
  exact ⟨hs3_pos, by positivity, hret_iff, hret_E, hret_L, hpro_M, hpro_pos,
    hpro_tendsto, h42, h43, h7x⟩

end KerrISCOAndEfficiency

section KerrPenroseProcess

def kerrZamoNormal (M a : ℝ) (x : Coord4) : Coord4 :=
  let g33 := kerrMetric M a x 3 3
  let Δ := kerrDelta M a (x 1)
  ![Real.sqrt (g33 / Δ), 0, 0, Real.sqrt (g33 / Δ) * kerrFrameDragOmega M a x]

def kerrZamoEPhi (M a : ℝ) (x : Coord4) : Coord4 :=
  ![0, 0, 0, (Real.sqrt (kerrMetric M a x 3 3))⁻¹]

def IsFutureCausalAt (M a : ℝ) (x u : Coord4) : Prop :=
  quadForm (kerrMetric M a x) u ≤ 0 ∧
    0 < -bilinearForm (kerrMetric M a x) u (kerrZamoNormal M a x)

def IsFutureTimelikeAt (M a : ℝ) (x u : Coord4) : Prop :=
  quadForm (kerrMetric M a x) u < 0 ∧
    0 < -bilinearForm (kerrMetric M a x) u (kerrZamoNormal M a x)

private theorem eq_exterior_pos {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha : |a| ≤ M) (hrp : kerrRPlus M a < x 1) (hθ : x 2 = Real.pi / 2) :
    x ∈ kerrDomain M a ∧
    0 < x 1 ∧
    0 < kerrDelta M a (x 1) ∧
    0 < kerrMetric M a x 3 3 ∧
    kerrMetric M a x 0 0 * kerrMetric M a x 3 3 - kerrMetric M a x 0 3 ^ 2 =
      -kerrDelta M a (x 1) := by
  have hrp_ge : M ≤ kerrRPlus M a := by
    unfold kerrRPlus; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hr_pos : 0 < x 1 := lt_of_lt_of_le hM (le_trans hrp_ge hrp.le)
  have hΔ_pos : 0 < kerrDelta M a (x 1) := kerrDelta_pos_of_gt_rPlus ha hrp
  have hx : x ∈ kerrDomain M a := by
    refine ⟨?_, hΔ_pos.ne', ?_⟩
    · rw [eq_kerrSigma hθ]; exact sq_pos_of_pos hr_pos
    · rw [hθ, Real.sin_pi_div_two]; norm_num
  obtain ⟨h00, h03, _, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr_pos.ne'
  have hg33_pos : 0 < kerrMetric M a x 3 3 := by
    rw [h33]
    have h1 : 0 ≤ a ^ 2 := sq_nonneg a
    have h2 : 0 ≤ 2 * M * a ^ 2 / x 1 := by positivity
    nlinarith
  have hdet : kerrMetric M a x 0 0 * kerrMetric M a x 3 3 - kerrMetric M a x 0 3 ^ 2 =
      -kerrDelta M a (x 1) := by
    rw [h00, h03, h33]
    field_simp [hr_pos.ne']
    unfold kerrDelta; ring
  exact ⟨hx, hr_pos, hΔ_pos, hg33_pos, hdet⟩

theorem kerrZamoNormal_properties {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha : |a| ≤ M) (hrp : kerrRPlus M a < x 1) (hθ : x 2 = Real.pi / 2) :
    x ∈ kerrDomain M a ∧
    0 < kerrDelta M a (x 1) ∧
    0 < kerrMetric M a x 3 3 ∧
    quadForm (kerrMetric M a x) (kerrZamoNormal M a x) = -1 ∧
    quadForm (kerrMetric M a x) (kerrZamoEPhi M a x) = 1 ∧
    bilinearForm (kerrMetric M a x) (kerrZamoNormal M a x) (kerrZamoEPhi M a x) = 0 ∧
    kerrKillingAngMom M a x (kerrZamoNormal M a x) = 0 ∧
    (∀ u : Coord4,
      -bilinearForm (kerrMetric M a x) u (kerrZamoNormal M a x) =
        Real.sqrt (kerrDelta M a (x 1) / kerrMetric M a x 3 3) * u 0) := by
  obtain ⟨hx, hr_pos, hΔ_pos, hg33_pos, hdet⟩ := eq_exterior_pos hM ha hrp hθ
  obtain ⟨z01, z02, z10, z12, z13, z20, z21, z23, z31, z32⟩ := eq_kerrMetric_offdiag_zero M a x
  have hsym : kerrMetric M a x 3 0 = kerrMetric M a x 0 3 := by
    have := congrFun (congrFun (kerrMetric_symm M a x) 0) 3
    simpa [Matrix.transpose_apply] using this
  set g00 := kerrMetric M a x 0 0
  set g03 := kerrMetric M a x 0 3
  set g33 := kerrMetric M a x 3 3
  set Δ := kerrDelta M a (x 1)
  have hsq_r : Real.sqrt (g33 / Δ) ^ 2 = g33 / Δ := Real.sq_sqrt (div_pos hg33_pos hΔ_pos).le
  have hsq_g33 : Real.sqrt g33 ^ 2 = g33 := Real.sq_sqrt hg33_pos.le
  have hqn : quadForm (kerrMetric M a x) (kerrZamoNormal M a x) = -1 := by
    unfold quadForm kerrZamoNormal kerrFrameDragOmega
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      z10, z13, z20, z23, hsym, mul_zero, zero_mul, add_zero]
    have h1 : Real.sqrt (g33 / Δ) * g00 * Real.sqrt (g33 / Δ) +
        Real.sqrt (g33 / Δ) * g03 * (Real.sqrt (g33 / Δ) * -(g03 / g33)) +
        (Real.sqrt (g33 / Δ) * -(g03 / g33) * g03 * Real.sqrt (g33 / Δ) +
          Real.sqrt (g33 / Δ) * -(g03 / g33) * g33 * (Real.sqrt (g33 / Δ) * -(g03 / g33))) =
        Real.sqrt (g33 / Δ) ^ 2 * ((g00 * g33 - g03 ^ 2) / g33) := by
      field_simp [hg33_pos.ne']; ring
    rw [h1, hsq_r, hdet]
    field_simp [hg33_pos.ne', hΔ_pos.ne']
  have hqe : quadForm (kerrMetric M a x) (kerrZamoEPhi M a x) = 1 := by
    unfold quadForm kerrZamoEPhi
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      z13, z23, mul_zero, zero_mul, add_zero, zero_add]
    have h1 : (Real.sqrt g33)⁻¹ * g33 * (Real.sqrt g33)⁻¹ = g33 / Real.sqrt g33 ^ 2 := by
      field_simp [(Real.sqrt_pos.mpr hg33_pos).ne']
    rw [h1, hsq_g33, div_self hg33_pos.ne']
  have horth : bilinearForm (kerrMetric M a x) (kerrZamoNormal M a x) (kerrZamoEPhi M a x) = 0 := by
    unfold bilinearForm kerrZamoNormal kerrZamoEPhi kerrFrameDragOmega
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      z13, z23, mul_zero, zero_mul, add_zero, zero_add]
    change Real.sqrt (g33 / Δ) * g03 * (Real.sqrt g33)⁻¹ +
      Real.sqrt (g33 / Δ) * -(g03 / g33) * g33 * (Real.sqrt g33)⁻¹ = 0
    field_simp [hg33_pos.ne', (Real.sqrt_pos.mpr hg33_pos).ne']; ring
  have hLn : kerrKillingAngMom M a x (kerrZamoNormal M a x) = 0 := by
    unfold kerrKillingAngMom kerrZamoNormal kerrFrameDragOmega
    simp only [Matrix.cons_val_zero, Matrix.cons_val, hsym]
    change g03 * Real.sqrt (g33 / Δ) + g33 * (Real.sqrt (g33 / Δ) * -(g03 / g33)) = 0
    field_simp [hg33_pos.ne']; ring
  have hproj : ∀ u : Coord4,
      -bilinearForm (kerrMetric M a x) u (kerrZamoNormal M a x) =
        Real.sqrt (Δ / g33) * u 0 := by
    intro u
    unfold bilinearForm kerrZamoNormal kerrFrameDragOmega
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      z10, z13, z20, z23, hsym, mul_zero, zero_mul, add_zero]
    have h1 : -(u 0 * g00 * Real.sqrt (g33 / Δ) +
        u 0 * g03 * (Real.sqrt (g33 / Δ) * -(g03 / g33)) +
        (u 3 * g03 * Real.sqrt (g33 / Δ) +
          u 3 * g33 * (Real.sqrt (g33 / Δ) * -(g03 / g33)))) =
        Real.sqrt (g33 / Δ) * (-(g00 * g33 - g03 ^ 2) / g33) * u 0 := by
      field_simp [hg33_pos.ne']; ring
    rw [h1, hdet, neg_neg]
    have h2 : Real.sqrt (g33 / Δ) * (Δ / g33) = Real.sqrt (Δ / g33) := by
      rw [Real.sqrt_div hg33_pos.le, Real.sqrt_div hΔ_pos.le]
      have hsΔ := Real.sqrt_pos.mpr hΔ_pos
      have hsg := Real.sqrt_pos.mpr hg33_pos
      field_simp [hsΔ.ne', hsg.ne']
      rw [Real.sq_sqrt hΔ_pos.le, Real.sq_sqrt hg33_pos.le]; ring
    rw [h2]
  exact ⟨hx, hΔ_pos, hg33_pos, hqn, hqe, horth, hLn, hproj⟩

theorem outside_ergosphere_killing_energy_pos {M a : ℝ} {x u : Coord4}
    (hM : 0 < M) (ha : |a| ≤ M) (hr : 2 * M < x 1) (hθ : x 2 = Real.pi / 2)
    (hfc : IsFutureCausalAt M a x u) :
    0 < kerrKillingEnergy M a x u := by
  have hrp_le_2M : kerrRPlus M a ≤ 2 * M := by
    unfold kerrRPlus
    have ha2 : a ^ 2 ≤ M ^ 2 := by
      have : |a| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg a]
      rwa [sq_abs] at this
    have : Real.sqrt (M ^ 2 - a ^ 2) ≤ M := by
      rw [Real.sqrt_le_left hM.le]; nlinarith
    linarith
  have hrp : kerrRPlus M a < x 1 := lt_of_le_of_lt hrp_le_2M hr
  obtain ⟨_, hr_pos, hΔ_pos, hg33_pos, hdet⟩ := eq_exterior_pos hM ha hrp hθ
  obtain ⟨_, _, _, _, _, _, _, hproj⟩ := kerrZamoNormal_properties hM ha hrp hθ
  have hu0_pos : 0 < u 0 := by
    have hpos := hfc.2
    rw [hproj u] at hpos
    exact pos_of_mul_pos_right hpos (Real.sqrt_pos.mpr (div_pos hΔ_pos hg33_pos)).le
  obtain ⟨h00, h03, h30, h11, h22, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr_pos.ne'
  obtain ⟨z01, z02, z10, z12, z13, z20, z21, z23, z31, z32⟩ := eq_kerrMetric_offdiag_zero M a x
  have hg00_neg : kerrMetric M a x 0 0 < 0 := by
    rw [h00]
    have : 2 * M / x 1 < 1 := (div_lt_one hr_pos).mpr hr
    linarith
  set g00 := kerrMetric M a x 0 0
  set g03 := kerrMetric M a x 0 3
  set g33 := kerrMetric M a x 3 3
  set Δ := kerrDelta M a (x 1)
  have hsym : kerrMetric M a x 3 0 = g03 := by rw [h30, h03]
  have hq_exp : quadForm (kerrMetric M a x) u =
      g00 * u 0 ^ 2 + 2 * g03 * u 0 * u 3 + g33 * u 3 ^ 2 +
        (x 1 ^ 2 / Δ) * u 1 ^ 2 + x 1 ^ 2 * u 2 ^ 2 := by
    unfold quadForm
    simp only [Fin.sum_univ_four, z01, z02, z10, z12, z13, z20, z21, z23, z31, z32,
      h11, h22, hsym, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have h2D_le : g00 * u 0 ^ 2 + 2 * g03 * u 0 * u 3 + g33 * u 3 ^ 2 ≤ 0 := by
    have hsp1 : 0 ≤ (x 1 ^ 2 / Δ) * u 1 ^ 2 := by positivity
    have hsp2 : 0 ≤ x 1 ^ 2 * u 2 ^ 2 := by positivity
    linarith [hfc.1]
  set E := kerrKillingEnergy M a x u
  set L := kerrKillingAngMom M a x u
  have hE_def : E = -(g00 * u 0 + g03 * u 3) := rfl
  have hL_def : L = g03 * u 0 + g33 * u 3 := by unfold L kerrKillingAngMom; rw [hsym]
  have hL2_le : L ^ 2 ≤ Δ * u 0 ^ 2 := by
    have hid : L ^ 2 - Δ * u 0 ^ 2 =
        g33 * (g00 * u 0 ^ 2 + 2 * g03 * u 0 * u 3 + g33 * u 3 ^ 2) := by
      rw [hL_def]; linear_combination -u 0 ^ 2 * hdet
    have : g33 * (g00 * u 0 ^ 2 + 2 * g03 * u 0 * u 3 + g33 * u 3 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hg33_pos.le h2D_le
    linarith
  have hg33E : g33 * E = Δ * u 0 - g03 * L := by
    rw [hE_def, hL_def]; linear_combination -u 0 * hdet
  have hg03sq_lt : g03 ^ 2 < Δ := by nlinarith
  have hprod_lt : (g03 * L) ^ 2 < (Δ * u 0) ^ 2 := by
    have h1 : g03 ^ 2 * L ^ 2 ≤ g03 ^ 2 * (Δ * u 0 ^ 2) :=
      mul_le_mul_of_nonneg_left hL2_le (sq_nonneg g03)
    have h2 : g03 ^ 2 * (Δ * u 0 ^ 2) < Δ * (Δ * u 0 ^ 2) :=
      mul_lt_mul_of_pos_right hg03sq_lt (mul_pos hΔ_pos (sq_pos_of_pos hu0_pos))
    nlinarith
  have hg33E_pos : 0 < g33 * E := by
    have hΔu : 0 < Δ * u 0 := mul_pos hΔ_pos hu0_pos
    nlinarith
  exact pos_of_mul_pos_right hg33E_pos hg33_pos.le

private theorem linear_comb_zamo_eval {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha : |a| ≤ M) (hrp : kerrRPlus M a < x 1) (hθ : x 2 = Real.pi / 2)
    (α β : ℝ) :
    let u := α • kerrZamoNormal M a x + β • kerrZamoEPhi M a x
    0 < kerrDelta M a (x 1) ∧ 0 < kerrMetric M a x 3 3 ∧
    0 < Real.sqrt (kerrMetric M a x 3 3) ∧
    quadForm (kerrMetric M a x) u = -α ^ 2 + β ^ 2 ∧
    -bilinearForm (kerrMetric M a x) u (kerrZamoNormal M a x) = α ∧
    kerrKillingEnergy M a x u =
      (α * Real.sqrt (kerrDelta M a (x 1)) + β * (-kerrMetric M a x 0 3)) /
        Real.sqrt (kerrMetric M a x 3 3) ∧
    kerrKillingAngMom M a x u = β * Real.sqrt (kerrMetric M a x 3 3) := by
  obtain ⟨_, hr_pos, hΔ_pos, hg33_pos, hdet⟩ := eq_exterior_pos hM ha hrp hθ
  obtain ⟨_, _, _, hqn, hqe, horth, hLn, hproj⟩ := kerrZamoNormal_properties hM ha hrp hθ
  have hsym : kerrMetric M a x 3 0 = kerrMetric M a x 0 3 := by
    have := congrFun (congrFun (kerrMetric_symm M a x) 0) 3
    simpa [Matrix.transpose_apply] using this
  have hbil_symm : ∀ w₁ w₂ : Coord4,
      bilinearForm (kerrMetric M a x) w₁ w₂ = bilinearForm (kerrMetric M a x) w₂ w₁ := by
    intro w₁ w₂
    unfold bilinearForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs := congrFun (congrFun (kerrMetric_symm M a x) j) i
    simp only [Matrix.transpose_apply] at hs
    rw [hs]; ring
  dsimp only
  set n := kerrZamoNormal M a x
  set e := kerrZamoEPhi M a x
  set u := α • n + β • e
  have hq : quadForm (kerrMetric M a x) u = -α ^ 2 + β ^ 2 := by
    have hexp : quadForm (kerrMetric M a x) u =
        α ^ 2 * quadForm (kerrMetric M a x) n +
        2 * α * β * bilinearForm (kerrMetric M a x) n e +
        β ^ 2 * quadForm (kerrMetric M a x) e := by
      unfold quadForm bilinearForm
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∀ i j : Fin 4,
          (α * n i + β * e i) * kerrMetric M a x i j * (α * n j + β * e j) =
          α ^ 2 * (n i * kerrMetric M a x i j * n j) +
          α * β * (n i * kerrMetric M a x i j * e j) +
          α * β * (e i * kerrMetric M a x i j * n j) +
          β ^ 2 * (e i * kerrMetric M a x i j * e j) := fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hne : ∑ i : Fin 4, ∑ j : Fin 4, e i * kerrMetric M a x i j * n j =
          ∑ i : Fin 4, ∑ j : Fin 4, n i * kerrMetric M a x i j * e j := hbil_symm e n
      rw [hne]; ring
    rw [hexp, hqn, hqe, horth]; ring
  have hfut : -bilinearForm (kerrMetric M a x) u n = α := by
    rw [hproj u]
    have hu0 : u 0 = α * Real.sqrt (kerrMetric M a x 3 3 / kerrDelta M a (x 1)) := by
      simp [u, n, e, kerrZamoNormal, kerrZamoEPhi]
    rw [hu0, Real.sqrt_div hΔ_pos.le, Real.sqrt_div hg33_pos.le]
    have hsΔ := (Real.sqrt_pos.mpr hΔ_pos).ne'
    have hsg := (Real.sqrt_pos.mpr hg33_pos).ne'
    field_simp [hsΔ, hsg]
  have hEn : kerrKillingEnergy M a x n =
      Real.sqrt (kerrDelta M a (x 1)) / Real.sqrt (kerrMetric M a x 3 3) := by
    unfold kerrKillingEnergy
    simp only [n, kerrZamoNormal, kerrFrameDragOmega, Matrix.cons_val_zero, Matrix.cons_val]
    have h1 : -(kerrMetric M a x 0 0 * Real.sqrt (kerrMetric M a x 3 3 / kerrDelta M a (x 1)) +
        kerrMetric M a x 0 3 *
          (Real.sqrt (kerrMetric M a x 3 3 / kerrDelta M a (x 1)) *
            -(kerrMetric M a x 0 3 / kerrMetric M a x 3 3))) =
        Real.sqrt (kerrMetric M a x 3 3 / kerrDelta M a (x 1)) *
          (-(kerrMetric M a x 0 0 * kerrMetric M a x 3 3 - kerrMetric M a x 0 3 ^ 2) /
            kerrMetric M a x 3 3) := by
      field_simp [hg33_pos.ne']; ring
    rw [h1, hdet, neg_neg, Real.sqrt_div hg33_pos.le]
    have hsΔ := Real.sqrt_pos.mpr hΔ_pos
    have hsg := Real.sqrt_pos.mpr hg33_pos
    field_simp [hsΔ.ne', hsg.ne']
    rw [Real.sq_sqrt hΔ_pos.le, Real.sq_sqrt hg33_pos.le]; ring
  have hEe : kerrKillingEnergy M a x e =
      -kerrMetric M a x 0 3 / Real.sqrt (kerrMetric M a x 3 3) := by
    unfold kerrKillingEnergy
    simp only [e, kerrZamoEPhi, Matrix.cons_val_zero, Matrix.cons_val,
      mul_zero, zero_add]
    rw [div_eq_mul_inv]; ring
  have hEu : kerrKillingEnergy M a x u =
      (α * Real.sqrt (kerrDelta M a (x 1)) + β * (-kerrMetric M a x 0 3)) /
        Real.sqrt (kerrMetric M a x 3 3) := by
    have hlin : kerrKillingEnergy M a x u =
        α * kerrKillingEnergy M a x n + β * kerrKillingEnergy M a x e := by
      unfold kerrKillingEnergy
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin, hEn, hEe]
    have hsg := (Real.sqrt_pos.mpr hg33_pos).ne'
    field_simp [hsg]
  have hLe : kerrKillingAngMom M a x e = Real.sqrt (kerrMetric M a x 3 3) := by
    unfold kerrKillingAngMom
    simp only [e, kerrZamoEPhi, Matrix.cons_val_zero, Matrix.cons_val,
      mul_zero, zero_add]
    have hsg := Real.sqrt_pos.mpr hg33_pos
    have hsq := Real.sq_sqrt hg33_pos.le
    field_simp [hsg.ne']
    linarith
  have hLu : kerrKillingAngMom M a x u = β * Real.sqrt (kerrMetric M a x 3 3) := by
    have hlin : kerrKillingAngMom M a x u =
        α * kerrKillingAngMom M a x n + β * kerrKillingAngMom M a x e := by
      unfold kerrKillingAngMom
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin, hLn, hLe]; ring
  exact ⟨hΔ_pos, hg33_pos, Real.sqrt_pos.mpr hg33_pos, hq, hfut, hEu, hLu⟩

theorem penrose_zamo_and_spindown_bound {M a : ℝ} {x p : Coord4}
    (hM : 0 < M) (ha0 : 0 < a) (haM : a ≤ M)
    (hrp : kerrRPlus M a < x 1) (hθ : x 2 = Real.pi / 2)
    (hfc : IsFutureCausalAt M a x p) :
    0 < kerrFrameDragOmega M a x ∧
    kerrFrameDragOmega M a x < kerrOmegaH M a ∧
    0 < kerrKillingEnergy M a x p - kerrFrameDragOmega M a x * kerrKillingAngMom M a x p ∧
    (kerrKillingEnergy M a x p ≤ 0 →
      kerrKillingAngMom M a x p < 0 ∧
      0 < kerrKillingEnergy M a x p - kerrOmegaH M a * kerrKillingAngMom M a x p) := by
  have habs : |a| ≤ M := by rw [abs_of_pos ha0]; exact haM
  obtain ⟨_, hr_pos, hΔ_pos, hg33_pos, hdet⟩ := eq_exterior_pos hM habs hrp hθ
  obtain ⟨_, _, _, _, _, _, _, hproj⟩ := kerrZamoNormal_properties hM habs hrp hθ
  obtain ⟨h00, h03, h30, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr_pos.ne'
  have hω_eq : kerrFrameDragOmega M a x =
      2 * M * a / (x 1 ^ 3 + a ^ 2 * x 1 + 2 * M * a ^ 2) := by
    unfold kerrFrameDragOmega
    rw [h03, h33]
    have hden_pos : 0 < x 1 ^ 3 + a ^ 2 * x 1 + 2 * M * a ^ 2 := by positivity
    field_simp [hr_pos.ne', hden_pos.ne']
  have hω_pos : 0 < kerrFrameDragOmega M a x := by
    rw [hω_eq]; positivity
  have hrp_pos : 0 < kerrRPlus M a := by
    unfold kerrRPlus; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hrp_Δ0 : kerrRPlus M a ^ 2 + a ^ 2 = 2 * M * kerrRPlus M a := by
    unfold kerrRPlus
    have hsq := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 by nlinarith)
    linear_combination hsq
  have hω_lt : kerrFrameDragOmega M a x < kerrOmegaH M a := by
    rw [hω_eq]
    unfold kerrOmegaH
    have hden1 : 0 < x 1 ^ 3 + a ^ 2 * x 1 + 2 * M * a ^ 2 := by positivity
    have hden2 : 0 < kerrRPlus M a ^ 2 + a ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have h4 : kerrRPlus M a ^ 3 + a ^ 2 * kerrRPlus M a + 2 * M * a ^ 2 =
        2 * M * (kerrRPlus M a ^ 2 + a ^ 2) := by
      linear_combination kerrRPlus M a * hrp_Δ0
    have hlt : kerrRPlus M a ^ 3 + a ^ 2 * kerrRPlus M a + 2 * M * a ^ 2 <
        x 1 ^ 3 + a ^ 2 * x 1 + 2 * M * a ^ 2 := by
      have h1 : kerrRPlus M a ^ 3 < x 1 ^ 3 := pow_lt_pow_left₀ hrp hrp_pos.le (by norm_num)
      nlinarith [sq_nonneg a]
    nlinarith
  have hEp_pos : 0 < kerrKillingEnergy M a x p -
      kerrFrameDragOmega M a x * kerrKillingAngMom M a x p := by
    have hpos := hfc.2
    rw [hproj p] at hpos
    have hp0_pos : 0 < p 0 :=
      pos_of_mul_pos_right hpos (Real.sqrt_pos.mpr (div_pos hΔ_pos hg33_pos)).le
    have hid : kerrKillingEnergy M a x p -
        kerrFrameDragOmega M a x * kerrKillingAngMom M a x p =
        kerrDelta M a (x 1) / kerrMetric M a x 3 3 * p 0 := by
      have hsym : kerrMetric M a x 3 0 = kerrMetric M a x 0 3 := by rw [h30, h03]
      unfold kerrKillingEnergy kerrKillingAngMom kerrFrameDragOmega
      rw [hsym]
      field_simp [hg33_pos.ne']
      linear_combination -p 0 * hdet
    rw [hid]
    exact mul_pos (div_pos hΔ_pos hg33_pos) hp0_pos
  refine ⟨hω_pos, hω_lt, hEp_pos, fun hE_le => ?_⟩
  have hL_neg : kerrKillingAngMom M a x p < 0 := by nlinarith
  have hPH_pos : 0 < kerrKillingEnergy M a x p - kerrOmegaH M a * kerrKillingAngMom M a x p := by
    nlinarith
  exact ⟨hL_neg, hPH_pos⟩

theorem inside_ergosphere_negative_energy_timelike_exists {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha0 : 0 < a) (haM : a < M)
    (hrp : kerrRPlus M a < x 1) (herg : x 1 < 2 * M) (hθ : x 2 = Real.pi / 2) :
    ∃ u : Coord4,
      quadForm (kerrMetric M a x) u = -1 ∧
      IsFutureTimelikeAt M a x u ∧
      kerrKillingEnergy M a x u < 0 ∧
      kerrKillingAngMom M a x u < 0 := by
  have habs : |a| ≤ M := by rw [abs_of_pos ha0]; exact haM.le
  obtain ⟨_, hr_pos, hΔ_pos, hg33_pos, hdet⟩ := eq_exterior_pos hM habs hrp hθ
  obtain ⟨h00, h03, _, _, _, _⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr_pos.ne'
  set g00 := kerrMetric M a x 0 0
  set g03 := kerrMetric M a x 0 3
  set g33 := kerrMetric M a x 3 3
  set Δ := kerrDelta M a (x 1)
  have hg00_pos : 0 < g00 := by
    simp only [g00, h00]
    have : 1 < 2 * M / x 1 := (one_lt_div hr_pos).mpr herg
    linarith
  have hng03_pos : 0 < -g03 := by
    simp only [g03, h03, neg_neg]; positivity
  have hg03sq_eq : g03 ^ 2 = Δ + g00 * g33 := by linarith
  have hγ2_gt1 : 1 < 2 * g03 ^ 2 / (g00 * g33) := by
    rw [one_lt_div (mul_pos hg00_pos hg33_pos)]; nlinarith
  set γ := Real.sqrt (2 * g03 ^ 2 / (g00 * g33))
  set β := Real.sqrt (γ ^ 2 - 1)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by linarith)
  have hγ_sq : γ ^ 2 = 2 * g03 ^ 2 / (g00 * g33) := Real.sq_sqrt (by linarith)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by linarith)
  have hβ_sq : β ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt (by linarith)
  refine ⟨γ • kerrZamoNormal M a x + (-β) • kerrZamoEPhi M a x, ?_⟩
  obtain ⟨_, _, _, hq, hfut, hE, hL⟩ := linear_comb_zamo_eval hM habs hrp hθ γ (-β)
  have hq1 : quadForm (kerrMetric M a x) (γ • kerrZamoNormal M a x + (-β) • kerrZamoEPhi M a x) =
      -1 := by rw [hq]; linarith
  have hE_neg : kerrKillingEnergy M a x (γ • kerrZamoNormal M a x + (-β) • kerrZamoEPhi M a x) <
      0 := by
    rw [hE]
    refine div_neg_of_neg_of_pos ?_ (Real.sqrt_pos.mpr hg33_pos)
    have hsq_lt : (γ * Real.sqrt Δ) ^ 2 < (β * (-g03)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hΔ_pos.le, hβ_sq]
      have hmul : γ ^ 2 * (g00 * g33) = 2 * g03 ^ 2 := by
        rw [hγ_sq]; field_simp [(mul_pos hg00_pos hg33_pos).ne']
      have hg03_pos2 : 0 < g03 ^ 2 := sq_pos_of_neg (by linarith)
      have hsub : (γ ^ 2 - 1) * (-g03) ^ 2 - γ ^ 2 * Δ = g03 ^ 2 := by
        linear_combination hmul + γ ^ 2 * hg03sq_eq
      linarith
    have h1 : 0 < γ * Real.sqrt Δ := mul_pos hγ_pos (Real.sqrt_pos.mpr hΔ_pos)
    have h2 : 0 < β * (-g03) := mul_pos hβ_pos hng03_pos
    nlinarith only [hsq_lt, h1, h2]
  have hL_neg : kerrKillingAngMom M a x (γ • kerrZamoNormal M a x + (-β) • kerrZamoEPhi M a x) <
      0 := by
    rw [hL]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hβ_pos) (Real.sqrt_pos.mpr hg33_pos)
  exact ⟨hq1, ⟨by linarith, by rw [hfut]; exact hγ_pos⟩, hE_neg, hL_neg⟩

theorem penrose_process_energy_extraction {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha0 : 0 < a) (haM : a < M)
    (hrp : kerrRPlus M a < x 1) (herg : x 1 < 2 * M) (hθ : x 2 = Real.pi / 2) :
    ∃ (p_in p_neg p_out : Coord4) (m_in m_neg m_out : ℝ),
      0 < m_in ∧ 0 < m_neg ∧ 0 < m_out ∧
      p_in = p_neg + p_out ∧
      quadForm (kerrMetric M a x) p_in = -(m_in ^ 2) ∧ IsFutureTimelikeAt M a x p_in ∧
      quadForm (kerrMetric M a x) p_neg = -(m_neg ^ 2) ∧ IsFutureTimelikeAt M a x p_neg ∧
      quadForm (kerrMetric M a x) p_out = -(m_out ^ 2) ∧ IsFutureTimelikeAt M a x p_out ∧
      m_neg + m_out < m_in ∧
      kerrKillingEnergy M a x p_neg < 0 ∧
      kerrKillingAngMom M a x p_neg < 0 ∧
      kerrKillingEnergy M a x p_in < kerrKillingEnergy M a x p_out ∧
      m_out < kerrKillingEnergy M a x p_out ∧
      0 < kerrKillingEnergy M a x p_neg - kerrOmegaH M a * kerrKillingAngMom M a x p_neg := by
  have habs : |a| ≤ M := by rw [abs_of_pos ha0]; exact haM.le
  obtain ⟨_, hr_pos, hΔ_pos, hg33_pos, hdet⟩ := eq_exterior_pos hM habs hrp hθ
  obtain ⟨h00, h03, _, _, _, _⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr_pos.ne'
  set g00 := kerrMetric M a x 0 0
  set g03 := kerrMetric M a x 0 3
  set g33 := kerrMetric M a x 3 3
  set Δ := kerrDelta M a (x 1)
  have hg00_pos : 0 < g00 := by
    simp only [g00, h00]
    have : 1 < 2 * M / x 1 := (one_lt_div hr_pos).mpr herg
    linarith
  have hng03_pos : 0 < -g03 := by
    simp only [g03, h03, neg_neg]; positivity
  have hg03sq_pos : 0 < g03 ^ 2 := sq_pos_of_neg (by linarith)
  have hg03sq_eq : g03 ^ 2 = Δ + g00 * g33 := by linarith
  have hterm1 : 2 < 2 * g03 ^ 2 / (g00 * g33) := by
    rw [lt_div_iff₀ (mul_pos hg00_pos hg33_pos)]; linarith
  have hterm2 : 0 < 2 * g33 / g03 ^ 2 := div_pos (by linarith) hg03sq_pos
  set γ := Real.sqrt (2 * g03 ^ 2 / (g00 * g33) + 2 * g33 / g03 ^ 2)
  set β := Real.sqrt (γ ^ 2 - 1)
  have hγ_sq : γ ^ 2 = 2 * g03 ^ 2 / (g00 * g33) + 2 * g33 / g03 ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hγ_gt1 : 1 < γ := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
  have hβ_sq : β ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  set n := kerrZamoNormal M a x
  set e := kerrZamoEPhi M a x
  set p_neg := γ • n + (-β) • e
  set p_out := γ • n + β • e
  set p_in := (2 * γ) • n + (0 : ℝ) • e
  have hcons_p : p_in = p_neg + p_out := by
    ext i; simp only [p_in, p_neg, p_out, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨_, _, _, hq_neg, hfut_neg, hE_neg_eq, _⟩ :=
    linear_comb_zamo_eval hM habs hrp hθ γ (-β)
  obtain ⟨_, _, _, hq_out, hfut_out, hE_out_eq, _⟩ :=
    linear_comb_zamo_eval hM habs hrp hθ γ β
  obtain ⟨_, _, _, hq_in, hfut_in, _, _⟩ :=
    linear_comb_zamo_eval hM habs hrp hθ (2 * γ) 0
  have hq_neg' : quadForm (kerrMetric M a x) p_neg = -(1 ^ 2) := by rw [hq_neg]; linarith
  have hq_out' : quadForm (kerrMetric M a x) p_out = -(1 ^ 2) := by rw [hq_out]; linarith
  have hq_in' : quadForm (kerrMetric M a x) p_in = -((2 * γ) ^ 2) := by rw [hq_in]; ring
  have hft_in : IsFutureTimelikeAt M a x p_in :=
    ⟨by rw [hq_in']; nlinarith, by rw [hfut_in]; linarith⟩
  have hft_neg : IsFutureTimelikeAt M a x p_neg :=
    ⟨by rw [hq_neg']; linarith, by rw [hfut_neg]; exact hγ_pos⟩
  have hft_out : IsFutureTimelikeAt M a x p_out :=
    ⟨by rw [hq_out']; linarith, by rw [hfut_out]; exact hγ_pos⟩
  have hE_neg : kerrKillingEnergy M a x p_neg < 0 := by
    rw [hE_neg_eq]
    refine div_neg_of_neg_of_pos ?_ (Real.sqrt_pos.mpr hg33_pos)
    have hsq_lt : (γ * Real.sqrt Δ) ^ 2 < (β * (-g03)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hΔ_pos.le, hβ_sq]
      have hmul : 2 * g03 ^ 2 < γ ^ 2 * (g00 * g33) := by
        rw [hγ_sq, add_mul]
        have h1 : 2 * g03 ^ 2 / (g00 * g33) * (g00 * g33) = 2 * g03 ^ 2 :=
          div_mul_cancel₀ _ (mul_pos hg00_pos hg33_pos).ne'
        have h2 : 0 < 2 * g33 / g03 ^ 2 * (g00 * g33) := by positivity
        linarith
      have hsub : (γ ^ 2 - 1) * (-g03) ^ 2 - γ ^ 2 * Δ =
          γ ^ 2 * (g00 * g33) - g03 ^ 2 := by
        linear_combination γ ^ 2 * hg03sq_eq
      linarith
    have h1 : 0 < γ * Real.sqrt Δ := mul_pos hγ_pos (Real.sqrt_pos.mpr hΔ_pos)
    have h2 : 0 < β * (-g03) := mul_pos hβ_pos hng03_pos
    nlinarith only [hsq_lt, h1, h2]
  have hE_sum : kerrKillingEnergy M a x p_in =
      kerrKillingEnergy M a x p_neg + kerrKillingEnergy M a x p_out := by
    rw [hcons_p]
    unfold kerrKillingEnergy
    simp only [Pi.add_apply]; ring
  have hE_extract : kerrKillingEnergy M a x p_in < kerrKillingEnergy M a x p_out := by linarith
  have hE_escape : 1 < kerrKillingEnergy M a x p_out := by
    rw [hE_out_eq, one_lt_div (Real.sqrt_pos.mpr hg33_pos)]
    have h1 : 0 < γ * Real.sqrt Δ := mul_pos hγ_pos (Real.sqrt_pos.mpr hΔ_pos)
    have h2 : Real.sqrt g33 < β * (-g03) := by
      have hsq : Real.sqrt g33 ^ 2 < (β * (-g03)) ^ 2 := by
        rw [Real.sq_sqrt hg33_pos.le, mul_pow, hβ_sq]
        have hβ2_gt : 2 * g33 / g03 ^ 2 < γ ^ 2 - 1 := by linarith
        have hmul := mul_lt_mul_of_pos_right hβ2_gt hg03sq_pos
        rw [div_mul_cancel₀ _ hg03sq_pos.ne'] at hmul
        have hneg : (-g03) ^ 2 = g03 ^ 2 := by ring
        rw [hneg]
        linarith
      have hpos : 0 < β * (-g03) := mul_pos hβ_pos hng03_pos
      nlinarith only [hsq, hpos, Real.sqrt_nonneg g33]
    linarith
  have hfc_neg : IsFutureCausalAt M a x p_neg := ⟨hft_neg.1.le, hft_neg.2⟩
  obtain ⟨_, _, _, hspin⟩ := penrose_zamo_and_spindown_bound hM ha0 haM.le hrp hθ hfc_neg
  obtain ⟨hL_neg, hPH_pos⟩ := hspin hE_neg.le
  exact ⟨p_in, p_neg, p_out, 2 * γ, 1, 1,
    by linarith, by norm_num, by norm_num,
    hcons_p, hq_in', hft_in, hq_neg', hft_neg, hq_out', hft_out,
    by linarith, hE_neg, hL_neg, hE_extract, hE_escape, hPH_pos⟩

theorem penrose_hawking_horizon_bound_for_infalling_geodesic {M a E L : ℝ}
    (hM : 0 < M) (ha0 : 0 < a) (haM : a ≤ M)
    {I : Set ℝ} {γ v : ℝ → Coord4}
    (heq : IsEquatorialKerrGeodesic M a I γ v)
    (hcons : ∀ s ∈ I,
      kerrKillingEnergy M a (γ s) (v s) = E ∧
      kerrKillingAngMom M a (γ s) (v s) = L)
    (hfwd : ∀ s ∈ I, kerrRPlus M a < γ s 1 ∧ IsFutureCausalAt M a (γ s) (v s))
    {sn : ℕ → ℝ} (hsn_mem : ∀ n, sn n ∈ I)
    (hsn_lim : Tendsto (fun n => γ (sn n) 1) atTop (𝓝 (kerrRPlus M a))) :
    0 < kerrOmegaH M a ∧
    0 ≤ E - kerrOmegaH M a * L ∧
    (E < 0 → L < 0 ∧ L ≤ E / kerrOmegaH M a) := by
  have hrp_pos : 0 < kerrRPlus M a := by
    unfold kerrRPlus; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hΩ_pos : 0 < kerrOmegaH M a := by
    unfold kerrOmegaH; positivity
  have hrp_Δ0 : kerrRPlus M a ^ 2 + a ^ 2 = 2 * M * kerrRPlus M a := by
    unfold kerrRPlus
    have hsq := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 by nlinarith)
    linear_combination hsq
  have hω_lim : Tendsto (fun n => kerrFrameDragOmega M a (γ (sn n)))
      atTop (𝓝 (kerrOmegaH M a)) := by
    let f : ℝ → ℝ := fun r => 2 * M * a / (r ^ 3 + a ^ 2 * r + 2 * M * a ^ 2)
    have hfeq : ∀ n, kerrFrameDragOmega M a (γ (sn n)) = f (γ (sn n) 1) := by
      intro n
      have hmem := hsn_mem n
      have hrp := (hfwd (sn n) hmem).1
      have hθ := heq.2 (sn n) hmem
      have hr_pos : 0 < γ (sn n) 1 := lt_trans hrp_pos hrp
      obtain ⟨_, h03, _, _, _, h33⟩ := eq_kerrMetric_vals (M := M) (a := a) hθ hr_pos.ne'
      unfold kerrFrameDragOmega
      rw [h03, h33]
      simp only [f]
      have hden_pos : 0 < γ (sn n) 1 ^ 3 + a ^ 2 * γ (sn n) 1 + 2 * M * a ^ 2 := by positivity
      field_simp [hr_pos.ne', hden_pos.ne']
    simp_rw [hfeq]
    have hden_rp : kerrRPlus M a ^ 3 + a ^ 2 * kerrRPlus M a + 2 * M * a ^ 2 ≠ 0 := by positivity
    have hf_cont : ContinuousAt f (kerrRPlus M a) := by
      change ContinuousAt (fun r => 2 * M * a / (r ^ 3 + a ^ 2 * r + 2 * M * a ^ 2)) _
      fun_prop (disch := exact hden_rp)
    have hf_val : f (kerrRPlus M a) = kerrOmegaH M a := by
      simp only [f]
      unfold kerrOmegaH
      have h4 : kerrRPlus M a ^ 3 + a ^ 2 * kerrRPlus M a + 2 * M * a ^ 2 =
          2 * M * (kerrRPlus M a ^ 2 + a ^ 2) := by
        linear_combination kerrRPlus M a * hrp_Δ0
      rw [h4]
      field_simp [hM.ne', (show kerrRPlus M a ^ 2 + a ^ 2 ≠ 0 by positivity)]
    rw [← hf_val]
    exact hf_cont.tendsto.comp hsn_lim
  have hval_lim : Tendsto (fun n => E - kerrFrameDragOmega M a (γ (sn n)) * L)
      atTop (𝓝 (E - kerrOmegaH M a * L)) :=
    tendsto_const_nhds.sub (hω_lim.mul tendsto_const_nhds)
  have hval_pos : ∀ n, 0 ≤ E - kerrFrameDragOmega M a (γ (sn n)) * L := by
    intro n
    have hmem := hsn_mem n
    obtain ⟨hE, hL⟩ := hcons (sn n) hmem
    obtain ⟨hrp, hfc⟩ := hfwd (sn n) hmem
    obtain ⟨_, _, hpos, _⟩ :=
      penrose_zamo_and_spindown_bound hM ha0 haM hrp (heq.2 (sn n) hmem) hfc
    rw [hE, hL] at hpos
    exact hpos.le
  have hge0 : 0 ≤ E - kerrOmegaH M a * L :=
    ge_of_tendsto' hval_lim hval_pos
  refine ⟨hΩ_pos, hge0, fun hE_neg => ?_⟩
  have hL_le : L ≤ E / kerrOmegaH M a := by
    rw [le_div_iff₀ hΩ_pos]; linarith
  have hL_neg : L < 0 := lt_of_le_of_lt hL_le (div_neg_of_neg_of_pos hE_neg hΩ_pos)
  exact ⟨hL_neg, hL_le⟩

theorem penrose_concrete_ergosphere_witness :
    let x : Coord4 := ![0, 9, Real.pi / 2, 0]
    kerrRPlus 5 4 = 8 ∧
    kerrOmegaH 5 4 = 1 / 20 ∧
    kerrDelta 5 4 9 = 7 ∧
    ∃ (p_in p_neg p_out : Coord4) (m_in m_neg m_out : ℝ),
      0 < m_in ∧ 0 < m_neg ∧ 0 < m_out ∧
      p_in = p_neg + p_out ∧
      quadForm (kerrMetric 5 4 x) p_in = -(m_in ^ 2) ∧ IsFutureTimelikeAt 5 4 x p_in ∧
      quadForm (kerrMetric 5 4 x) p_neg = -(m_neg ^ 2) ∧ IsFutureTimelikeAt 5 4 x p_neg ∧
      quadForm (kerrMetric 5 4 x) p_out = -(m_out ^ 2) ∧ IsFutureTimelikeAt 5 4 x p_out ∧
      m_neg + m_out < m_in ∧
      kerrKillingEnergy 5 4 x p_neg < 0 ∧
      kerrKillingAngMom 5 4 x p_neg < 0 ∧
      kerrKillingEnergy 5 4 x p_in < kerrKillingEnergy 5 4 x p_out ∧
      m_out < kerrKillingEnergy 5 4 x p_out ∧
      0 < kerrKillingEnergy 5 4 x p_neg - kerrOmegaH 5 4 * kerrKillingAngMom 5 4 x p_neg := by
  have hrp : kerrRPlus 5 4 = 8 := by
    unfold kerrRPlus
    have : Real.sqrt (5 ^ 2 - 4 ^ 2) = 3 := by
      rw [show (5 : ℝ) ^ 2 - 4 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; norm_num
  have hΩ : kerrOmegaH 5 4 = 1 / 20 := by
    unfold kerrOmegaH; rw [hrp]; norm_num
  have hΔ : kerrDelta 5 4 9 = 7 := by unfold kerrDelta; norm_num
  refine ⟨hrp, hΩ, hΔ, penrose_process_energy_extraction (M := 5) (a := 4)
    (x := ![0, 9, Real.pi / 2, 0]) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hrp]; norm_num) (by norm_num) rfl⟩

end KerrPenroseProcess

assert_no_sorry equatorial_kerr_killing_conservation
assert_no_sorry equatorial_kerr_velocities
assert_no_sorry equatorial_kerr_radial_equation
assert_no_sorry circular_equatorial_kerr_radial_conditions
assert_no_sorry circular_equatorial_kerr_geodesic_of_radial
assert_no_sorry circular_null_kerr_cubic
assert_no_sorry kerrPhotonRadius_roots_and_ordering
assert_no_sorry kerrPhotonRadius_schwarzschild_limit
assert_no_sorry kerrPhotonRadius_extremal_limits
assert_no_sorry kerr_photon_orbit_geodesics_exist
assert_no_sorry circular_timelike_kerr_characterization
assert_no_sorry circular_timelike_kerr_geodesic_exists
assert_no_sorry kerr_isco_existence_uniqueness_and_ordering
assert_no_sorry kerr_isco_schwarzschild_reduction
assert_no_sorry kerr_isco_extremal_limits_and_efficiency
assert_no_sorry kerrZamoNormal_properties
assert_no_sorry outside_ergosphere_killing_energy_pos
assert_no_sorry inside_ergosphere_negative_energy_timelike_exists
assert_no_sorry penrose_process_energy_extraction
assert_no_sorry penrose_zamo_and_spindown_bound
assert_no_sorry penrose_hawking_horizon_bound_for_infalling_geodesic
assert_no_sorry penrose_concrete_ergosphere_witness

assert_pure_kernel equatorial_kerr_killing_conservation
assert_pure_kernel equatorial_kerr_velocities
assert_pure_kernel equatorial_kerr_radial_equation
assert_pure_kernel circular_equatorial_kerr_radial_conditions
assert_pure_kernel circular_equatorial_kerr_geodesic_of_radial
assert_pure_kernel circular_null_kerr_cubic
assert_pure_kernel kerrPhotonRadius_roots_and_ordering
assert_pure_kernel kerrPhotonRadius_schwarzschild_limit
assert_pure_kernel kerrPhotonRadius_extremal_limits
assert_pure_kernel kerr_photon_orbit_geodesics_exist
assert_pure_kernel circular_timelike_kerr_characterization
assert_pure_kernel circular_timelike_kerr_geodesic_exists
assert_pure_kernel kerr_isco_existence_uniqueness_and_ordering
assert_pure_kernel kerr_isco_schwarzschild_reduction
assert_pure_kernel kerr_isco_extremal_limits_and_efficiency
assert_pure_kernel kerrZamoNormal_properties
assert_pure_kernel outside_ergosphere_killing_energy_pos
assert_pure_kernel inside_ergosphere_negative_energy_timelike_exists
assert_pure_kernel penrose_process_energy_extraction
assert_pure_kernel penrose_zamo_and_spindown_bound
assert_pure_kernel penrose_hawking_horizon_bound_for_infalling_geodesic
assert_pure_kernel penrose_concrete_ergosphere_witness

assert_statement_coupled equatorial_kerr_killing_conservation
  [kerrKillingEnergy, kerrKillingAngMom, kerrMetric, quadForm]
assert_statement_coupled equatorial_kerr_radial_equation
  [kerrRadialPoly, kerrRadialReduced, kerrRadialPolyDeriv]
assert_statement_coupled circular_null_kerr_cubic
  [kerrPhotonCubic, kerrRadialReducedDeriv2]
assert_statement_coupled kerrPhotonRadius_roots_and_ordering
  [kerrPhotonCubic, kerrPhotonRadiusPrograde, kerrPhotonRadiusRetrograde, kerrRPlus]
assert_statement_coupled circular_timelike_kerr_characterization
  [kerrCircDenom, kerrCircEnergy, kerrCircAngMom, kerrIscoPoly, kerrRadialReducedDeriv2]
assert_statement_coupled kerr_isco_existence_uniqueness_and_ordering
  [kerrIscoPoly, kerrCircDenom, kerrCircEnergy, kerrCircAngMom]
assert_statement_coupled kerr_isco_extremal_limits_and_efficiency
  [kerrIscoPoly, kerrCircEnergy, kerrCircAngMom, kerrCircDenom]
assert_statement_coupled outside_ergosphere_killing_energy_pos
  [IsFutureCausalAt, kerrKillingEnergy]
assert_statement_coupled inside_ergosphere_negative_energy_timelike_exists
  [IsFutureTimelikeAt, kerrKillingEnergy, kerrKillingAngMom, quadForm]
assert_statement_coupled penrose_process_energy_extraction
  [IsFutureTimelikeAt, kerrKillingEnergy, kerrKillingAngMom, kerrOmegaH]
assert_statement_coupled penrose_hawking_horizon_bound_for_infalling_geodesic
  [IsEquatorialKerrGeodesic, IsFutureCausalAt, kerrOmegaH, kerrRPlus]

end PhysProof.Physics.Gravity.KerrGeodesics
