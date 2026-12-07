import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import PhysProof.Physics.Classical.Symplectic.Integrators
import PhysProof.Util.AssertPureKernel

/-! Shadow Hamiltonian — Exact HO shadow invariant and 2nd/4th-order local truncation bounds. -/

namespace PhysProof.Symplectic

noncomputable def hoEnergy (ω : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 2) * (z.2 ^ 2 + (ω * z.1) ^ 2)

noncomputable def verletHO (ω h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  stormerVerlet h id (fun q => ω ^ 2 * q)

noncomputable def yoshida4HO (ω h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  yoshida4 h id (fun q => ω ^ 2 * q)

noncomputable def hoShadowHamiltonian (ω h : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 2) * (z.2 ^ 2 + ω ^ 2 * (1 - (h * ω) ^ 2 / 4) * z.1 ^ 2)

noncomputable def exactHOFlow (ω h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cos (ω * h) + (z.2 / ω) * Real.sin (ω * h),
   -ω * z.1 * Real.sin (ω * h) + z.2 * Real.cos (ω * h))

theorem verletHO_eq (ω h q p : ℝ) :
    verletHO ω h (q, p) =
      ((1 - (h * ω) ^ 2 / 2) * q + h * p,
       -h * ω ^ 2 * (1 - (h * ω) ^ 2 / 4) * q + (1 - (h * ω) ^ 2 / 2) * p) := by
  simp only [verletHO, stormerVerlet, Function.comp_apply, kickMap, driftMap, id_eq, smul_eq_mul]
  ext <;> ring

theorem verletHO_isSymplectic (ω h : ℝ) :
    IsSymplecticMap (verletHO ω h) := by
  have hV : HasSymmetricJacobian (fun q : ℝ => ω ^ 2 * q) := by
    simpa only [smul_eq_mul] using hasSymmetricJacobian_const_smul (Q := ℝ) (ω ^ 2)
  exact stormerVerlet_isSymplectic h hasSymmetricJacobian_id hV

theorem yoshida4HO_isSymplectic (ω h : ℝ) :
    IsSymplecticMap (yoshida4HO ω h) := by
  have hV : HasSymmetricJacobian (fun q : ℝ => ω ^ 2 * q) := by
    simpa only [smul_eq_mul] using hasSymmetricJacobian_const_smul (Q := ℝ) (ω ^ 2)
  exact yoshida4_isSymplectic h hasSymmetricJacobian_id hV

theorem hoEnergy_nonneg (ω : ℝ) (z : ℝ × ℝ) : 0 ≤ hoEnergy ω z := by
  unfold hoEnergy
  positivity

theorem verletHO_shadowHamiltonian_invariant (ω h : ℝ) (z : ℝ × ℝ) :
    hoShadowHamiltonian ω h (verletHO ω h z) = hoShadowHamiltonian ω h z := by
  rcases z with ⟨q, p⟩
  rw [verletHO_eq]
  simp only [hoShadowHamiltonian]
  ring

theorem verletHO_shadowHamiltonian_iterate (ω h : ℝ) :
    ∀ (k : ℕ) (z : ℝ × ℝ),
      hoShadowHamiltonian ω h ((verletHO ω h)^[k] z) = hoShadowHamiltonian ω h z
  | 0, _ => rfl
  | k + 1, z => by
      rw [Function.iterate_succ_apply', verletHO_shadowHamiltonian_invariant,
        verletHO_shadowHamiltonian_iterate ω h k z]

theorem hoShadowHamiltonian_bounds (ω h : ℝ) (z : ℝ × ℝ) :
    (1 - (h * ω) ^ 2 / 4) * hoEnergy ω z ≤ hoShadowHamiltonian ω h z ∧
      hoShadowHamiltonian ω h z ≤ hoEnergy ω z := by
  rcases z with ⟨q, p⟩
  simp only [hoShadowHamiltonian, hoEnergy]
  constructor
  · have hnn : 0 ≤ (h * ω) ^ 2 / 4 * ((1 / 2) * p ^ 2) := by positivity
    nlinarith
  · have hnn : 0 ≤ (1 / 2) * (ω ^ 2 * ((h * ω) ^ 2 / 4) * q ^ 2) := by positivity
    nlinarith

theorem verletHO_energy_bounded_all_time (ω h : ℝ) (hstab : |h * ω| < 2)
    (k : ℕ) (z : ℝ × ℝ) :
    |hoEnergy ω ((verletHO ω h)^[k] z) - hoEnergy ω z| ≤
      ((h * ω) ^ 2 / (4 - (h * ω) ^ 2)) * hoEnergy ω z := by
  set δ : ℝ := (h * ω) ^ 2 / 4 with hδ_def
  have hsq_lt : (h * ω) ^ 2 < 4 := by
    nlinarith [sq_abs (h * ω), abs_nonneg (h * ω)]
  have hden_pos : 0 < 4 - (h * ω) ^ 2 := by linarith
  have h1mδ_pos : 0 < 1 - δ := by rw [hδ_def]; linarith
  have hδ_nn : 0 ≤ δ := by rw [hδ_def]; positivity
  set zk := (verletHO ω h)^[k] z
  have hinv : hoShadowHamiltonian ω h zk = hoShadowHamiltonian ω h z :=
    verletHO_shadowHamiltonian_iterate ω h k z
  obtain ⟨hlo_k, hhi_k⟩ := hoShadowHamiltonian_bounds ω h zk
  obtain ⟨hlo_0, hhi_0⟩ := hoShadowHamiltonian_bounds ω h z
  rw [← hδ_def] at hlo_k hlo_0
  have hE0_nn : 0 ≤ hoEnergy ω z := hoEnergy_nonneg ω z
  have hratio_eq : δ / (1 - δ) = (h * ω) ^ 2 / (4 - (h * ω) ^ 2) := by
    rw [hδ_def]
    field_simp [hden_pos.ne']
  rw [← hratio_eq, abs_le]
  constructor
  · have hge : (1 - δ) * hoEnergy ω z ≤ hoEnergy ω zk := by linarith
    have hδ_le : δ ≤ δ / (1 - δ) := by
      rw [le_div_iff₀ h1mδ_pos]
      nlinarith
    have hmul : δ * hoEnergy ω z ≤ (δ / (1 - δ)) * hoEnergy ω z :=
      mul_le_mul_of_nonneg_right hδ_le hE0_nn
    linarith
  · have hle : (1 - δ) * hoEnergy ω zk ≤ hoEnergy ω z := by linarith
    have hdiv : hoEnergy ω zk ≤ hoEnergy ω z / (1 - δ) :=
      (le_div_iff₀ h1mδ_pos).mpr (by linarith)
    have hsub : hoEnergy ω z / (1 - δ) - hoEnergy ω z = (δ / (1 - δ)) * hoEnergy ω z := by
      field_simp [h1mδ_pos.ne']
      ring
    linarith

theorem verletHO_exact_shadow_rotation (ω h : ℝ) (hstab : |h * ω| < 2) :
    let θ := 2 * Real.arcsin (h * ω / 2)
    Real.cos θ = 1 - (h * ω) ^ 2 / 2 ∧
      Real.sin θ = h * ω * Real.sqrt (1 - (h * ω) ^ 2 / 4) := by
  intro θ
  have hx_mem : h * ω / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs := abs_lt.mp hstab
    exact ⟨by linarith, by linarith⟩
  have hsin : Real.sin (Real.arcsin (h * ω / 2)) = h * ω / 2 :=
    Real.sin_arcsin hx_mem.1 hx_mem.2
  have hcos : Real.cos (Real.arcsin (h * ω / 2)) = Real.sqrt (1 - (h * ω / 2) ^ 2) :=
    Real.cos_arcsin (h * ω / 2)
  constructor
  · change Real.cos (2 * Real.arcsin (h * ω / 2)) = 1 - (h * ω) ^ 2 / 2
    rw [Real.cos_two_mul', hsin, hcos,
      Real.sq_sqrt (by nlinarith [hx_mem.1, hx_mem.2])]
    ring
  · change Real.sin (2 * Real.arcsin (h * ω / 2)) = h * ω * Real.sqrt (1 - (h * ω) ^ 2 / 4)
    rw [Real.sin_two_mul, hsin, hcos]
    have hsq : (1 : ℝ) - (h * ω / 2) ^ 2 = 1 - (h * ω) ^ 2 / 4 := by ring
    rw [hsq]
    ring

theorem exactHOFlow_isHamiltonFlow (ω : ℝ) (hω : ω ≠ 0) (z₀ : ℝ × ℝ) :
    isHamiltonFlow (hoEnergy ω)
      (fun t => (exactHOFlow ω t z₀).1) (fun t => (exactHOFlow ω t z₀).2) := by
  rcases z₀ with ⟨q₀, p₀⟩
  intro t
  have hq_deriv : HasDerivAt (fun s => (exactHOFlow ω s (q₀, p₀)).1)
      ((exactHOFlow ω t (q₀, p₀)).2) t := by
    have h1 : HasDerivAt (fun s => q₀ * Real.cos (ω * s))
        (q₀ * (-Real.sin (ω * t) * ω)) t := by
      have hc := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      simpa [mul_assoc] using hc.const_mul q₀
    have h2 : HasDerivAt (fun s => (p₀ / ω) * Real.sin (ω * s))
        ((p₀ / ω) * (Real.cos (ω * t) * ω)) t := by
      have hs := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      simpa [mul_assoc] using hs.const_mul (p₀ / ω)
    have hadd := h1.add h2
    refine hadd.congr_deriv ?_
    simp only [exactHOFlow]
    field_simp [hω]
  have hp_deriv : HasDerivAt (fun s => (exactHOFlow ω s (q₀, p₀)).2)
      (-(ω ^ 2 * (exactHOFlow ω t (q₀, p₀)).1)) t := by
    have h1 : HasDerivAt (fun s => -ω * q₀ * Real.sin (ω * s))
        (-ω * q₀ * (Real.cos (ω * t) * ω)) t := by
      have hs := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      simpa [mul_assoc] using hs.const_mul (-ω * q₀)
    have h2 : HasDerivAt (fun s => p₀ * Real.cos (ω * s))
        (p₀ * (-Real.sin (ω * t) * ω)) t := by
      have hc := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      simpa [mul_assoc] using hc.const_mul p₀
    have hadd := h1.add h2
    refine hadd.congr_deriv ?_
    simp only [exactHOFlow]
    field_simp [hω]
    ring
  have hHp : ∀ (q p : ℝ), HasDerivAt (fun p' => hoEnergy ω (q, p')) p p := by
    intro q p
    have h := (((hasDerivAt_pow 2 p).add_const ((ω * q) ^ 2)).const_mul (1 / 2 : ℝ))
    refine h.congr_deriv ?_
    ring
  have hHq : ∀ (q p : ℝ), HasDerivAt (fun q' => hoEnergy ω (q', p)) (ω ^ 2 * q) q := by
    intro q p
    have h1 : HasDerivAt (fun q' => ω * q') ω q := by
      simpa using (hasDerivAt_id q).const_mul ω
    have h2 : HasDerivAt (fun q' => (ω * q') ^ 2) (2 * (ω * q) ^ 1 * ω) q :=
      h1.pow 2
    have h3 := (h2.const_add (p ^ 2)).const_mul (1 / 2 : ℝ)
    refine h3.congr_deriv ?_
    ring
  constructor
  · intro v
    rw [hq_deriv.deriv]
    have hfp := (hHp (exactHOFlow ω t (q₀, p₀)).1 (exactHOFlow ω t (q₀, p₀)).2).hasFDerivAt.fderiv
    rw [hfp]
    simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
  · intro v
    rw [hp_deriv.deriv]
    have hfq := (hHq (exactHOFlow ω t (q₀, p₀)).1 (exactHOFlow ω t (q₀, p₀)).2).hasFDerivAt.fderiv
    rw [hfq]
    simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    ring

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hd y).deriv]
        have hy0 : (0 : ℝ) < y := by simpa only [interior_Ici, Set.mem_Ioi] using hy
        exact hpos y hy0.le)
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma sin_le_id_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - Real.sin t)
    (f' := fun t => 1 - Real.cos t) (by simp)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) x hx
  linarith

private lemma quad_le_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t) (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      refine hd.congr_deriv ?_; ring)
    (fun t ht => by linarith [sin_le_id_nonneg ht]) x hx
  linarith

private lemma cubic_le_sin_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
      refine hd.congr_deriv ?_; ring)
    (fun t ht => by linarith [quad_le_cos_nonneg ht]) x hx
  linarith

private lemma cos_le_quartic_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) (by simp)
    (fun t => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      refine hd.congr_deriv ?_; ring)
    (fun t ht => by linarith [cubic_le_sin_nonneg ht]) x hx
  linarith

private lemma sin_le_quintic_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by simp)
    (fun t => by
      have hd := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      refine hd.congr_deriv ?_; ring)
    (fun t ht => by linarith [cos_le_quartic_nonneg ht]) x hx
  linarith

private lemma sextic_le_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      refine hd.congr_deriv ?_; ring)
    (fun t ht => by linarith [sin_le_quintic_nonneg ht]) x hx
  linarith

theorem abs_cos_sub_quad_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have hlo := quad_le_cos_nonneg h0
  have hhi := cos_le_quartic_nonneg h0
  rw [Real.cos_abs, sq_abs] at hlo hhi
  have h4 : |x| ^ 4 = x ^ 4 := by
    have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [h4] at hhi
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ x ^ 4 / 24 by positivity]

theorem abs_sin_sub_id_le (x : ℝ) :
    |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · have hlo := cubic_le_sin_nonneg hx
    have hhi := sin_le_id_nonneg hx
    rw [abs_of_nonneg hx, abs_le]
    constructor <;> linarith [show 0 ≤ x ^ 3 / 6 by positivity]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have hlo := cubic_le_sin_nonneg hnx
    have hhi := sin_le_id_nonneg hnx
    rw [Real.sin_neg] at hlo hhi
    rw [abs_of_nonpos hx, abs_le]
    constructor <;> linarith [show 0 ≤ (-x) ^ 3 / 6 by positivity]

theorem abs_cos_sub_quartic_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have hlo := sextic_le_cos_nonneg h0
  have hhi := cos_le_quartic_nonneg h0
  rw [Real.cos_abs, sq_abs] at hlo hhi
  have h4 : |x| ^ 4 = x ^ 4 := by
    have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  have h6 : |x| ^ 6 = x ^ 6 := by
    have : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  rw [h4, h6] at hlo
  rw [h4] at hhi
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ x ^ 6 / 720 by positivity]

theorem abs_sin_sub_cubic_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  rcases le_total 0 x with hx | hx
  · have hlo := cubic_le_sin_nonneg hx
    have hhi := sin_le_quintic_nonneg hx
    rw [abs_of_nonneg hx, abs_le]
    constructor <;> linarith [show 0 ≤ x ^ 5 / 120 by positivity]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have hlo := cubic_le_sin_nonneg hnx
    have hhi := sin_le_quintic_nonneg hnx
    rw [Real.sin_neg] at hlo hhi
    rw [abs_of_nonpos hx, abs_le]
    constructor <;> linarith [show 0 ≤ (-x) ^ 5 / 120 by positivity]

theorem verletHO_onestep_local_error (ω h q p : ℝ) (hω : ω ≠ 0) :
    |(verletHO ω h (q, p)).1 - (exactHOFlow ω h (q, p)).1| ≤
      |q| * (ω * h) ^ 4 / 24 + (|p| / |ω|) * |ω * h| ^ 3 / 6 ∧
    |(verletHO ω h (q, p)).2 - (exactHOFlow ω h (q, p)).2| ≤
      |ω * q| * (5 * |ω * h| ^ 3 / 12) + |p| * (ω * h) ^ 4 / 24 := by
  rw [verletHO_eq]
  simp only [exactHOFlow]
  set x : ℝ := ω * h with hx_def
  have hcos := abs_cos_sub_quad_le x
  have hsin := abs_sin_sub_id_le x
  constructor
  · have hdiff : (1 - (h * ω) ^ 2 / 2) * q + h * p -
        (q * Real.cos x + p / ω * Real.sin x) =
        q * ((1 - x ^ 2 / 2) - Real.cos x) + (p / ω) * (x - Real.sin x) := by
      rw [hx_def]; field_simp [hω]; ring
    rw [hdiff]
    calc |q * ((1 - x ^ 2 / 2) - Real.cos x) + (p / ω) * (x - Real.sin x)|
        ≤ |q * ((1 - x ^ 2 / 2) - Real.cos x)| + |(p / ω) * (x - Real.sin x)| := abs_add_le _ _
      _ = |q| * |Real.cos x - (1 - x ^ 2 / 2)| + (|p| / |ω|) * |Real.sin x - x| := by
            rw [abs_mul, abs_mul, abs_div, abs_sub_comm (1 - x ^ 2 / 2), abs_sub_comm x]
      _ ≤ |q| * (x ^ 4 / 24) + (|p| / |ω|) * (|x| ^ 3 / 6) := by
            gcongr
      _ = |q| * x ^ 4 / 24 + (|p| / |ω|) * |x| ^ 3 / 6 := by ring
  · have hdiff : -h * ω ^ 2 * (1 - (h * ω) ^ 2 / 4) * q + (1 - (h * ω) ^ 2 / 2) * p -
        (-ω * q * Real.sin x + p * Real.cos x) =
        (ω * q) * ((Real.sin x - x) + x ^ 3 / 4) + p * ((1 - x ^ 2 / 2) - Real.cos x) := by
      rw [hx_def]; ring
    rw [hdiff]
    have hs3 : |(Real.sin x - x) + x ^ 3 / 4| ≤ 5 * |x| ^ 3 / 12 := by
      have h1 : |(Real.sin x - x) + x ^ 3 / 4| ≤ |Real.sin x - x| + |x ^ 3 / 4| := abs_add_le _ _
      have h2 : |x ^ 3 / 4| = |x| ^ 3 / 4 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc |(ω * q) * ((Real.sin x - x) + x ^ 3 / 4) + p * ((1 - x ^ 2 / 2) - Real.cos x)|
        ≤ |(ω * q) * ((Real.sin x - x) + x ^ 3 / 4)| + |p * ((1 - x ^ 2 / 2) - Real.cos x)| :=
            abs_add_le _ _
      _ = |ω * q| * |(Real.sin x - x) + x ^ 3 / 4| + |p| * |Real.cos x - (1 - x ^ 2 / 2)| := by
            rw [abs_mul (ω * q), abs_mul p, abs_sub_comm (1 - x ^ 2 / 2)]
      _ ≤ |ω * q| * (5 * |x| ^ 3 / 12) + |p| * (x ^ 4 / 24) := by
            gcongr
      _ = |ω * q| * (5 * |x| ^ 3 / 12) + |p| * x ^ 4 / 24 := by ring

noncomputable def yoshidaC6 : ℝ :=
  -(yoshidaW1 ^ 4 * yoshidaW0 ^ 2 / 4 + yoshidaW1 ^ 3 * yoshidaW0 ^ 3 / 8 +
    yoshidaW1 ^ 5 * yoshidaW0 / 8)

noncomputable def yoshidaC5 : ℝ :=
  yoshidaW1 ^ 3 * yoshidaW0 ^ 2 / 2 + yoshidaW1 ^ 2 * yoshidaW0 ^ 3 / 4 +
    yoshidaW1 ^ 4 * yoshidaW0 / 4

noncomputable def yoshidaD5 : ℝ :=
  -(3 * yoshidaW1 ^ 3 * yoshidaW0 ^ 2 / 4 + yoshidaW1 ^ 5 / 4 +
    yoshidaW1 ^ 2 * yoshidaW0 ^ 3 / 4 + 3 * yoshidaW1 ^ 4 * yoshidaW0 / 4)

noncomputable def yoshidaD7 : ℝ :=
  yoshidaW1 ^ 5 * yoshidaW0 ^ 2 / 8 + yoshidaW1 ^ 4 * yoshidaW0 ^ 3 / 16 +
    yoshidaW1 ^ 6 * yoshidaW0 / 16

theorem yoshida4HO_eq (ω h q p : ℝ) :
    let x := ω * h
    yoshida4HO ω h (q, p) =
      ((1 - x ^ 2 / 2 + x ^ 4 / 24 + yoshidaC6 * x ^ 6) * q +
        (h - ω ^ 2 * h ^ 3 / 6 + yoshidaC5 * ω ^ 4 * h ^ 5) * p,
       (-(ω ^ 2 * h - ω ^ 4 * h ^ 3 / 6) +
          yoshidaD5 * ω ^ 6 * h ^ 5 + yoshidaD7 * ω ^ 8 * h ^ 7) * q +
        (1 - x ^ 2 / 2 + x ^ 4 / 24 + yoshidaC6 * x ^ 6) * p) := by
  intro x
  unfold yoshida4HO yoshida4
  simp only [Function.comp_apply]
  change verletHO ω (yoshidaW1 * h)
      (verletHO ω (yoshidaW0 * h) (verletHO ω (yoshidaW1 * h) (q, p))) = _
  rw [verletHO_eq, verletHO_eq, verletHO_eq]
  have h1 : 2 * yoshidaW1 + yoshidaW0 = 1 := yoshida_order1
  have h3 : 2 * yoshidaW1 ^ 3 + yoshidaW0 ^ 3 = 0 := yoshida_order3
  set a := yoshidaW1
  set b := yoshidaW0
  have hc2 : -(2 * a ^ 2 + 2 * a * b + b ^ 2 / 2) = -(1 / 2 : ℝ) := by
    linear_combination -(1 / 2) * (2 * a + b + 1) * h1
  have hc4 : a ^ 4 / 2 + 5 * a ^ 3 * b / 4 + a ^ 2 * b ^ 2 + a * b ^ 3 / 4 = 1 / 24 := by
    linear_combination
      (1 / 24) * ((2 * a + b) ^ 3 + (2 * a + b) ^ 2 + (2 * a + b) + 1) * h1 -
      (1 / 24) * (2 * a + b) * h3
  have hs3 : -(a ^ 3 + 2 * a ^ 2 * b + a * b ^ 2) = -(1 / 6 : ℝ) := by
    linear_combination -(1 / 6) * ((2 * a + b) ^ 2 + (2 * a + b) + 1) * h1 + (1 / 6) * h3
  have hd3 : 3 * a ^ 3 / 2 + 2 * a ^ 2 * b + a * b ^ 2 + b ^ 3 / 4 = 1 / 6 := by
    linear_combination (1 / 6) * ((2 * a + b) ^ 2 + (2 * a + b) + 1) * h1 + (1 / 12) * h3
  unfold yoshidaC6 yoshidaC5 yoshidaD5 yoshidaD7
  ext
  · linear_combination
      q * (ω * h) ^ 2 * hc2 + q * (ω * h) ^ 4 * hc4 +
      p * h * h1 + p * ω ^ 2 * h ^ 3 * hs3
  · linear_combination
      -q * ω ^ 2 * h * h1 + q * ω ^ 4 * h ^ 3 * hd3 +
      p * (ω * h) ^ 2 * hc2 + p * (ω * h) ^ 4 * hc4

theorem yoshida4HO_onestep_local_error (ω h q p : ℝ) (hω : ω ≠ 0) :
    let x := ω * h
    |(yoshida4HO ω h (q, p)).1 - (exactHOFlow ω h (q, p)).1| ≤
      |q| * (|yoshidaC6| + 1 / 720) * x ^ 6 +
        (|p| / |ω|) * (|yoshidaC5| + 1 / 120) * |x| ^ 5 ∧
    |(yoshida4HO ω h (q, p)).2 - (exactHOFlow ω h (q, p)).2| ≤
      |ω * q| * ((|yoshidaD5| + 1 / 120) * |x| ^ 5 + |yoshidaD7| * |x| ^ 7) +
        |p| * (|yoshidaC6| + 1 / 720) * x ^ 6 := by
  intro x
  rw [yoshida4HO_eq]
  simp only [exactHOFlow]
  have hcos := abs_cos_sub_quartic_le x
  have hsin := abs_sin_sub_cubic_le x
  have hx6_nn : 0 ≤ x ^ 6 := by positivity
  constructor
  · have hdiff : (1 - x ^ 2 / 2 + x ^ 4 / 24 + yoshidaC6 * x ^ 6) * q +
        (h - ω ^ 2 * h ^ 3 / 6 + yoshidaC5 * ω ^ 4 * h ^ 5) * p -
        (q * Real.cos x + p / ω * Real.sin x) =
        q * (((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6) +
        (p / ω) * (((x - x ^ 3 / 6) - Real.sin x) + yoshidaC5 * x ^ 5) := by
      dsimp only [x]
      field_simp [hω]
      ring
    rw [hdiff]
    have hb1 : |((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6| ≤
        (|yoshidaC6| + 1 / 720) * x ^ 6 := by
      have h1 := abs_add_le ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (yoshidaC6 * x ^ 6)
      rw [abs_sub_comm (1 - x ^ 2 / 2 + x ^ 4 / 24), abs_mul, abs_of_nonneg hx6_nn] at h1
      linarith
    have hb2 : |((x - x ^ 3 / 6) - Real.sin x) + yoshidaC5 * x ^ 5| ≤
        (|yoshidaC5| + 1 / 120) * |x| ^ 5 := by
      have h1 := abs_add_le ((x - x ^ 3 / 6) - Real.sin x) (yoshidaC5 * x ^ 5)
      rw [abs_sub_comm (x - x ^ 3 / 6), abs_mul, abs_pow] at h1
      linarith
    calc |q * (((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6) +
            (p / ω) * (((x - x ^ 3 / 6) - Real.sin x) + yoshidaC5 * x ^ 5)|
        ≤ |q * (((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6)| +
          |(p / ω) * (((x - x ^ 3 / 6) - Real.sin x) + yoshidaC5 * x ^ 5)| := abs_add_le _ _
      _ = |q| * |((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6| +
          (|p| / |ω|) * |((x - x ^ 3 / 6) - Real.sin x) + yoshidaC5 * x ^ 5| := by
            rw [abs_mul, abs_mul, abs_div]
      _ ≤ |q| * ((|yoshidaC6| + 1 / 720) * x ^ 6) +
          (|p| / |ω|) * ((|yoshidaC5| + 1 / 120) * |x| ^ 5) := by gcongr
      _ = |q| * (|yoshidaC6| + 1 / 720) * x ^ 6 +
          (|p| / |ω|) * (|yoshidaC5| + 1 / 120) * |x| ^ 5 := by ring
  · have hdiff : (-(ω ^ 2 * h - ω ^ 4 * h ^ 3 / 6) +
          yoshidaD5 * ω ^ 6 * h ^ 5 + yoshidaD7 * ω ^ 8 * h ^ 7) * q +
        (1 - x ^ 2 / 2 + x ^ 4 / 24 + yoshidaC6 * x ^ 6) * p -
        (-ω * q * Real.sin x + p * Real.cos x) =
        (ω * q) * ((Real.sin x - (x - x ^ 3 / 6)) + yoshidaD5 * x ^ 5 + yoshidaD7 * x ^ 7) +
        p * (((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6) := by
      dsimp only [x]
      ring
    rw [hdiff]
    have hb1 : |(Real.sin x - (x - x ^ 3 / 6)) + yoshidaD5 * x ^ 5 + yoshidaD7 * x ^ 7| ≤
        (|yoshidaD5| + 1 / 120) * |x| ^ 5 + |yoshidaD7| * |x| ^ 7 := by
      have h1 := abs_add_le ((Real.sin x - (x - x ^ 3 / 6)) + yoshidaD5 * x ^ 5) (yoshidaD7 * x ^ 7)
      have h2 := abs_add_le (Real.sin x - (x - x ^ 3 / 6)) (yoshidaD5 * x ^ 5)
      rw [abs_mul, abs_pow] at h1 h2
      linarith
    have hb2 : |((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6| ≤
        (|yoshidaC6| + 1 / 720) * x ^ 6 := by
      have h1 := abs_add_le ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (yoshidaC6 * x ^ 6)
      rw [abs_sub_comm (1 - x ^ 2 / 2 + x ^ 4 / 24), abs_mul, abs_of_nonneg hx6_nn] at h1
      linarith
    calc |(ω * q) * ((Real.sin x - (x - x ^ 3 / 6)) + yoshidaD5 * x ^ 5 + yoshidaD7 * x ^ 7) +
            p * (((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6)|
        ≤ |(ω * q) * ((Real.sin x - (x - x ^ 3 / 6)) + yoshidaD5 * x ^ 5 + yoshidaD7 * x ^ 7)| +
          |p * (((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6)| := abs_add_le _ _
      _ = |ω * q| * |(Real.sin x - (x - x ^ 3 / 6)) + yoshidaD5 * x ^ 5 + yoshidaD7 * x ^ 7| +
          |p| * |((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) + yoshidaC6 * x ^ 6| := by
            rw [abs_mul (ω * q), abs_mul p]
      _ ≤ |ω * q| * ((|yoshidaD5| + 1 / 120) * |x| ^ 5 + |yoshidaD7| * |x| ^ 7) +
          |p| * ((|yoshidaC6| + 1 / 720) * x ^ 6) := by gcongr
      _ = |ω * q| * ((|yoshidaD5| + 1 / 120) * |x| ^ 5 + |yoshidaD7| * |x| ^ 7) +
          |p| * (|yoshidaC6| + 1 / 720) * x ^ 6 := by ring

end PhysProof.Symplectic

namespace PhysProof.Symplectic
assert_pure_kernel verletHO_eq
assert_pure_kernel verletHO_isSymplectic
assert_pure_kernel yoshida4HO_isSymplectic
assert_pure_kernel verletHO_shadowHamiltonian_invariant
assert_pure_kernel verletHO_shadowHamiltonian_iterate
assert_pure_kernel hoShadowHamiltonian_bounds
assert_pure_kernel verletHO_energy_bounded_all_time
assert_pure_kernel verletHO_exact_shadow_rotation
assert_pure_kernel exactHOFlow_isHamiltonFlow
assert_pure_kernel abs_cos_sub_quad_le
assert_pure_kernel abs_sin_sub_id_le
assert_pure_kernel abs_cos_sub_quartic_le
assert_pure_kernel abs_sin_sub_cubic_le
assert_pure_kernel verletHO_onestep_local_error
assert_pure_kernel yoshida4HO_eq
assert_pure_kernel yoshida4HO_onestep_local_error
end PhysProof.Symplectic
