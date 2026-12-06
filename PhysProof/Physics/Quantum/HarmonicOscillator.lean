import Mathlib.Tactic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Order.CompletePartialOrder
import PhysProof.Physics.Quantum.HilbertSpaceQM
import Mathlib.Util.AssertNoSorry

/-! Harmonic Oscillator — Creation/annihilation operators, Fock space for a single mode, number operator spectrum. -/

namespace PhysProof

noncomputable abbrev HO_Hilbert :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.MeasureSpace.volume (α := ℝ))

def positionOp : (ℝ → ℂ) → (ℝ → ℂ) :=
  fun ψ x => (x : ℂ) * ψ x

noncomputable def momentumOp : (ℝ → ℂ) → (ℝ → ℂ) :=
  fun ψ x => -Complex.I * deriv ψ x

noncomputable def creationOp : (ℝ → ℂ) → (ℝ → ℂ) :=
  fun ψ x =>
    (1 / Real.sqrt 2) • (positionOp ψ x - Complex.I * momentumOp ψ x)

noncomputable def annihilationOp : (ℝ → ℂ) → (ℝ → ℂ) :=
  fun ψ x =>
    (1 / Real.sqrt 2) • (positionOp ψ x + Complex.I * momentumOp ψ x)

private lemma I_neg_I_mul (z : ℂ) : Complex.I * (-Complex.I * z) = z := by
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private theorem hasDerivAt_ofReal_mul {x : ℝ} (ψ : ℝ → ℂ)
    (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (fun (y : ℝ) => (↑y : ℂ) * ψ y) (ψ x + ↑x * deriv ψ x) x := by
  have h1 : HasDerivAt (fun (y : ℝ) => (↑y : ℂ)) 1 x := by
    have := Complex.ofRealCLM.hasDerivAt (x := x)
    rwa [show Complex.ofRealCLM 1 = (1 : ℂ) from rfl] at this
  convert h1.mul hψ.hasDerivAt using 1 <;> first | rfl | simp

theorem xp_commutator (ψ : ℝ → ℂ) (hψ : Differentiable ℝ ψ) (x : ℝ) :
    positionOp (momentumOp ψ) x - momentumOp (positionOp ψ) x = Complex.I * ψ x := by
  unfold positionOp momentumOp
  rw [(hasDerivAt_ofReal_mul ψ (hψ x)).deriv]
  ring

theorem ccr (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    annihilationOp (creationOp ψ) x - creationOp (annihilationOp ψ) x = ψ x := by
  have hψ1 : Differentiable ℝ ψ := (hψ.of_le one_le_two).differentiable one_ne_zero
  have hψ2 : Differentiable ℝ (deriv ψ) := by
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := ψ)).mp
    exact (h hψ).2.2.differentiable one_ne_zero
  unfold annihilationOp creationOp positionOp momentumOp
  have h_IIψ' : HasDerivAt (fun (y : ℝ) => Complex.I * (-Complex.I * deriv ψ y))
      (Complex.I * (-Complex.I * deriv (deriv ψ) x)) x :=
    ((hψ2 x).hasDerivAt.const_mul (-Complex.I)).const_mul Complex.I
  have hprod := hasDerivAt_ofReal_mul ψ (hψ1 x)
  have h_cr := (hprod.sub h_IIψ').const_smul (1 / Real.sqrt 2 : ℝ)
  have h_an := (hprod.add h_IIψ').const_smul (1 / Real.sqrt 2 : ℝ)
  have eq_cr : deriv (fun (y : ℝ) => (1 / Real.sqrt 2 : ℝ) •
      ((↑y : ℂ) * ψ y - Complex.I * (-Complex.I * deriv ψ y))) x =
      (1 / Real.sqrt 2 : ℝ) • ((ψ x + ↑x * deriv ψ x) -
      Complex.I * (-Complex.I * deriv (deriv ψ) x)) := h_cr.deriv
  have eq_an : deriv (fun (y : ℝ) => (1 / Real.sqrt 2 : ℝ) •
      ((↑y : ℂ) * ψ y + Complex.I * (-Complex.I * deriv ψ y))) x =
      (1 / Real.sqrt 2 : ℝ) • ((ψ x + ↑x * deriv ψ x) +
      Complex.I * (-Complex.I * deriv (deriv ψ) x)) := h_an.deriv
  dsimp only at *
  rw [eq_cr, eq_an]
  simp only [I_neg_I_mul]
  simp only [Complex.real_smul]
  have hc : (↑(1 / Real.sqrt 2) : ℂ) * ↑(1 / Real.sqrt 2) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  set c := (↑(1 / Real.sqrt 2) : ℂ)
  ring_nf
  rw [sq, hc]
  ring

noncomputable def numberOp : (ℝ → ℂ) → (ℝ → ℂ) :=
  fun ψ => creationOp (annihilationOp ψ)

noncomputable def HO_Hamiltonian (ω : ℝ) (_hω : 0 < ω) : (ℝ → ℂ) → (ℝ → ℂ) :=
  fun ψ x => (↑ω : ℂ) * (numberOp ψ x + (1 / 2 : ℂ) * ψ x)

noncomputable def hermiteFunction : ℕ → (ℝ → ℂ)
  | 0 => fun x => (↑(Real.pi ^ (-(1 : ℝ)/4)) : ℂ) * Complex.exp (-(↑x ^ 2 / 2))
  | n + 1 => fun x => (↑(1 / Real.sqrt (↑(n + 1) : ℝ)) : ℂ) * creationOp (hermiteFunction n) x

private theorem hermiteFunction_zero_differentiableAt (x : ℝ) :
    DifferentiableAt ℝ (hermiteFunction 0) x := by
  simp only [hermiteFunction]
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.cexp
  apply DifferentiableAt.neg
  apply DifferentiableAt.div_const
  apply DifferentiableAt.pow
  exact Complex.ofRealCLM.differentiableAt

private theorem hermiteFunction_zero_hasDerivAt (x : ℝ) :
    HasDerivAt (hermiteFunction 0) (-(↑x : ℂ) * hermiteFunction 0 x) x := by
  simp only [hermiteFunction]
  set c := (↑(Real.pi ^ (-(1 : ℝ)/4)) : ℂ)
  have h_ofReal : HasDerivAt (fun y : ℝ => (↑y : ℂ)) 1 x := by
    have := Complex.ofRealCLM.hasDerivAt (x := x)
    rwa [show Complex.ofRealCLM 1 = (1 : ℂ) from rfl] at this
  have h_inner : HasDerivAt (fun y : ℝ => -((↑y : ℂ) ^ 2 / 2)) (-(↑x : ℂ)) x := by
    have h_sq : HasDerivAt (fun y : ℝ => (↑y : ℂ) ^ 2) (2 * (↑x : ℂ)) x := by
      have h := (h_ofReal.mul h_ofReal).congr_deriv (by ring : 1 * ↑x + ↑x * 1 = 2 * (↑x : ℂ))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => by
        simp only [Pi.mul_apply, sq]))
    convert (h_sq.div_const (2 : ℂ)).neg using 1; ring
  exact (h_inner.cexp.const_mul c).congr_deriv (by ring)

private theorem hermiteFunction_zero_deriv (x : ℝ) :
    deriv (hermiteFunction 0) x = -(↑x : ℂ) * hermiteFunction 0 x :=
  (hermiteFunction_zero_hasDerivAt x).deriv

theorem annihilationOp_vacuum (x : ℝ) :
    annihilationOp (hermiteFunction 0) x = 0 := by
  unfold annihilationOp positionOp momentumOp
  rw [hermiteFunction_zero_deriv]
  set φ₀x := hermiteFunction 0 x
  have : Complex.I * (-Complex.I * (-(↑x : ℂ) * φ₀x)) = -(↑x : ℂ) * φ₀x := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [this]
  simp only [Complex.real_smul]
  ring

theorem annihilationOp_vacuum_fun :
    annihilationOp (hermiteFunction 0) = fun _ => 0 :=
  funext annihilationOp_vacuum

theorem numberOp_vacuum (x : ℝ) :
    numberOp (hermiteFunction 0) x = 0 := by
  unfold numberOp
  rw [annihilationOp_vacuum_fun]
  unfold creationOp positionOp momentumOp
  simp [deriv_const]

private theorem contDiff_ofReal {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ => (↑x : ℂ)) :=
  Complex.ofRealCLM.contDiff

private theorem hermiteFunction_zero_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (hermiteFunction 0) := by
  simp only [hermiteFunction]
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    ((contDiff_ofReal.pow 2).div_const _).neg)

private theorem creationOp_contDiff {k : ℕ} {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) ψ) :
    ContDiff ℝ k (creationOp ψ) := by
  unfold creationOp positionOp momentumOp
  apply ContDiff.const_smul
  apply ContDiff.sub
  · have hle : (k : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
      change ((k : ℕ∞) : WithTop ℕ∞) ≤ ↑((k + 1 : ℕ) : ℕ∞)
      exact WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr (Nat.le_succ k))
    exact contDiff_ofReal.mul (hψ.of_le hle)
  · exact contDiff_const.mul (contDiff_const.mul hψ.deriv')

theorem hermiteFunction_smooth (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (hermiteFunction m) := by
  rw [contDiff_infty]
  induction m with
  | zero =>
    intro k
    exact hermiteFunction_zero_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  | succ j ih =>
    intro k
    simp only [hermiteFunction]
    exact contDiff_const.mul (creationOp_contDiff (ih (k + 1)))

theorem hermiteFunction_contDiff (m : ℕ) {k : ℕ} :
    ContDiff ℝ k (hermiteFunction m) :=
  (contDiff_infty.mp (hermiteFunction_smooth m)) k

private theorem annihilationOp_const_mul (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    annihilationOp (fun y => c * ψ y) x = c * annihilationOp ψ x := by
  unfold annihilationOp positionOp momentumOp
  have hd : deriv (fun y => c * ψ y) x = c * deriv ψ x := deriv_const_mul_field c
  rw [hd]; simp only [Complex.real_smul]; ring

private theorem annihilationOp_const_mul_fun (c : ℂ) (ψ : ℝ → ℂ) :
    annihilationOp (fun y => c * ψ y) = fun x => c * annihilationOp ψ x :=
  funext fun x => annihilationOp_const_mul c ψ x

private theorem creationOp_const_mul (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    creationOp (fun y => c * ψ y) x = c * creationOp ψ x := by
  unfold creationOp positionOp momentumOp
  have hd : deriv (fun y => c * ψ y) x = c * deriv ψ x := deriv_const_mul_field c
  rw [hd]; simp only [Complex.real_smul]; ring

private theorem numberOp_const_mul (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    numberOp (fun y => c * ψ y) x = c * numberOp ψ x := by
  unfold numberOp
  rw [annihilationOp_const_mul_fun]
  exact creationOp_const_mul c (annihilationOp ψ) x

private theorem creationOp_add (f g : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    creationOp (fun y => f y + g y) x = creationOp f x + creationOp g x := by
  unfold creationOp positionOp momentumOp
  have hd : deriv (fun y => f y + g y) x = deriv f x + deriv g x :=
    (hf.hasDerivAt.add hg.hasDerivAt).deriv
  rw [hd]; simp only [Complex.real_smul]; ring

private theorem aa_dag_eq (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    annihilationOp (creationOp ψ) x = numberOp ψ x + ψ x := by
  have h := ccr ψ hψ x
  unfold numberOp
  rw [sub_eq_iff_eq_add] at h
  rw [add_comm] at h
  exact h

private theorem aa_dag_eq_fun (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ) :
    annihilationOp (creationOp ψ) = fun x => numberOp ψ x + ψ x :=
  funext fun x => aa_dag_eq ψ hψ x

theorem hermiteFunction_eigenstate (n : ℕ) (x : ℝ) :
    numberOp (hermiteFunction n) x = (n : ℂ) * hermiteFunction n x := by
  suffices h : ∀ y, numberOp (hermiteFunction n) y = (n : ℂ) * hermiteFunction n y from h x
  induction n with
  | zero => intro y; rw [numberOp_vacuum]; simp
  | succ k ih =>
    intro y
    simp only [hermiteFunction]
    set c := (↑(1 / Real.sqrt (↑(k + 1) : ℝ)) : ℂ) with hc_def
    rw [numberOp_const_mul]
    unfold numberOp
    rw [aa_dag_eq_fun (hermiteFunction k) (hermiteFunction_contDiff k)]
    have ih_fun : numberOp (hermiteFunction k) = fun z => (k : ℂ) * hermiteFunction k z :=
      funext ih
    rw [ih_fun]
    have hφ_diff : Differentiable ℝ (hermiteFunction k) :=
      (hermiteFunction_contDiff k (k := 1)).differentiable (by decide)
    have hkφ_diff : DifferentiableAt ℝ (fun z => (k : ℂ) * hermiteFunction k z) y :=
      hφ_diff.differentiableAt.const_mul _
    have hφ_diffAt : DifferentiableAt ℝ (hermiteFunction k) y :=
      hφ_diff.differentiableAt
    rw [creationOp_add _ _ y hkφ_diff hφ_diffAt]
    rw [creationOp_const_mul]
    push_cast; ring

private theorem annihilationOp_hermiteFunction_succ' (n : ℕ) (x : ℝ) :
    annihilationOp (hermiteFunction (n + 1)) x =
    ↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x := by
  simp only [hermiteFunction]
  set c := (↑(1 / Real.sqrt (↑(n + 1) : ℝ)) : ℂ) with hc_def
  rw [show annihilationOp (fun y => c * creationOp (hermiteFunction n) y) x =
      c * annihilationOp (creationOp (hermiteFunction n)) x from
      annihilationOp_const_mul c (creationOp (hermiteFunction n)) x]
  rw [aa_dag_eq (hermiteFunction n) (hermiteFunction_contDiff n)]
  rw [hermiteFunction_eigenstate]
  have h_pos : (0 : ℝ) < (↑(n + 1) : ℝ) := by positivity
  have h_sqrt_ne : Real.sqrt (↑(n + 1) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr h_pos
  have h_key : (1 / Real.sqrt (↑(n + 1) : ℝ)) * (↑(n + 1) : ℝ) = Real.sqrt (↑(n + 1) : ℝ) := by
    rw [one_div, inv_mul_eq_div, div_eq_iff h_sqrt_ne, ← sq]
    exact (Real.sq_sqrt h_pos.le).symm
  have h_key_C : c * ((↑n : ℂ) + 1) = ↑(Real.sqrt (↑(n + 1) : ℝ)) := by
    rw [hc_def, show (↑n : ℂ) + 1 = ↑((↑(n + 1) : ℕ) : ℝ) from by push_cast; ring,
      ← Complex.ofReal_mul]; exact congrArg _ h_key
  have : c * (↑n * hermiteFunction n x + hermiteFunction n x) =
      c * (↑n + 1) * hermiteFunction n x := by ring
  rw [this, h_key_C]

private theorem hermiteFunction_zero_ofReal (x : ℝ) :
    hermiteFunction 0 x = ↑(Real.pi ^ (-(1:ℝ)/4) * Real.exp (-x^2/2)) := by
  simp only [hermiteFunction]
  have h : -(((↑x : ℂ)) ^ 2 / 2) = (↑(-x^2/2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private theorem pi_rpow_neg_quarter_sq :
    Real.pi ^ (-(1:ℝ)/4) * Real.pi ^ (-(1:ℝ)/4) = Real.pi ^ (-(1:ℝ)/2) := by
  rw [← Real.rpow_add Real.pi_pos]; congr 1; ring

private theorem hermiteFunction_zero_normSq (x : ℝ) :
    starRingEnd ℂ (hermiteFunction 0 x) * hermiteFunction 0 x =
    ↑(Real.pi ^ (-(1:ℝ)/2) * Real.exp (-x^2)) := by
  rw [hermiteFunction_zero_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  have hexp : Real.exp (-x^2/2) * Real.exp (-x^2/2) = Real.exp (-x^2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.pi ^ (-(1:ℝ)/4) * Real.exp (-x^2/2) *
      (Real.pi ^ (-(1:ℝ)/4) * Real.exp (-x^2/2))
      = (Real.pi ^ (-(1:ℝ)/4) * Real.pi ^ (-(1:ℝ)/4)) *
        (Real.exp (-x^2/2) * Real.exp (-x^2/2)) := by ring
    _ = Real.pi ^ (-(1:ℝ)/2) * Real.exp (-x^2) := by rw [pi_rpow_neg_quarter_sq, hexp]

private theorem integral_exp_neg_sq :
    ∫ x : ℝ, Real.exp (-x^2) = Real.sqrt Real.pi := by
  have h := integral_gaussian (1 : ℝ)
  simp only [div_one] at h
  have : (fun x : ℝ => Real.exp (-x^2)) = (fun x : ℝ => Real.exp (-1 * x^2)) := by
    ext x; ring_nf
  rw [this]; exact h

private theorem hermiteFunction_zero_normalized :
    ∫ x : ℝ, starRingEnd ℂ (hermiteFunction 0 x) * hermiteFunction 0 x = 1 := by
  have key : (fun x : ℝ => starRingEnd ℂ (hermiteFunction 0 x) * hermiteFunction 0 x) =
    (fun x : ℝ => (↑(Real.pi ^ (-(1:ℝ)/2) * Real.exp (-x^2)) : ℂ)) :=
    funext hermiteFunction_zero_normSq
  rw [key]
  rw [(show (∫ x : ℝ, (↑(Real.pi ^ (-(1:ℝ)/2) * Real.exp (-x^2)) : ℂ)) =
    ↑(∫ x : ℝ, Real.pi ^ (-(1:ℝ)/2) * Real.exp (-x^2)) from integral_ofReal)]
  have h_real : (∫ x : ℝ, Real.pi ^ (-(1:ℝ)/2) * Real.exp (-x^2)) = 1 := by
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_sq]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    norm_num
  rw [h_real]; simp

private theorem hermiteFunction_conj (n : ℕ) (x : ℝ) :
    starRingEnd ℂ (hermiteFunction n x) = hermiteFunction n x := by
  suffices h : ∀ y, starRingEnd ℂ (hermiteFunction n y) = hermiteFunction n y from h x
  induction n with
  | zero =>
    intro y
    rw [hermiteFunction_zero_ofReal]
    exact Complex.conj_ofReal _
  | succ k ih =>
    intro y
    simp only [hermiteFunction]
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    unfold creationOp positionOp momentumOp
    simp only [Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_neg]
    rw [ih y]
    have hφ_diff : DifferentiableAt ℝ (hermiteFunction k) y :=
      (hermiteFunction_contDiff k (k := 1)).differentiable (by decide) |>.differentiableAt
    have hd : starRingEnd ℂ (deriv (hermiteFunction k) y) = deriv (hermiteFunction k) y := by
      set L := (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL_def
      have h_eq : L ∘ (hermiteFunction k) = hermiteFunction k := by
        ext z; simp [hL_def, Complex.conjCLE_apply, ih z]
      have h_chain : HasDerivAt (L ∘ hermiteFunction k) (L (deriv (hermiteFunction k) y)) y :=
        L.hasFDerivAt.comp_hasDerivAt y hφ_diff.hasDerivAt
      rw [h_eq] at h_chain
      have huniq := h_chain.deriv
      rw [hφ_diff.hasDerivAt.deriv] at huniq
      change L (deriv (hermiteFunction k) y) = deriv (hermiteFunction k) y
      exact huniq.symm
    rw [hd]
    ring

private theorem hermiteFunction_inner_comm (m n : ℕ) :
    ∫ x : ℝ, starRingEnd ℂ (hermiteFunction m x) * hermiteFunction n x =
    ∫ x : ℝ, starRingEnd ℂ (hermiteFunction n x) * hermiteFunction m x := by
  congr 1; ext x
  rw [hermiteFunction_conj m, hermiteFunction_conj n]
  ring

private theorem annihilationOp_hermiteFunction_conj (n : ℕ) (x : ℝ) :
    starRingEnd ℂ (annihilationOp (hermiteFunction n) x) =
    annihilationOp (hermiteFunction n) x := by
  unfold annihilationOp positionOp momentumOp
  simp only [Complex.real_smul, map_mul, map_add, map_neg, Complex.conj_ofReal,
    Complex.conj_I]
  rw [hermiteFunction_conj n x]
  have hφ_diff : DifferentiableAt ℝ (hermiteFunction n) x :=
    (hermiteFunction_contDiff n (k := 1)).differentiable (by decide) |>.differentiableAt
  have hd : starRingEnd ℂ (deriv (hermiteFunction n) x) = deriv (hermiteFunction n) x := by
    set L := (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL_def
    have h_eq : L ∘ (hermiteFunction n) = hermiteFunction n := by
      ext z; simp [hL_def, Complex.conjCLE_apply, hermiteFunction_conj n z]
    have h_chain : HasDerivAt (L ∘ hermiteFunction n) (L (deriv (hermiteFunction n) x)) x :=
      L.hasFDerivAt.comp_hasDerivAt x hφ_diff.hasDerivAt
    rw [h_eq] at h_chain
    have huniq := h_chain.deriv
    rw [hφ_diff.hasDerivAt.deriv] at huniq
    change L (deriv (hermiteFunction n) x) = deriv (hermiteFunction n) x
    exact huniq.symm
  rw [hd]; ring

section IntegrabilityInfra

open MeasureTheory Filter Real

private lemma integrable_abs_pow_mul_gaussian (N : ℕ) {b : ℝ} (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : ℝ => |x| ^ N * Real.exp (-b * x ^ 2)) := by
  have hs : (-1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (-1 : ℤ) < N by omega)
  have h := integrable_rpow_mul_exp_neg_mul_sq hb hs
  refine h.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  congr 1
  rw [Real.rpow_natCast, abs_pow]

private lemma one_add_abs_pow_le (x : ℝ) (N : ℕ) :
    (1 + |x|) ^ N ≤ 2 ^ N * (1 + |x| ^ N) := by
  calc (1 + |x|) ^ N
      ≤ (2 * max 1 |x|) ^ N := by
        exact pow_le_pow_left₀ (by linarith [abs_nonneg x])
          (by linarith [le_max_left 1 |x|, le_max_right 1 |x|]) N
    _ = 2 ^ N * (max 1 |x|) ^ N := by rw [mul_pow]
    _ ≤ 2 ^ N * (1 + |x| ^ N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_or_gt |x| 1 with h | h
        · rw [max_eq_left h]; simp only [one_pow]; linarith [pow_nonneg (abs_nonneg x) N]
        · rw [max_eq_right h.le]; linarith

private lemma integrable_poly_gaussian (N : ℕ) {b : ℝ} (hb : 0 < b) :
    MeasureTheory.Integrable
      (fun x : ℝ => (1 + |x|) ^ N * Real.exp (-b * x ^ 2)) := by
  have hg := ((integrable_exp_neg_mul_sq hb).add
    (integrable_abs_pow_mul_gaussian N hb)).const_mul (2 ^ N : ℝ)
  have hcont : Continuous (fun x : ℝ => (1 + |x|) ^ N * Real.exp (-b * x ^ 2)) := by
    apply Continuous.mul
    · exact (continuous_const.add continuous_abs).pow N
    · exact (show Continuous (fun x : ℝ => -b * x ^ 2) from by fun_prop).rexp
  exact hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    calc (1 + |x|) ^ N * Real.exp (-b * x ^ 2)
        ≤ 2 ^ N * (1 + |x| ^ N) * Real.exp (-b * x ^ 2) :=
          mul_le_mul_of_nonneg_right (one_add_abs_pow_le x N) (Real.exp_pos _).le
      _ = 2 ^ N * (Real.exp (-b * x ^ 2) + |x| ^ N * Real.exp (-b * x ^ 2)) := by ring)

private lemma gaussian_bound_integrable {f : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    {N : ℕ} {C : ℝ}
    (hbound : ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x|) ^ N * Real.exp (-b * x ^ 2))
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.MeasureSpace.volume) :
    MeasureTheory.Integrable f := by
  rcases le_or_gt C 0 with hC | hC
  ·
    have hf_zero : ∀ x, f x = 0 := fun x => by
      have := hbound x
      have hpos : 0 < (1 + |x|) ^ N * Real.exp (-b * x ^ 2) := by positivity
      have : ‖f x‖ ≤ 0 := le_trans this (by nlinarith)
      exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
    exact (integrable_zero _ _ _).congr (Filter.Eventually.of_forall fun x => (hf_zero x).symm)
  · exact ((integrable_poly_gaussian N hb).const_mul C).mono' hf_meas
      (Filter.Eventually.of_forall fun x => le_trans (hbound x) (by rw [mul_assoc]))

private theorem hermiteFunction_gaussian_envelope (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    (∀ x : ℝ, ‖hermiteFunction n x‖ ≤ C * (1 + |x|) ^ n * Real.exp (-(1/4) * x ^ 2)) ∧
    (∀ x : ℝ, ‖deriv (hermiteFunction n) x‖ ≤
      C * (1 + |x|) ^ (n + 1) * Real.exp (-(1/4) * x ^ 2)) := by
  have exp_half_le_quarter : ∀ x : ℝ,
      Real.exp (-(1/2) * x ^ 2) ≤ Real.exp (-(1/4) * x ^ 2) := fun x =>
    Real.exp_le_exp_of_le (by nlinarith [sq_nonneg x])
  have norm_ofReal_eq (r : ℝ) : ‖(↑r : ℂ)‖ = |r| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  induction n with
  | zero =>
    refine ⟨Real.pi ^ (-(1:ℝ)/4), by positivity, ?_, ?_⟩
    ·
      intro x
      rw [hermiteFunction_zero_ofReal, norm_ofReal_eq, pow_zero, mul_one,
          abs_of_nonneg (by positivity)]
      calc Real.pi ^ (-(1:ℝ)/4) * Real.exp (-x ^ 2 / 2)
          = Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(1/2) * x ^ 2) := by ring_nf
        _ ≤ Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(1/4) * x ^ 2) :=
            mul_le_mul_of_nonneg_left (exp_half_le_quarter x) (by positivity)
    ·
      intro x
      rw [hermiteFunction_zero_deriv]
      have h1 : ‖(-(↑x : ℂ) * hermiteFunction 0 x)‖ =
          |x| * ‖hermiteFunction 0 x‖ := by
        rw [show (-(↑x : ℂ) * hermiteFunction 0 x) = -(↑x * hermiteFunction 0 x) from by ring,
            norm_neg, norm_mul, norm_ofReal_eq]
      rw [h1, hermiteFunction_zero_ofReal, norm_ofReal_eq,
          abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      have hexp : Real.pi ^ (-(1:ℝ)/4) * Real.exp (-x ^ 2 / 2) ≤
          Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(1/4) * x ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        convert exp_half_le_quarter x using 2; ring
      calc |x| * (Real.pi ^ (-(1:ℝ)/4) * Real.exp (-x ^ 2 / 2))
          ≤ (1 + |x|) * (Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(1/4) * x ^ 2)) := by
            apply mul_le_mul
            · linarith [abs_nonneg x]
            · exact hexp
            · exact mul_nonneg (by positivity) (Real.exp_pos _).le
            · positivity
        _ = _ := by ring
  | succ m ih =>
    obtain ⟨Cm, hCm, hfm, hdm⟩ := ih
    set s := Real.sqrt (↑(m + 1) : ℝ) with hs_def
    set s2 := Real.sqrt 2 with hs2_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    set Cfun := 2 * Cm / (s * s2) with hCfun_def
    set Cderiv := s2 * s * Cm + Cfun with hCderiv_def
    set C := max Cfun Cderiv with hC_def
    have hCfun_pos : 0 < Cfun := by positivity
    have hfun_bound : ∀ x : ℝ, ‖hermiteFunction (m + 1) x‖ ≤
        Cfun * (1 + |x|) ^ (m + 1) * Real.exp (-(1/4) * x ^ 2) := by
      intro x
      show ‖hermiteFunction (m + 1) x‖ ≤ _
      simp only [hermiteFunction]
      unfold creationOp positionOp momentumOp
      simp only [Complex.real_smul]
      rw [I_neg_I_mul, norm_mul, norm_mul, norm_ofReal_eq, norm_ofReal_eq,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / s),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / s2)]
      have h_poly : |x| * (1 + |x|) ^ m + (1 + |x|) ^ (m + 1) ≤
          2 * (1 + |x|) ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [abs_nonneg x, pow_nonneg (show (0:ℝ) ≤ 1 + |x| from by positivity) m,
          mul_le_mul_of_nonneg_right (show |x| ≤ 1 + |x| from le_add_of_nonneg_left one_pos.le)
            (pow_nonneg (show (0:ℝ) ≤ 1 + |x| from by positivity) m)]
      calc 1 / s * (1 / s2 * ‖(↑x : ℂ) * hermiteFunction m x -
              deriv (hermiteFunction m) x‖)
          ≤ 1 / s * (1 / s2 * (|x| * ‖hermiteFunction m x‖ +
              ‖deriv (hermiteFunction m) x‖)) := by
            gcongr
            calc ‖(↑x : ℂ) * hermiteFunction m x - deriv (hermiteFunction m) x‖
                ≤ ‖(↑x : ℂ) * hermiteFunction m x‖ + ‖deriv (hermiteFunction m) x‖ :=
                  norm_sub_le _ _
              _ = |x| * ‖hermiteFunction m x‖ + ‖deriv (hermiteFunction m) x‖ := by
                  rw [norm_mul, norm_ofReal_eq]
        _ ≤ 1 / s * (1 / s2 * (|x| * (Cm * (1 + |x|) ^ m * Real.exp (-(1/4) * x ^ 2)) +
              Cm * (1 + |x|) ^ (m + 1) * Real.exp (-(1/4) * x ^ 2))) := by
            gcongr
            · exact hfm x
            · exact hdm x
        _ = 1 / (s * s2) * Cm * (|x| * (1 + |x|) ^ m + (1 + |x|) ^ (m + 1)) *
              Real.exp (-(1/4) * x ^ 2) := by ring
        _ ≤ 1 / (s * s2) * Cm * (2 * (1 + |x|) ^ (m + 1)) *
              Real.exp (-(1/4) * x ^ 2) := by gcongr
        _ = Cfun * (1 + |x|) ^ (m + 1) * Real.exp (-(1/4) * x ^ 2) := by
            rw [hCfun_def]; ring
    have hderiv_rel : ∀ x : ℝ, deriv (hermiteFunction (m + 1)) x =
        ↑(s2 * s) * hermiteFunction m x - (↑x : ℂ) * hermiteFunction (m + 1) x := by
      intro x
      have h_ann := annihilationOp_hermiteFunction_succ' m x
      simp only [annihilationOp, positionOp, momentumOp, Complex.real_smul] at h_ann
      rw [I_neg_I_mul] at h_ann
      have h12_ne : (↑(1 / s2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have h1 : (↑x : ℂ) * hermiteFunction (m + 1) x + deriv (hermiteFunction (m + 1)) x =
          (↑(1 / s2) : ℂ)⁻¹ * (↑(Real.sqrt (↑(m + 1) : ℝ)) * hermiteFunction m x) := by
        rw [← h_ann, ← mul_assoc, inv_mul_cancel₀ h12_ne, one_mul]
      have h2 : (↑(1 / s2) : ℂ)⁻¹ = ↑s2 := by
        rw [one_div, Complex.ofReal_inv, inv_inv]
      rw [h2] at h1
      have h3 : ↑s2 * (↑(Real.sqrt (↑(m + 1) : ℝ)) * hermiteFunction m x) =
          ↑(s2 * s) * hermiteFunction m x := by
        simp only [hs_def]; push_cast; ring
      rw [h3] at h1
      linear_combination h1
    refine ⟨C, lt_max_of_lt_left hCfun_pos, ?_, ?_⟩
    ·
      intro x
      calc ‖hermiteFunction (m + 1) x‖
          ≤ Cfun * (1 + |x|) ^ (m + 1) * Real.exp (-(1 / 4) * x ^ 2) := hfun_bound x
        _ ≤ C * (1 + |x|) ^ (m + 1) * Real.exp (-(1 / 4) * x ^ 2) := by
            gcongr; exact le_max_left _ _
    ·
      intro x
      rw [hderiv_rel]
      calc ‖↑(s2 * s) * hermiteFunction m x - (↑x : ℂ) * hermiteFunction (m + 1) x‖
          ≤ ‖↑(s2 * s) * hermiteFunction m x‖ + ‖(↑x : ℂ) * hermiteFunction (m + 1) x‖ :=
            norm_sub_le _ _
        _ = s2 * s * ‖hermiteFunction m x‖ + |x| * ‖hermiteFunction (m + 1) x‖ := by
            rw [norm_mul, norm_mul, norm_ofReal_eq, norm_ofReal_eq,
                abs_of_nonneg (by positivity : 0 ≤ s2 * s)]
        _ ≤ s2 * s * (Cm * (1 + |x|) ^ m * Real.exp (-(1/4) * x ^ 2)) +
              |x| * (Cfun * (1 + |x|) ^ (m + 1) * Real.exp (-(1/4) * x ^ 2)) := by
            gcongr
            · exact hfm x
            · exact hfun_bound x
        _ = (s2 * s * Cm * (1 + |x|) ^ m +
              |x| * Cfun * (1 + |x|) ^ (m + 1)) * Real.exp (-(1/4) * x ^ 2) := by ring
        _ ≤ (s2 * s * Cm + Cfun) * (1 + |x|) ^ (m + 1 + 1) * Real.exp (-(1/4) * x ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have h1x : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg _)
            have hax : |x| ≤ 1 + |x| := le_add_of_nonneg_left one_pos.le
            have hpow_pos : 0 ≤ (1 + |x|) ^ m := by positivity
            have hpow1_pos : 0 ≤ (1 + |x|) ^ (m + 1) := by positivity
            have lhs_eq : s2 * s * Cm * (1 + |x|) ^ m +
                |x| * Cfun * (1 + |x|) ^ (m + 1) =
                s2 * s * Cm * (1 + |x|) ^ m +
                |x| * Cfun * ((1 + |x|) ^ m * (1 + |x|)) := by
              rw [pow_succ]
            rw [lhs_eq]
            have rhs_eq : (s2 * s * Cm + Cfun) * (1 + |x|) ^ (m + 1 + 1) =
                (s2 * s * Cm + Cfun) * ((1 + |x|) ^ m * (1 + |x|) * (1 + |x|)) := by
              rw [show m + 1 + 1 = m + 2 from by omega, pow_succ, pow_succ]
            rw [rhs_eq]
            have h_factor : (s2 * s * Cm + Cfun) * ((1 + |x|) ^ m * (1 + |x|) * (1 + |x|)) =
                (1 + |x|) ^ m * ((s2 * s * Cm + Cfun) * ((1 + |x|) * (1 + |x|))) := by ring
            rw [h_factor]
            have l_factor : s2 * s * Cm * (1 + |x|) ^ m +
                |x| * Cfun * ((1 + |x|) ^ m * (1 + |x|)) =
                (1 + |x|) ^ m * (s2 * s * Cm + |x| * Cfun * (1 + |x|)) := by ring
            rw [l_factor]
            apply mul_le_mul_of_nonneg_left _ hpow_pos
            nlinarith [sq_nonneg (1 + |x|), sq_abs x,
              mul_le_mul_of_nonneg_right hax (mul_nonneg hCfun_pos.le (by positivity : 0 ≤ 1 + |x|)),
              mul_nonneg (mul_nonneg hs2_pos.le hs_pos.le) hCm.le,
              mul_self_nonneg (1 + |x|)]
        _ = Cderiv * (1 + |x|) ^ (m + 1 + 1) * Real.exp (-(1/4) * x ^ 2) := by
            rw [hCderiv_def]
        _ ≤ C * (1 + |x|) ^ (m + 1 + 1) * Real.exp (-(1/4) * x ^ 2) := by
            gcongr; exact le_max_right _ _

private theorem hermiteFunction_product_integrable (m n : ℕ) :
    MeasureTheory.Integrable
      (fun x : ℝ => hermiteFunction m x * hermiteFunction n x) := by
  obtain ⟨Cm, hCm, hbm, _⟩ := hermiteFunction_gaussian_envelope m
  obtain ⟨Cn, hCn, hbn, _⟩ := hermiteFunction_gaussian_envelope n
  apply gaussian_bound_integrable (by norm_num : (0:ℝ) < 1/2)
    (N := m + n) (C := Cm * Cn)
  · intro x
    calc ‖hermiteFunction m x * hermiteFunction n x‖
        = ‖hermiteFunction m x‖ * ‖hermiteFunction n x‖ := norm_mul _ _
      _ ≤ (Cm * (1 + |x|) ^ m * Real.exp (-(1/4) * x ^ 2)) *
          (Cn * (1 + |x|) ^ n * Real.exp (-(1/4) * x ^ 2)) :=
        mul_le_mul (hbm x) (hbn x) (norm_nonneg _) (by positivity)
      _ = Cm * Cn * ((1 + |x|) ^ m * (1 + |x|) ^ n) *
          (Real.exp (-(1/4) * x ^ 2) * Real.exp (-(1/4) * x ^ 2)) := by ring
      _ = Cm * Cn * (1 + |x|) ^ (m + n) * Real.exp (-(1/2) * x ^ 2) := by
          rw [pow_add, ← Real.exp_add]; ring_nf
  · exact ((hermiteFunction_smooth m).continuous.aestronglyMeasurable.mul
      (hermiteFunction_smooth n).continuous.aestronglyMeasurable)

private theorem hermiteFunction_deriv_product_integrable (m n : ℕ) :
    MeasureTheory.Integrable
      (fun x : ℝ => hermiteFunction m x * deriv (hermiteFunction n) x) := by
  obtain ⟨Cm, hCm, hbm, _⟩ := hermiteFunction_gaussian_envelope m
  obtain ⟨Cn, hCn, _, hdbn⟩ := hermiteFunction_gaussian_envelope n
  apply gaussian_bound_integrable (by norm_num : (0:ℝ) < 1/2)
    (N := m + n + 1) (C := Cm * Cn)
  · intro x
    calc ‖hermiteFunction m x * deriv (hermiteFunction n) x‖
        = ‖hermiteFunction m x‖ * ‖deriv (hermiteFunction n) x‖ := norm_mul _ _
      _ ≤ (Cm * (1 + |x|) ^ m * Real.exp (-(1/4) * x ^ 2)) *
          (Cn * (1 + |x|) ^ (n + 1) * Real.exp (-(1/4) * x ^ 2)) :=
        mul_le_mul (hbm x) (hdbn x) (norm_nonneg _) (by positivity)
      _ = Cm * Cn * ((1 + |x|) ^ m * (1 + |x|) ^ (n + 1)) *
          (Real.exp (-(1/4) * x ^ 2) * Real.exp (-(1/4) * x ^ 2)) := by ring
      _ = Cm * Cn * (1 + |x|) ^ (m + n + 1) * Real.exp (-(1/2) * x ^ 2) := by
          rw [show m + n + 1 = m + (n + 1) from by omega]
          rw [pow_add, ← Real.exp_add]; ring_nf
  · exact ((hermiteFunction_smooth m).continuous.aestronglyMeasurable.mul
      ((contDiff_infty.mp (hermiteFunction_smooth n) 1).continuous_deriv le_rfl).aestronglyMeasurable)

private theorem hermiteFunction_deriv_product_integrable' (m n : ℕ) :
    MeasureTheory.Integrable
      (fun x : ℝ => deriv (hermiteFunction m) x * hermiteFunction n x) := by
  obtain ⟨Cm, hCm, _, hdbm⟩ := hermiteFunction_gaussian_envelope m
  obtain ⟨Cn, hCn, hbn, _⟩ := hermiteFunction_gaussian_envelope n
  apply gaussian_bound_integrable (by norm_num : (0:ℝ) < 1/2)
    (N := m + n + 1) (C := Cm * Cn)
  · intro x
    calc ‖deriv (hermiteFunction m) x * hermiteFunction n x‖
        = ‖deriv (hermiteFunction m) x‖ * ‖hermiteFunction n x‖ := norm_mul _ _
      _ ≤ (Cm * (1 + |x|) ^ (m + 1) * Real.exp (-(1/4) * x ^ 2)) *
          (Cn * (1 + |x|) ^ n * Real.exp (-(1/4) * x ^ 2)) :=
        mul_le_mul (hdbm x) (hbn x) (norm_nonneg _) (by positivity)
      _ = Cm * Cn * ((1 + |x|) ^ (m + 1) * (1 + |x|) ^ n) *
          (Real.exp (-(1/4) * x ^ 2) * Real.exp (-(1/4) * x ^ 2)) := by ring
      _ = Cm * Cn * (1 + |x|) ^ (m + n + 1) * Real.exp (-(1/2) * x ^ 2) := by
          rw [show m + n + 1 = m + 1 + n from by omega]
          rw [pow_add, ← Real.exp_add]; ring_nf
  · exact (((contDiff_infty.mp (hermiteFunction_smooth m) 1).continuous_deriv le_rfl).aestronglyMeasurable.mul
      (hermiteFunction_smooth n).continuous.aestronglyMeasurable)

private theorem hermiteFunction_x_product_integrable (m n : ℕ) :
    MeasureTheory.Integrable
      (fun x : ℝ => (↑x : ℂ) * hermiteFunction m x * hermiteFunction n x) := by
  obtain ⟨Cm, hCm, hbm, _⟩ := hermiteFunction_gaussian_envelope m
  obtain ⟨Cn, hCn, hbn, _⟩ := hermiteFunction_gaussian_envelope n
  apply gaussian_bound_integrable (by norm_num : (0:ℝ) < 1/2)
    (N := m + n + 1) (C := Cm * Cn)
  · intro x
    have h1 : |x| ≤ 1 + |x| := le_add_of_nonneg_left (by norm_num)
    have hexp : Real.exp (-(1/4) * x ^ 2) * Real.exp (-(1/4) * x ^ 2) =
        Real.exp (-(1/2) * x ^ 2) := by rw [← Real.exp_add]; ring_nf
    have hpow : (1 + |x|) * ((1 + |x|) ^ m * (1 + |x|) ^ n) =
        (1 + |x|) ^ (m + n + 1) := by
      rw [← pow_add, ← pow_succ']
    calc ‖(↑x : ℂ) * hermiteFunction m x * hermiteFunction n x‖
        ≤ ‖(↑x : ℂ) * hermiteFunction m x‖ * ‖hermiteFunction n x‖ := norm_mul_le _ _
      _ ≤ (‖(↑x : ℂ)‖ * ‖hermiteFunction m x‖) * ‖hermiteFunction n x‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = |x| * ‖hermiteFunction m x‖ * ‖hermiteFunction n x‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |x| * (Cm * (1 + |x|) ^ m * Real.exp (-(1/4) * x ^ 2)) *
          (Cn * (1 + |x|) ^ n * Real.exp (-(1/4) * x ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbm x) (abs_nonneg _))
          (hbn x) (norm_nonneg _) (by positivity)
      _ = Cm * Cn * |x| * (1 + |x|) ^ m * (1 + |x|) ^ n *
          (Real.exp (-(1/4) * x ^ 2) * Real.exp (-(1/4) * x ^ 2)) := by ring
      _ = Cm * Cn * |x| * (1 + |x|) ^ m * (1 + |x|) ^ n *
          Real.exp (-(1/2) * x ^ 2) := by rw [hexp]
      _ ≤ Cm * Cn * (1 + |x|) * (1 + |x|) ^ m * (1 + |x|) ^ n *
          Real.exp (-(1/2) * x ^ 2) := by gcongr
      _ = Cm * Cn * ((1 + |x|) * ((1 + |x|) ^ m * (1 + |x|) ^ n)) *
          Real.exp (-(1/2) * x ^ 2) := by ring
      _ = Cm * Cn * (1 + |x|) ^ (m + n + 1) * Real.exp (-(1/2) * x ^ 2) := by rw [hpow]
  · exact ((Complex.ofRealCLM.continuous.mul
      (hermiteFunction_smooth m).continuous).mul
      (hermiteFunction_smooth n).continuous).aestronglyMeasurable

end IntegrabilityInfra

private theorem creation_annihilation_L2_adjoint (m n : ℕ) :
    ∫ x : ℝ, starRingEnd ℂ (hermiteFunction m x) * creationOp (hermiteFunction n) x =
    ∫ x : ℝ, starRingEnd ℂ (annihilationOp (hermiteFunction m) x) * hermiteFunction n x := by
  simp_rw [hermiteFunction_conj, annihilationOp_hermiteFunction_conj]
  simp only [creationOp, annihilationOp, positionOp, momentumOp, Complex.real_smul]
  simp_rw [I_neg_I_mul]
  have h_diff_zero : ∀ x : ℝ,
      hermiteFunction m x *
        (↑(1 / Real.sqrt 2) * (↑x * hermiteFunction n x - deriv (hermiteFunction n) x)) -
      ↑(1 / Real.sqrt 2) * (↑x * hermiteFunction m x + deriv (hermiteFunction m) x) *
        hermiteFunction n x =
      ↑(1 / Real.sqrt 2) * (-(hermiteFunction m x * deriv (hermiteFunction n) x) -
        deriv (hermiteFunction m) x * hermiteFunction n x) := by
    intro x; ring
  suffices h : ∫ x : ℝ, (hermiteFunction m x *
      (↑(1 / Real.sqrt 2) * (↑x * hermiteFunction n x - deriv (hermiteFunction n) x)) -
    ↑(1 / Real.sqrt 2) * (↑x * hermiteFunction m x + deriv (hermiteFunction m) x) *
      hermiteFunction n x) = 0 by
    have hL : MeasureTheory.Integrable (fun x => hermiteFunction m x *
        (↑(1 / Real.sqrt 2) * (↑x * hermiteFunction n x - deriv (hermiteFunction n) x))) := by
      have h1 := hermiteFunction_x_product_integrable m n
      have h2 := hermiteFunction_deriv_product_integrable m n
      rw [show (fun x => hermiteFunction m x *
          (↑(1 / Real.sqrt 2) * (↑x * hermiteFunction n x - deriv (hermiteFunction n) x))) =
        fun x => ↑(1 / Real.sqrt 2) *
          (↑x * hermiteFunction m x * hermiteFunction n x -
           hermiteFunction m x * deriv (hermiteFunction n) x) from by ext; ring]
      exact (h1.sub h2).const_mul _
    have hR : MeasureTheory.Integrable (fun x => ↑(1 / Real.sqrt 2) *
        (↑x * hermiteFunction m x + deriv (hermiteFunction m) x) *
        hermiteFunction n x) := by
      have h1 := hermiteFunction_x_product_integrable m n
      have h2 := hermiteFunction_deriv_product_integrable' m n
      rw [show (fun x => ↑(1 / Real.sqrt 2) *
          (↑x * hermiteFunction m x + deriv (hermiteFunction m) x) *
          hermiteFunction n x) =
        fun x => ↑(1 / Real.sqrt 2) *
          (↑x * hermiteFunction m x * hermiteFunction n x +
           deriv (hermiteFunction m) x * hermiteFunction n x) from by ext; ring]
      exact (h1.add h2).const_mul _
    rwa [MeasureTheory.integral_sub hL hR, sub_eq_zero] at h
  simp_rw [h_diff_zero]
  have h_ibp : ∫ x : ℝ, hermiteFunction m x * deriv (hermiteFunction n) x =
      -(∫ x : ℝ, deriv (hermiteFunction m) x * hermiteFunction n x) :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => ((hermiteFunction_contDiff m (k := 1)).differentiable
        (by decide)).differentiableAt.hasDerivAt)
      (fun x _ => ((hermiteFunction_contDiff n (k := 1)).differentiable
        (by decide)).differentiableAt.hasDerivAt)
      (hermiteFunction_deriv_product_integrable m n)
      (hermiteFunction_deriv_product_integrable' m n)
      (hermiteFunction_product_integrable m n)
  have h_sum_zero : ∫ x : ℝ, (hermiteFunction m x * deriv (hermiteFunction n) x +
      deriv (hermiteFunction m) x * hermiteFunction n x) = 0 := by
    rw [MeasureTheory.integral_add
      (hermiteFunction_deriv_product_integrable m n)
      (hermiteFunction_deriv_product_integrable' m n)]
    rw [h_ibp]; ring
  rw [show (fun x : ℝ => (↑(1 / Real.sqrt 2) : ℂ) *
      (-(hermiteFunction m x * deriv (hermiteFunction n) x) -
        deriv (hermiteFunction m) x * hermiteFunction n x)) =
    fun x => -(↑(1 / Real.sqrt 2) : ℂ) *
      (hermiteFunction m x * deriv (hermiteFunction n) x +
        deriv (hermiteFunction m) x * hermiteFunction n x) from by ext; ring]
  rw [show (fun x => -(↑(1 / Real.sqrt 2) : ℂ) *
      (hermiteFunction m x * deriv (hermiteFunction n) x +
        deriv (hermiteFunction m) x * hermiteFunction n x)) =
    fun x => -((↑(1 / Real.sqrt 2) : ℂ) *
      (hermiteFunction m x * deriv (hermiteFunction n) x +
        deriv (hermiteFunction m) x * hermiteFunction n x)) from by ext; ring]
  rw [MeasureTheory.integral_neg]
  rw [neg_eq_zero]
  have : ∀ x, (↑(1 / Real.sqrt 2) : ℂ) *
      (hermiteFunction m x * deriv (hermiteFunction n) x +
        deriv (hermiteFunction m) x * hermiteFunction n x) =
    (↑(1 / Real.sqrt 2) : ℂ) * (hermiteFunction m x * deriv (hermiteFunction n) x) +
    (↑(1 / Real.sqrt 2) : ℂ) * (deriv (hermiteFunction m) x * hermiteFunction n x) :=
    fun x => mul_add _ _ _
  simp_rw [this]
  rw [MeasureTheory.integral_add
    ((hermiteFunction_deriv_product_integrable m n).const_mul _)
    ((hermiteFunction_deriv_product_integrable' m n).const_mul _)]
  have hf1 : ∫ a, (↑(1 / Real.sqrt 2) : ℂ) *
      (hermiteFunction m a * deriv (hermiteFunction n) a) =
    (↑(1 / Real.sqrt 2) : ℂ) * ∫ a, hermiteFunction m a * deriv (hermiteFunction n) a :=
    MeasureTheory.integral_const_mul _ _
  have hf2 : ∫ a, (↑(1 / Real.sqrt 2) : ℂ) *
      (deriv (hermiteFunction m) a * hermiteFunction n a) =
    (↑(1 / Real.sqrt 2) : ℂ) * ∫ a, deriv (hermiteFunction m) a * hermiteFunction n a :=
    MeasureTheory.integral_const_mul _ _
  rw [hf1, hf2, h_ibp]; ring

private theorem hermiteFunction_succ_eq (n : ℕ) (x : ℝ) :
    hermiteFunction (n + 1) x =
    ↑(1 / Real.sqrt (↑(n + 1) : ℝ)) * creationOp (hermiteFunction n) x := rfl

private theorem hermiteFunction_inner_succ_right (f : ℝ → ℂ) (n : ℕ) :
    (fun x => starRingEnd ℂ (f x) * hermiteFunction (n + 1) x) =
    fun x => ↑(1 / Real.sqrt (↑(n + 1) : ℝ)) *
      (starRingEnd ℂ (f x) * creationOp (hermiteFunction n) x) := by
  ext x; rw [hermiteFunction_succ_eq]; ring

theorem hermiteFunction_orthonormal (m n : ℕ) :
    ∫ x : ℝ, starRingEnd ℂ (hermiteFunction m x) * hermiteFunction n x =
    if m = n then 1 else 0 := by
  suffices h : ∀ m, ∫ x : ℝ, starRingEnd ℂ (hermiteFunction m x) * hermiteFunction n x =
      if m = n then 1 else 0 from h m
  have pull_const : ∀ (c : ℝ) (f : ℝ → ℂ),
      ∫ x : ℝ, (↑c : ℂ) * f x = (↑c : ℂ) * ∫ x : ℝ, f x :=
    fun c f => MeasureTheory.integral_const_mul (↑c : ℂ) f
  have annihilation_vacuum_integral : ∀ (j : ℕ),
      (∫ x : ℝ, starRingEnd ℂ (annihilationOp (hermiteFunction 0) x) *
        hermiteFunction j x) = 0 := by
    intro j
    have : (fun x : ℝ => starRingEnd ℂ (annihilationOp (hermiteFunction 0) x) *
        hermiteFunction j x) = fun _ => 0 := by
      ext x; rw [annihilationOp_vacuum]; simp
    rw [this, MeasureTheory.integral_zero]
  induction n with
  | zero =>
    intro m
    match m with
    | 0 => simp only [↓reduceIte]; exact hermiteFunction_zero_normalized
    | Nat.succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hermiteFunction_inner_comm]
      rw [hermiteFunction_inner_succ_right (hermiteFunction 0) k, pull_const]
      rw [creation_annihilation_L2_adjoint 0 k, annihilation_vacuum_integral, mul_zero]
  | succ j ih_j =>
    intro m
    match m with
    | 0 =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte]
      rw [hermiteFunction_inner_succ_right (hermiteFunction 0) j, pull_const]
      rw [creation_annihilation_L2_adjoint 0 j, annihilation_vacuum_integral, mul_zero]
    | Nat.succ k =>
      simp only [show (k + 1 = j + 1) ↔ (k = j) from by omega]
      rw [hermiteFunction_inner_succ_right (hermiteFunction (k + 1)) j, pull_const]
      rw [creation_annihilation_L2_adjoint (k + 1) j]
      rw [show (fun x : ℝ => starRingEnd ℂ (annihilationOp (hermiteFunction (k + 1)) x) *
          hermiteFunction j x) =
          fun x => ↑(Real.sqrt (↑(k + 1) : ℝ)) *
            (starRingEnd ℂ (hermiteFunction k x) * hermiteFunction j x) from by
        ext x; rw [annihilationOp_hermiteFunction_succ' k, map_mul, Complex.conj_ofReal,
          hermiteFunction_conj]; ring]
      rw [pull_const]
      rw [ih_j k]
      split_ifs with h
      ·
        subst h
        rw [mul_one, ← Complex.ofReal_mul]
        rw [show (1 / Real.sqrt ↑(k + 1)) * Real.sqrt ↑(k + 1) = 1 from by field_simp]
        simp
      ·
        simp

theorem HO_ground_state_energy (ω : ℝ) (hω : 0 < ω) (x : ℝ) :
    HO_Hamiltonian ω hω (hermiteFunction 0) x =
    (ω / 2 : ℂ) * hermiteFunction 0 x := by
  unfold HO_Hamiltonian
  rw [numberOp_vacuum, zero_add]
  ring

theorem HO_energy_eigenstate (ω : ℝ) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    HO_Hamiltonian ω hω (hermiteFunction n) x =
    ((ω : ℂ) * ((n : ℂ) + 1 / 2)) * hermiteFunction n x := by
  unfold HO_Hamiltonian
  rw [hermiteFunction_eigenstate]
  ring

private theorem annihilationOp_add (f g : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    annihilationOp (fun y => f y + g y) x = annihilationOp f x + annihilationOp g x := by
  unfold annihilationOp positionOp momentumOp
  have hd : deriv (fun y => f y + g y) x = deriv f x + deriv g x :=
    (hf.hasDerivAt.add hg.hasDerivAt).deriv
  rw [hd]; simp only [Complex.real_smul]; ring

private theorem annihilationOp_hermiteFunction_succ (n : ℕ) (x : ℝ) :
    annihilationOp (hermiteFunction (n + 1)) x =
    ↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x := by
  simp only [hermiteFunction]
  set c := (↑(1 / Real.sqrt (↑(n + 1) : ℝ)) : ℂ) with hc_def
  rw [show annihilationOp (fun y => c * creationOp (hermiteFunction n) y) x =
      c * annihilationOp (creationOp (hermiteFunction n)) x from
      annihilationOp_const_mul c (creationOp (hermiteFunction n)) x]
  rw [aa_dag_eq (hermiteFunction n) (hermiteFunction_contDiff n)]
  rw [hermiteFunction_eigenstate]
  have h_pos : (0 : ℝ) < (↑(n + 1) : ℝ) := by positivity
  have h_sqrt_ne : Real.sqrt (↑(n + 1) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr h_pos
  have h_key : (1 / Real.sqrt (↑(n + 1) : ℝ)) * (↑(n + 1) : ℝ) = Real.sqrt (↑(n + 1) : ℝ) := by
    rw [one_div, inv_mul_eq_div, div_eq_iff h_sqrt_ne, ← sq]
    exact (Real.sq_sqrt h_pos.le).symm
  have h_key_C : c * ((↑n : ℂ) + 1) = ↑(Real.sqrt (↑(n + 1) : ℝ)) := by
    rw [hc_def]
    rw [show (↑n : ℂ) + 1 = ↑((↑(n + 1) : ℕ) : ℝ) from by push_cast; ring]
    rw [← Complex.ofReal_mul]
    exact congrArg _ h_key
  have : c * (↑n * hermiteFunction n x + hermiteFunction n x) =
      c * (↑n + 1) * hermiteFunction n x := by ring
  rw [this, h_key_C]

private theorem annihilationOp_hermiteFunction_succ_fun (n : ℕ) :
    annihilationOp (hermiteFunction (n + 1)) =
    fun x => ↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x :=
  funext fun x => annihilationOp_hermiteFunction_succ n x

theorem hermiteFunction_three_term_succ (n : ℕ) (x : ℝ) :
    ↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x +
    ↑(Real.sqrt (↑(n + 2) : ℝ)) * hermiteFunction (n + 2) x =
    ↑(Real.sqrt 2) * ↑x * hermiteFunction (n + 1) x := by
  have ha : annihilationOp (hermiteFunction (n + 1)) x =
      ↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x :=
    annihilationOp_hermiteFunction_succ n x
  have had : creationOp (hermiteFunction (n + 1)) x =
      ↑(Real.sqrt (↑(n + 2) : ℝ)) * hermiteFunction (n + 2) x := by
    have h_sqrt_ne : (↑(Real.sqrt (↑(n + 2) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < ↑(n+2))).ne'
    have hdef : hermiteFunction (n + 2) x =
        ↑(1 / Real.sqrt (↑(n + 2) : ℝ)) * creationOp (hermiteFunction (n + 1)) x := by
      change hermiteFunction (n + 1 + 1) x = _; rfl
    rw [hdef, ← mul_assoc, ← Complex.ofReal_mul,
        show Real.sqrt ↑(n + 2) * (1 / Real.sqrt ↑(n + 2)) = 1 from by field_simp,
        Complex.ofReal_one, one_mul]
  have h_sum : annihilationOp (hermiteFunction (n + 1)) x +
      creationOp (hermiteFunction (n + 1)) x =
      ↑(Real.sqrt 2) * ↑x * hermiteFunction (n + 1) x := by
    unfold annihilationOp creationOp positionOp momentumOp
    simp only [Complex.real_smul]
    set ψ := hermiteFunction (n + 1) x
    set ψ' := deriv (hermiteFunction (n + 1)) x
    have hc : (↑(1 / Real.sqrt 2) : ℂ) = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
      rw [Complex.ofReal_div, Complex.ofReal_one, one_div]
    have hsq2_sq : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_cast
    have hsq2_ne : (↑(Real.sqrt 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    rw [hc]
    have key : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑x * ψ + Complex.I * (-Complex.I * ψ')) +
        (↑(Real.sqrt 2))⁻¹ * (↑x * ψ - Complex.I * (-Complex.I * ψ')) =
        (↑(Real.sqrt 2))⁻¹ * 2 * (↑x * ψ) := by ring
    rw [key, show (↑(Real.sqrt 2) : ℂ)⁻¹ * 2 = ↑(Real.sqrt 2) from by
      rw [show (2 : ℂ) = ↑(Real.sqrt 2) * ↑(Real.sqrt 2) from hsq2_sq.symm]
      rw [inv_mul_cancel_left₀ hsq2_ne]]
    ring
  rw [ha, had] at h_sum
  linear_combination h_sum

noncomputable def coherentState (α : ℂ) : ℝ → ℂ :=
  fun x => Complex.exp (-(Complex.normSq α / 2 : ℂ)) *
    ∑' (n : ℕ), (α ^ n / ↑(Real.sqrt (↑(Nat.factorial n) : ℝ))) * hermiteFunction n x

private noncomputable def csCoeff (α : ℂ) (n : ℕ) : ℂ :=
  α ^ n / ↑(Real.sqrt (↑(Nat.factorial n) : ℝ))

private noncomputable def csInnerSeries (α : ℂ) (x : ℝ) : ℂ :=
  ∑' (n : ℕ), csCoeff α n * hermiteFunction n x

private theorem coherentState_eq (α : ℂ) (x : ℝ) :
    coherentState α x = Complex.exp (-(Complex.normSq α / 2 : ℂ)) * csInnerSeries α x := by
  unfold coherentState csInnerSeries csCoeff
  rfl

private theorem csCoeff_hermiteFunction_differentiable (α : ℂ) (n : ℕ) :
    Differentiable ℝ (fun x => csCoeff α n * hermiteFunction n x) := by
  exact (hermiteFunction_contDiff n (k := 1)).differentiable (by decide) |>.const_mul _

theorem hermiteFunction_succ_deriv (n : ℕ) (x : ℝ) :
    deriv (hermiteFunction (n + 1)) x =
    ↑(Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x -
    (↑x : ℂ) * hermiteFunction (n + 1) x := by
  have h_ann := annihilationOp_hermiteFunction_succ' n x
  simp only [annihilationOp, positionOp, momentumOp, Complex.real_smul] at h_ann
  rw [I_neg_I_mul] at h_ann
  have h12_ne : (↑(1 / Real.sqrt 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 : (↑x : ℂ) * hermiteFunction (n + 1) x + deriv (hermiteFunction (n + 1)) x =
      (↑(1 / Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x) := by
    rw [← h_ann, ← mul_assoc, inv_mul_cancel₀ h12_ne, one_mul]
  have h2 : (↑(1 / Real.sqrt 2) : ℂ)⁻¹ = ↑(Real.sqrt 2) := by
    rw [one_div, Complex.ofReal_inv, inv_inv]
  rw [h2] at h1
  have h3 : ↑(Real.sqrt 2) * (↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x) =
      ↑(Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x := by
    push_cast; ring
  rw [h3] at h1
  linear_combination h1

private theorem hermiteFunction_deriv_neighbors (n : ℕ) (x : ℝ) :
    2 * deriv (hermiteFunction (n + 1)) x =
    ↑(Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x -
    ↑(Real.sqrt 2 * Real.sqrt (↑(n + 2) : ℝ)) * hermiteFunction (n + 2) x := by
  have h_deriv := hermiteFunction_succ_deriv n x
  have h_3term := hermiteFunction_three_term_succ n x
  have hs1 : (↑(Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) : ℂ) =
      ↑(Real.sqrt 2) * ↑(Real.sqrt (↑(n + 1) : ℝ)) := by
    rw [Complex.ofReal_mul]
  have hs2 : (↑(Real.sqrt 2 * Real.sqrt (↑(n + 2) : ℝ)) : ℂ) =
      ↑(Real.sqrt 2) * ↑(Real.sqrt (↑(n + 2) : ℝ)) := by
    rw [Complex.ofReal_mul]
  rw [hs1, hs2] at ⊢
  rw [hs1] at h_deriv
  have hsq : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    push_cast; ring
  rw [h_deriv]
  suffices h : ↑(Real.sqrt 2) * ↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x +
      ↑(Real.sqrt 2) * ↑(Real.sqrt (↑(n + 2) : ℝ)) * hermiteFunction (n + 2) x =
      2 * ((↑x : ℂ) * hermiteFunction (n + 1) x) by linear_combination h
  calc ↑(Real.sqrt 2) * ↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x +
      ↑(Real.sqrt 2) * ↑(Real.sqrt (↑(n + 2) : ℝ)) * hermiteFunction (n + 2) x
      = ↑(Real.sqrt 2) * (↑(Real.sqrt (↑(n + 1) : ℝ)) * hermiteFunction n x +
          ↑(Real.sqrt (↑(n + 2) : ℝ)) * hermiteFunction (n + 2) x) := by ring
    _ = ↑(Real.sqrt 2) * (↑(Real.sqrt 2) * ↑x * hermiteFunction (n + 1) x) := by
        rw [h_3term]
    _ = (↑(Real.sqrt 2) * ↑(Real.sqrt 2)) * ((↑x : ℂ) * hermiteFunction (n + 1) x) := by ring
    _ = 2 * ((↑x : ℂ) * hermiteFunction (n + 1) x) := by rw [hsq]

private theorem integral_sq_exp_neg_sq :
    ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
  open MeasureTheory in
  have h_int : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2)) := by
    have h1 := integrable_rpow_mul_exp_neg_mul_sq one_pos
        (show (-1 : ℝ) < 2 by norm_num)
    refine h1.congr (ae_of_all _ (fun x => ?_))
    show x ^ (↑(2 : ℕ) : ℝ) * Real.exp (-1 * x ^ 2) =
        x ^ 2 * Real.exp (-x ^ 2)
    rw [Real.rpow_natCast]; ring
  have h_split : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) =
      (∫ x in Set.Iic (0:ℝ), x ^ 2 * Real.exp (-x ^ 2)) +
      (∫ x in Set.Ioi (0:ℝ), x ^ 2 * Real.exp (-x ^ 2)) :=
    (intervalIntegral.integral_Iic_add_Ioi
      h_int.integrableOn h_int.integrableOn).symm
  have h_sym : ∫ x in Set.Iic (0:ℝ), x ^ 2 * Real.exp (-x ^ 2) =
      ∫ x in Set.Ioi (0:ℝ), x ^ 2 * Real.exp (-x ^ 2) := by
    have key := integral_comp_neg_Ioi (0:ℝ)
        (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2))
    simp only [neg_zero, Even.neg_pow even_two, neg_sq] at key
    exact key.symm
  rw [h_split, h_sym, ← two_mul]
  have h_half : ∫ x in Set.Ioi (0:ℝ), x ^ 2 * Real.exp (-x ^ 2) =
      1 / 2 * Real.Gamma (3 / 2) := by
    have h := integral_rpow_mul_exp_neg_rpow (show (0:ℝ) < 2 by norm_num)
        (show (-1:ℝ) < 2 by norm_num)
    simp only [show (2 + 1) / 2 = (3:ℝ) / 2 by norm_num,
        Real.rpow_ofNat] at h
    exact h
  have h_gamma : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    have h32 : (3:ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
        Real.Gamma_one_half_eq]
    ring
  rw [h_half, h_gamma]; ring

private theorem hermiteFunction_deriv_L2_sq (n : ℕ) :
    ∫ x : ℝ, starRingEnd ℂ (deriv (hermiteFunction n) x) *
      deriv (hermiteFunction n) x =
    ↑((2 * ↑n + 1 : ℝ) / 2) := by
  open MeasureTheory in
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have h_eq : (fun x : ℝ =>
        starRingEnd ℂ (deriv (hermiteFunction 0) x) *
        deriv (hermiteFunction 0) x) =
        (fun x : ℝ => (↑x : ℂ) ^ 2 *
        (starRingEnd ℂ (hermiteFunction 0 x) *
          hermiteFunction 0 x)) := by
      ext x
      rw [hermiteFunction_zero_deriv]
      simp only [map_mul, map_neg, Complex.conj_ofReal,
          hermiteFunction_conj]
      ring
    rw [h_eq]
    simp_rw [hermiteFunction_zero_normSq]
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have : (fun x : ℝ =>
        (↑(x ^ 2 * (Real.pi ^ (-(1:ℝ)/2) *
        Real.exp (-x^2))) : ℂ)) =
        (fun x : ℝ =>
        (↑(Real.pi ^ (-(1:ℝ)/2) *
        (x ^ 2 * Real.exp (-x^2))) : ℂ)) := by
      ext x; congr 1; ring
    rw [this, show (∫ x : ℝ,
        (↑(Real.pi ^ (-(1:ℝ)/2) * (x ^ 2 * Real.exp (-x^2))) : ℂ)) =
        ↑(∫ x : ℝ, Real.pi ^ (-(1:ℝ)/2) *
        (x ^ 2 * Real.exp (-x^2)))
      from integral_ofReal]
    congr 1
    rw [integral_const_mul, integral_sq_exp_neg_sq]
    rw [Real.sqrt_eq_rpow]
    rw [show Real.pi ^ (-(1:ℝ)/2) * (Real.pi ^ ((1:ℝ)/2) / 2) =
        Real.pi ^ (-(1:ℝ)/2) * Real.pi ^ ((1:ℝ)/2) / 2 from by ring]
    rw [← Real.rpow_add Real.pi_pos]
    norm_num
  | succ k ih =>
    set c₁ := Real.sqrt 2 * Real.sqrt (↑(k + 1) : ℝ)
    set c₂ := Real.sqrt 2 * Real.sqrt (↑(k + 2) : ℝ)
    have h_integrand : ∀ x, 4 *
        (starRingEnd ℂ (deriv (hermiteFunction (k + 1)) x) *
        deriv (hermiteFunction (k + 1)) x) =
        (↑c₁)^2 * (hermiteFunction k x * hermiteFunction k x) +
        (↑c₂)^2 * (hermiteFunction (k + 2) x *
          hermiteFunction (k + 2) x) -
        2 * (↑c₁) * (↑c₂) * (hermiteFunction k x *
          hermiteFunction (k + 2) x) := by
      intro x
      have hdn := hermiteFunction_deriv_neighbors k x
      have hconj : starRingEnd ℂ (deriv (hermiteFunction (k+1)) x) =
          deriv (hermiteFunction (k+1)) x := by
        have h_half : deriv (hermiteFunction (k+1)) x =
            (↑c₁ * hermiteFunction k x -
            ↑c₂ * hermiteFunction (k+2) x) / 2 := by
          have h2ne : (2:ℂ) ≠ 0 := by norm_num
          rw [eq_div_iff h2ne]
          linear_combination hdn
        rw [h_half]
        simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal,
            hermiteFunction_conj, map_ofNat]
      rw [hconj]
      have : deriv (hermiteFunction (k + 1)) x =
          (↑c₁ * hermiteFunction k x -
            ↑c₂ * hermiteFunction (k + 2) x) / 2 := by
        have h2ne : (2:ℂ) ≠ 0 := by norm_num
        rw [eq_div_iff h2ne]
        linear_combination hdn
      rw [this]; ring
    have h_eq2 : (fun x : ℝ =>
        starRingEnd ℂ (deriv (hermiteFunction (k+1)) x) *
        deriv (hermiteFunction (k+1)) x) =
        (fun x : ℝ =>
        (↑c₁)^2 / 4 * (starRingEnd ℂ (hermiteFunction k x) *
          hermiteFunction k x) +
        (↑c₂)^2 / 4 * (starRingEnd ℂ (hermiteFunction (k+2) x) *
          hermiteFunction (k+2) x) -
        (↑c₁) * (↑c₂) / 2 * (starRingEnd ℂ (hermiteFunction k x) *
          hermiteFunction (k+2) x)) := by
      ext x
      have h4 := h_integrand x
      rw [hermiteFunction_conj k, hermiteFunction_conj (k+2)]
      linear_combination (1 / 4) * h4
    simp_rw [h_eq2, hermiteFunction_conj]
    set f₁ := fun x : ℝ => (↑c₁ : ℂ)^2 / 4 *
        (hermiteFunction k x * hermiteFunction k x) with hf₁_def
    set f₂ := fun x : ℝ => (↑c₂ : ℂ)^2 / 4 *
        (hermiteFunction (k+2) x * hermiteFunction (k+2) x) with hf₂_def
    set f₃ := fun x : ℝ => (↑c₁ : ℂ) * (↑c₂) / 2 *
        (hermiteFunction k x * hermiteFunction (k+2) x) with hf₃_def
    have hi₁ : Integrable f₁ :=
      (hermiteFunction_product_integrable k k).const_mul _
    have hi₂ : Integrable f₂ :=
      (hermiteFunction_product_integrable (k+2) (k+2)).const_mul _
    have hi₃ : Integrable f₃ :=
      (hermiteFunction_product_integrable k (k+2)).const_mul _
    have hdist : ∫ x, f₁ x + f₂ x - f₃ x =
        (∫ x, f₁ x) + ((∫ x, f₂ x) - (∫ x, f₃ x)) := by
      rw [show (fun x => f₁ x + f₂ x - f₃ x) =
        (fun x => (f₁ + f₂) x - f₃ x) from rfl,
        integral_sub (hi₁.add hi₂) hi₃,
        show ∫ a, (f₁ + f₂) a = (∫ a, f₁ a) + (∫ a, f₂ a)
        from integral_add hi₁ hi₂]
      ring
    rw [hdist]
    simp only [hf₁_def, hf₂_def, hf₃_def]
    have rw_kk : (fun x : ℝ => (↑c₁ : ℂ) ^ 2 / 4 *
        (hermiteFunction k x * hermiteFunction k x)) =
        (fun x : ℝ => (↑c₁ : ℂ) ^ 2 / 4 *
        (starRingEnd ℂ (hermiteFunction k x) *
        hermiteFunction k x)) := by
      ext x; rw [hermiteFunction_conj]
    have rw_k2k2 : (fun x : ℝ => (↑c₂ : ℂ) ^ 2 / 4 *
        (hermiteFunction (k + 2) x *
        hermiteFunction (k + 2) x)) =
        (fun x : ℝ => (↑c₂ : ℂ) ^ 2 / 4 *
        (starRingEnd ℂ (hermiteFunction (k + 2) x) *
        hermiteFunction (k + 2) x)) := by
      ext x; rw [hermiteFunction_conj]
    have rw_kk2 : (fun x : ℝ => (↑c₁ : ℂ) * ↑c₂ / 2 *
        (hermiteFunction k x *
        hermiteFunction (k + 2) x)) =
        (fun x : ℝ => (↑c₁ : ℂ) * ↑c₂ / 2 *
        (starRingEnd ℂ (hermiteFunction k x) *
        hermiteFunction (k + 2) x)) := by
      ext x; rw [hermiteFunction_conj]
    rw [rw_kk, rw_k2k2, rw_kk2]
    rw [show (∫ x : ℝ, (↑c₁ : ℂ) ^ 2 / 4 *
        (starRingEnd ℂ (hermiteFunction k x) *
        hermiteFunction k x)) =
        (↑c₁ : ℂ) ^ 2 / 4 *
        ∫ x : ℝ, starRingEnd ℂ (hermiteFunction k x) *
        hermiteFunction k x from
      integral_const_mul _ _]
    rw [show (∫ x : ℝ, (↑c₂ : ℂ) ^ 2 / 4 *
        (starRingEnd ℂ (hermiteFunction (k + 2) x) *
        hermiteFunction (k + 2) x)) =
        (↑c₂ : ℂ) ^ 2 / 4 *
        ∫ x : ℝ, starRingEnd ℂ (hermiteFunction (k + 2) x) *
        hermiteFunction (k + 2) x from
      integral_const_mul _ _]
    rw [show (∫ x : ℝ, (↑c₁ : ℂ) * ↑c₂ / 2 *
        (starRingEnd ℂ (hermiteFunction k x) *
        hermiteFunction (k + 2) x)) =
        (↑c₁ : ℂ) * ↑c₂ / 2 *
        ∫ x : ℝ, starRingEnd ℂ (hermiteFunction k x) *
        hermiteFunction (k + 2) x from
      integral_const_mul _ _]
    rw [hermiteFunction_orthonormal k k,
        hermiteFunction_orthonormal (k + 2) (k + 2),
        hermiteFunction_orthonormal k (k + 2)]
    have hkne : k ≠ k + 2 := by omega
    simp only [hkne, ↓reduceIte, mul_one,
        mul_zero, sub_zero]
    have hsq₁ : c₁ ^ 2 = 2 * (↑(k + 1) : ℝ) := by
      simp only [c₁, mul_pow]
      rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2),
          Real.sq_sqrt
            (by positivity : (0:ℝ) ≤ (↑(k + 1) : ℝ))]
    have hsq₂ : c₂ ^ 2 = 2 * (↑(k + 2) : ℝ) := by
      simp only [c₂, mul_pow]
      rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2),
          Real.sq_sqrt
            (by positivity : (0:ℝ) ≤ (↑(k + 2) : ℝ))]
    have hlift₁ : (↑c₁ : ℂ) ^ 2 = ↑(c₁ ^ 2) := by
      push_cast; ring
    have hlift₂ : (↑c₂ : ℂ) ^ 2 = ↑(c₂ ^ 2) := by
      push_cast; ring
    rw [hlift₁, hlift₂, hsq₁, hsq₂]
    push_cast
    ring

private theorem hermiteFunction_norm_sq_tendsto_atTop_zero (n : ℕ) :
    Filter.Tendsto (fun t => ‖hermiteFunction n t‖ ^ 2) Filter.atTop (nhds 0) := by
  set φ := hermiteFunction n with hφ_def
  obtain ⟨C, hC_pos, hf_bound, _hdf_bound⟩ := hermiteFunction_gaussian_envelope n
  have h_exp_neg_tendsto : Filter.Tendsto (fun t : ℝ => Real.exp (-(1/2) * t)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => -(1/2) * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (show (-(1/2) : ℝ) < 0 by norm_num)
    exact Real.tendsto_exp_atBot.comp h1
  have h_poly_gauss_n :
      Filter.Tendsto (fun t : ℝ => t ^ ((n : ℕ) : ℝ) * Real.exp (-(1/4) * t^2)) Filter.atTop (nhds 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (by norm_num : (0:ℝ) < 1/4) ((n : ℕ) : ℝ)).tendsto_zero_of_tendsto h_exp_neg_tendsto
  have h_poly_gauss_nat :
      Filter.Tendsto (fun t : ℝ => (t ^ n : ℝ) * Real.exp (-(1/4) * t^2)) Filter.atTop (nhds 0) := by
    apply h_poly_gauss_n.congr'
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _ht
    rw [Real.rpow_natCast]
  have h_env_upper_tendsto :
      Filter.Tendsto (fun t : ℝ => C * (2 : ℝ)^n * (t^n) * Real.exp (-(1/4) * t^2))
        Filter.atTop (nhds 0) := by
    have := h_poly_gauss_nat.const_mul (C * (2 : ℝ)^n)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have h_env_bound_eventually :
      ∀ᶠ t in Filter.atTop,
        ‖φ t‖ ≤ C * (2 : ℝ)^n * (t^n) * Real.exp (-(1/4) * t^2) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have h_abs : |t| = t := abs_of_nonneg (by linarith)
    have h_env := hf_bound t
    have h_one_le : (1 + |t|) ≤ 2 * t := by rw [h_abs]; linarith
    have h_1t_nn : (0 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have h_pow_le : (1 + |t|) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ h_1t_nn h_one_le n
    have h_exp_nn : (0 : ℝ) ≤ Real.exp (-(1/4) * t^2) := (Real.exp_pos _).le
    have h_C_nn : (0 : ℝ) ≤ C := hC_pos.le
    have h_bound_step :
        C * (1 + |t|)^n * Real.exp (-(1/4) * t^2) ≤
        C * (2 * t)^n * Real.exp (-(1/4) * t^2) := by
      apply mul_le_mul_of_nonneg_right _ h_exp_nn
      exact mul_le_mul_of_nonneg_left h_pow_le h_C_nn
    have h_rewrite :
        C * (2 * t)^n * Real.exp (-(1/4) * t^2) =
        C * (2 : ℝ)^n * t^n * Real.exp (-(1/4) * t^2) := by
      rw [mul_pow]; ring
    linarith [h_bound_step, h_env, h_rewrite.symm ▸ h_bound_step]
  have h_norm_tendsto : Filter.Tendsto (fun t => ‖φ t‖) Filter.atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun t => norm_nonneg _))
      h_env_bound_eventually h_env_upper_tendsto
  have := h_norm_tendsto.pow 2
  simpa using this

private theorem hermiteFunction_inner_deriv_integrable (n : ℕ) :
    MeasureTheory.Integrable
      (fun t => 2 * @inner ℝ _ _ (hermiteFunction n t) (deriv (hermiteFunction n) t)) := by
  set φ := hermiteFunction n with hφ_def
  obtain ⟨C, hC_pos, hbf, hbdf⟩ := hermiteFunction_gaussian_envelope n
  have hDominator_int : MeasureTheory.Integrable
      (fun t : ℝ => (2 * C ^ 2) * ((1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2))) :=
    (integrable_poly_gaussian (2 * n + 1) (by norm_num : (0:ℝ) < 1/2)).const_mul (2 * C ^ 2)
  have hφ_contDiff : ContDiff ℝ 2 φ := hermiteFunction_contDiff n (k := 2)
  have hφ_cont : Continuous φ := hφ_contDiff.continuous
  have hdφ_cont : Continuous (deriv φ) := hφ_contDiff.continuous_deriv (by norm_num)
  have h_integrand_cont : Continuous
      (fun t => 2 * @inner ℝ _ _ (φ t) (deriv φ t)) := by
    refine continuous_const.mul ?_
    exact (continuous_inner (𝕜 := ℝ) (E := ℂ)).comp (hφ_cont.prodMk hdφ_cont)
  have h_ae : MeasureTheory.AEStronglyMeasurable
      (fun t => 2 * @inner ℝ _ _ (φ t) (deriv φ t))
      MeasureTheory.MeasureSpace.volume :=
    h_integrand_cont.aestronglyMeasurable
  refine hDominator_int.mono' h_ae (Filter.Eventually.of_forall (fun t => ?_))
  have h_cs : |@inner ℝ _ _ (φ t) (deriv φ t)| ≤ ‖φ t‖ * ‖deriv φ t‖ :=
    abs_real_inner_le_norm _ _
  have h_f_bound : ‖φ t‖ ≤ C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2) := hbf t
  have h_df_bound : ‖deriv φ t‖ ≤ C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2) := hbdf t
  have h_f_upper_nn : (0 : ℝ) ≤ C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2) := by
    positivity
  have h_prod_bound : ‖φ t‖ * ‖deriv φ t‖ ≤
      C ^ 2 * (1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2) := by
    have step1 : ‖φ t‖ * ‖deriv φ t‖ ≤
        (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) *
        (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) :=
      mul_le_mul h_f_bound h_df_bound (norm_nonneg _) h_f_upper_nn
    have h_exp_combine :
        Real.exp (-(1/4) * t ^ 2) * Real.exp (-(1/4) * t ^ 2) =
        Real.exp (-(1/2) * t ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have h_pow_combine :
        (1 + |t|) ^ n * (1 + |t|) ^ (n + 1) = (1 + |t|) ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; ring
    have step2 :
        (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) *
        (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) =
        C ^ 2 * (1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2) := by
      calc (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) *
           (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2))
          = (C * C) * ((1 + |t|) ^ n * (1 + |t|) ^ (n + 1)) *
            (Real.exp (-(1/4) * t ^ 2) * Real.exp (-(1/4) * t ^ 2)) := by ring
        _ = C ^ 2 * (1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2) := by
            rw [h_pow_combine, h_exp_combine]; ring
    linarith [step1, step2.le]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc 2 * |@inner ℝ _ _ (φ t) (deriv φ t)|
      ≤ 2 * (‖φ t‖ * ‖deriv φ t‖) := by linarith
    _ ≤ 2 * (C ^ 2 * (1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2)) := by
        linarith [h_prod_bound]
    _ = (2 * C ^ 2) * ((1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2)) := by ring

private theorem hermiteFunction_inner_deriv_integrableOn_Ioi (n : ℕ) (x : ℝ) :
    MeasureTheory.IntegrableOn
      (fun t => 2 * @inner ℝ _ _ (hermiteFunction n t) (deriv (hermiteFunction n) t))
      (Set.Ioi x) :=
  (hermiteFunction_inner_deriv_integrable n).integrableOn

theorem hermiteFunction_integral_g'_lower_bound_axiom (n : ℕ) (x : ℝ) :
    -(∫ t in Set.Ioi x,
        2 * @inner ℝ _ _ (hermiteFunction n t) (deriv (hermiteFunction n) t)) ≤
      2 * Real.sqrt ((2 * ↑n + 1) / 2) := by
  classical
  set φ := hermiteFunction n with hφ_def
  set φ' := deriv φ with hφ'_def
  have hφ_contDiff : ContDiff ℝ 2 φ := hermiteFunction_contDiff n (k := 2)
  have hφ_cont : Continuous φ := hφ_contDiff.continuous
  have hφ'_cont : Continuous φ' := hφ_contDiff.continuous_deriv (by norm_num)
  obtain ⟨C, hC_pos, hbf, hbdf⟩ := hermiteFunction_gaussian_envelope n
  have h_prod_bound : ∀ t : ℝ, ‖φ t‖ * ‖φ' t‖ ≤
      C ^ 2 * (1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2) := by
    intro t
    have h_exp_combine :
        Real.exp (-(1/4) * t ^ 2) * Real.exp (-(1/4) * t ^ 2) =
        Real.exp (-(1/2) * t ^ 2) := by rw [← Real.exp_add]; ring_nf
    have h_pow_combine :
        (1 + |t|) ^ n * (1 + |t|) ^ (n + 1) = (1 + |t|) ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; ring
    have step : ‖φ t‖ * ‖φ' t‖ ≤
        (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) *
        (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) :=
      mul_le_mul (hbf t) (hbdf t) (norm_nonneg _)
        (by positivity)
    calc ‖φ t‖ * ‖φ' t‖
        ≤ (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) *
          (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) := step
      _ = C ^ 2 * (1 + |t|) ^ (2 * n + 1) *
            Real.exp (-(1/2) * t ^ 2) := by
          calc _ = (C * C) * ((1 + |t|) ^ n * (1 + |t|) ^ (n + 1)) *
                  (Real.exp (-(1/4) * t ^ 2) *
                    Real.exp (-(1/4) * t ^ 2)) := by ring
            _ = C ^ 2 * (1 + |t|) ^ (2 * n + 1) *
                Real.exp (-(1/2) * t ^ 2) := by
                rw [h_pow_combine, h_exp_combine]; ring
  have h_f_sq_bound : ∀ t : ℝ, ‖φ t‖ ^ 2 ≤
      C ^ 2 * (1 + |t|) ^ (2 * n) * Real.exp (-(1/2) * t ^ 2) := by
    intro t
    have hfb := hbf t
    have h_f_upper_nn : (0 : ℝ) ≤ C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2) := by
      positivity
    have h_sq : ‖φ t‖ ^ 2 ≤
        (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) ^ 2 := by
      have : ‖φ t‖ * ‖φ t‖ ≤
          (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) *
          (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) :=
        mul_le_mul hfb hfb (norm_nonneg _) h_f_upper_nn
      simpa [sq] using this
    have h_exp_sq :
        (Real.exp (-(1/4) * t ^ 2)) ^ 2 =
        Real.exp (-(1/2) * t ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc ‖φ t‖ ^ 2
        ≤ (C * (1 + |t|) ^ n * Real.exp (-(1/4) * t ^ 2)) ^ 2 := h_sq
      _ = C ^ 2 * (1 + |t|) ^ (2 * n) * Real.exp (-(1/2) * t ^ 2) := by
          rw [mul_pow, mul_pow, ← pow_mul, h_exp_sq]; ring
  have h_df_sq_bound : ∀ t : ℝ, ‖φ' t‖ ^ 2 ≤
      C ^ 2 * (1 + |t|) ^ (2 * (n + 1)) * Real.exp (-(1/2) * t ^ 2) := by
    intro t
    have hfb := hbdf t
    have h_f_upper_nn : (0 : ℝ) ≤ C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2) := by
      positivity
    have h_sq : ‖φ' t‖ ^ 2 ≤
        (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) ^ 2 := by
      have : ‖φ' t‖ * ‖φ' t‖ ≤
          (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) *
          (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) :=
        mul_le_mul hfb hfb (norm_nonneg _) h_f_upper_nn
      simpa [sq] using this
    have h_exp_sq :
        (Real.exp (-(1/4) * t ^ 2)) ^ 2 =
        Real.exp (-(1/2) * t ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc ‖φ' t‖ ^ 2
        ≤ (C * (1 + |t|) ^ (n + 1) * Real.exp (-(1/4) * t ^ 2)) ^ 2 := h_sq
      _ = C ^ 2 * (1 + |t|) ^ (2 * (n + 1)) * Real.exp (-(1/2) * t ^ 2) := by
          rw [mul_pow, mul_pow, ← pow_mul, h_exp_sq]; ring
  have hDom_prod : MeasureTheory.Integrable
      (fun t : ℝ => C ^ 2 * ((1 + |t|) ^ (2 * n + 1) * Real.exp (-(1/2) * t ^ 2))) :=
    (integrable_poly_gaussian (2 * n + 1) (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have hDom_f_sq : MeasureTheory.Integrable
      (fun t : ℝ => C ^ 2 * ((1 + |t|) ^ (2 * n) * Real.exp (-(1/2) * t ^ 2))) :=
    (integrable_poly_gaussian (2 * n) (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have hDom_df_sq : MeasureTheory.Integrable
      (fun t : ℝ => C ^ 2 * ((1 + |t|) ^ (2 * (n + 1)) * Real.exp (-(1/2) * t ^ 2))) :=
    (integrable_poly_gaussian (2 * (n + 1)) (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have h_prod_meas : MeasureTheory.AEStronglyMeasurable
      (fun t => ‖φ t‖ * ‖φ' t‖) MeasureTheory.MeasureSpace.volume :=
    (hφ_cont.norm.mul hφ'_cont.norm).aestronglyMeasurable
  have h_f_sq_meas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => ‖φ t‖ ^ 2) MeasureTheory.MeasureSpace.volume :=
    (hφ_cont.norm.pow 2).aestronglyMeasurable
  have h_df_sq_meas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => ‖φ' t‖ ^ 2) MeasureTheory.MeasureSpace.volume :=
    (hφ'_cont.norm.pow 2).aestronglyMeasurable
  have h_prod_integrable : MeasureTheory.Integrable
      (fun t => ‖φ t‖ * ‖φ' t‖) := by
    refine hDom_prod.mono' h_prod_meas (Filter.Eventually.of_forall (fun t => ?_))
    have h_nn : 0 ≤ ‖φ t‖ * ‖φ' t‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg h_nn]
    have := h_prod_bound t
    linarith
  have h_f_sq_integrable : MeasureTheory.Integrable
      (fun t : ℝ => ‖φ t‖ ^ 2) := by
    refine hDom_f_sq.mono' h_f_sq_meas (Filter.Eventually.of_forall (fun t => ?_))
    have h_nn : 0 ≤ ‖φ t‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg h_nn]
    have := h_f_sq_bound t
    linarith
  have h_df_sq_integrable : MeasureTheory.Integrable
      (fun t : ℝ => ‖φ' t‖ ^ 2) := by
    refine hDom_df_sq.mono' h_df_sq_meas (Filter.Eventually.of_forall (fun t => ?_))
    have h_nn : 0 ≤ ‖φ' t‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg h_nn]
    have := h_df_sq_bound t
    linarith
  have h_φ_memLp : MeasureTheory.MemLp φ 2 :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm
      hφ_cont.aestronglyMeasurable).mpr h_f_sq_integrable
  have h_φ'_memLp : MeasureTheory.MemLp φ' 2 :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm
      hφ'_cont.aestronglyMeasurable).mpr h_df_sq_integrable
  have h_sq_bridge_f : ∀ t : ℝ,
      (↑(‖φ t‖ ^ 2) : ℂ) = starRingEnd ℂ (φ t) * φ t := by
    intro t
    have hconj := hermiteFunction_conj n t
    have him : (φ t).im = 0 := by
      have h1 : (starRingEnd ℂ (φ t)).im = -((φ t).im) := by
        simp
      have h2 : (starRingEnd ℂ (φ t)).im = (φ t).im := by rw [hconj]
      linarith
    have hre : φ t = ((φ t).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have h_norm_re : ‖φ t‖ = |(φ t).re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
          ← sq, Real.sqrt_sq_eq_abs]
    calc (↑(‖φ t‖ ^ 2) : ℂ)
        = (↑(|(φ t).re| ^ 2) : ℂ) := by rw [h_norm_re]
      _ = (↑((φ t).re ^ 2) : ℂ) := by rw [sq_abs]
      _ = ((φ t).re : ℂ) * ((φ t).re : ℂ) := by push_cast; ring
      _ = starRingEnd ℂ (φ t) * φ t := by rw [hconj, ← hre]
  have h_φ'_conj : ∀ t : ℝ, starRingEnd ℂ (φ' t) = φ' t := by
    intro t
    have hφ_diff : DifferentiableAt ℝ φ t :=
      (hφ_contDiff.differentiable (by norm_num)).differentiableAt
    set L := (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL_def
    have h_eq : L ∘ φ = φ := by
      funext z
      simp [hL_def, Complex.conjCLE_apply, hφ_def, hermiteFunction_conj n z]
    have h_base : HasDerivAt φ (deriv φ t) t := hφ_diff.hasDerivAt
    have h_chain : HasDerivAt (L ∘ φ) (L (deriv φ t)) t :=
      L.hasFDerivAt.comp_hasDerivAt t h_base
    rw [h_eq] at h_chain
    have huniq : L (deriv φ t) = deriv φ t := h_base.unique h_chain |>.symm
    have hL_conj : L (deriv φ t) = starRingEnd ℂ (deriv φ t) := by
      simp [hL_def, Complex.conjCLE_apply]
    rw [hL_conj] at huniq
    exact huniq
  have h_sq_bridge_df : ∀ t : ℝ,
      (↑(‖φ' t‖ ^ 2) : ℂ) = starRingEnd ℂ (φ' t) * φ' t := by
    intro t
    have hconj := h_φ'_conj t
    have him : (φ' t).im = 0 := by
      have h1 : (starRingEnd ℂ (φ' t)).im = -((φ' t).im) := by
        simp
      have h2 : (starRingEnd ℂ (φ' t)).im = (φ' t).im := by rw [hconj]
      linarith
    have hre : φ' t = ((φ' t).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have h_norm_re : ‖φ' t‖ = |(φ' t).re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
          ← sq, Real.sqrt_sq_eq_abs]
    calc (↑(‖φ' t‖ ^ 2) : ℂ)
        = (↑(|(φ' t).re| ^ 2) : ℂ) := by rw [h_norm_re]
      _ = (↑((φ' t).re ^ 2) : ℂ) := by rw [sq_abs]
      _ = ((φ' t).re : ℂ) * ((φ' t).re : ℂ) := by push_cast; ring
      _ = starRingEnd ℂ (φ' t) * φ' t := by rw [hconj, ← hre]
  have h_orth : ∫ t : ℝ, starRingEnd ℂ (φ t) * φ t = 1 := by
    have := hermiteFunction_orthonormal n n
    simpa using this
  have h_deriv_L2 : ∫ t : ℝ, starRingEnd ℂ (φ' t) * φ' t = ↑((2 * ↑n + 1 : ℝ) / 2) :=
    hermiteFunction_deriv_L2_sq n
  have h_real_L2_f : ∫ t : ℝ, ‖φ t‖ ^ 2 = 1 := by
    have h_int_eq : ∫ t : ℝ, (↑(‖φ t‖ ^ 2) : ℂ) = 1 := by
      rw [show (fun t : ℝ => (↑(‖φ t‖ ^ 2) : ℂ)) =
        (fun t : ℝ => starRingEnd ℂ (φ t) * φ t) from
        funext (fun t => h_sq_bridge_f t)]
      exact h_orth
    have : (↑(∫ t : ℝ, ‖φ t‖ ^ 2) : ℂ) = (1 : ℂ) := by
      rw [← h_int_eq]
      exact (integral_ofReal (f := fun t => ‖φ t‖ ^ 2)).symm
    exact_mod_cast this
  have h_real_L2_df : ∫ t : ℝ, ‖φ' t‖ ^ 2 = (2 * ↑n + 1) / 2 := by
    have h_int_eq : ∫ t : ℝ, (↑(‖φ' t‖ ^ 2) : ℂ) = ↑((2 * ↑n + 1 : ℝ) / 2) := by
      rw [show (fun t : ℝ => (↑(‖φ' t‖ ^ 2) : ℂ)) =
        (fun t : ℝ => starRingEnd ℂ (φ' t) * φ' t) from
        funext (fun t => h_sq_bridge_df t)]
      exact h_deriv_L2
    have : (↑(∫ t : ℝ, ‖φ' t‖ ^ 2) : ℂ) = ↑((2 * ↑n + 1 : ℝ) / 2) := by
      rw [← h_int_eq]
      exact (integral_ofReal (f := fun t => ‖φ' t‖ ^ 2)).symm
    exact_mod_cast this
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have h_ofReal_two : (ENNReal.ofReal 2 : ENNReal) = 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
        ENNReal.ofReal_natCast]
    rfl
  have h_memLp_ofReal_f : MeasureTheory.MemLp φ (ENNReal.ofReal 2) := by
    rw [h_ofReal_two]; exact h_φ_memLp
  have h_memLp_ofReal_df : MeasureTheory.MemLp φ' (ENNReal.ofReal 2) := by
    rw [h_ofReal_two]; exact h_φ'_memLp
  have h_holder_raw :
      ∫ t : ℝ, ‖φ t‖ * ‖φ' t‖ ≤
      (∫ t : ℝ, ‖φ t‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
      (∫ t : ℝ, ‖φ' t‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
    MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (μ := MeasureTheory.MeasureSpace.volume) hpq h_memLp_ofReal_f h_memLp_ofReal_df
  have h_rpow_sq : ∀ (r : ℝ) (h : 0 ≤ r), r ^ (2 : ℝ) = r ^ 2 := by
    intro r hr
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  have h_int_f_rpow : (∫ t : ℝ, ‖φ t‖ ^ (2 : ℝ)) = ∫ t : ℝ, ‖φ t‖ ^ 2 := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => h_rpow_sq _ (norm_nonneg _))
  have h_int_df_rpow : (∫ t : ℝ, ‖φ' t‖ ^ (2 : ℝ)) = ∫ t : ℝ, ‖φ' t‖ ^ 2 := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => h_rpow_sq _ (norm_nonneg _))
  rw [h_int_f_rpow, h_int_df_rpow, h_real_L2_f, h_real_L2_df] at h_holder_raw
  have h_one_rpow : (1 : ℝ) ^ ((1 : ℝ) / 2) = 1 := Real.one_rpow _
  have h_sqrt_rpow : ((2 * (↑n : ℝ) + 1) / 2) ^ ((1 : ℝ) / 2) =
      Real.sqrt ((2 * ↑n + 1) / 2) := by
    rw [← Real.sqrt_eq_rpow]
  rw [h_one_rpow, h_sqrt_rpow, one_mul] at h_holder_raw
  have h_neg_le_abs : -(∫ t in Set.Ioi x,
      2 * @inner ℝ _ _ (φ t) (φ' t)) ≤
      |∫ t in Set.Ioi x, 2 * @inner ℝ _ _ (φ t) (φ' t)| :=
    neg_le_abs _
  have h_int_abs_le : |∫ t in Set.Ioi x,
      2 * @inner ℝ _ _ (φ t) (φ' t)| ≤
      ∫ t in Set.Ioi x, |2 * @inner ℝ _ _ (φ t) (φ' t)| := by
    have h := MeasureTheory.norm_integral_le_integral_norm
      (μ := MeasureTheory.MeasureSpace.volume.restrict (Set.Ioi x))
      (f := fun t => 2 * @inner ℝ _ _ (φ t) (φ' t))
    simpa [Real.norm_eq_abs] using h
  have h_cs_pw : ∀ t, |2 * @inner ℝ _ _ (φ t) (φ' t)| ≤ 2 * (‖φ t‖ * ‖φ' t‖) := by
    intro t
    have h_cs : |@inner ℝ _ _ (φ t) (φ' t)| ≤ ‖φ t‖ * ‖φ' t‖ :=
      abs_real_inner_le_norm _ _
    rw [abs_mul, show |(2:ℝ)| = 2 from abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left h_cs two_pos.le
  have h_int_prod_integrableOn : MeasureTheory.IntegrableOn
      (fun t => ‖φ t‖ * ‖φ' t‖) (Set.Ioi x) :=
    h_prod_integrable.integrableOn
  have h_int_pw_bound :
      ∫ t in Set.Ioi x, |2 * @inner ℝ _ _ (φ t) (φ' t)| ≤
      ∫ t in Set.Ioi x, 2 * (‖φ t‖ * ‖φ' t‖) := by
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
    · exact h_int_prod_integrableOn.const_mul 2
    · exact Filter.Eventually.of_forall h_cs_pw
  have h_int_restr_le_global :
      ∫ t in Set.Ioi x, 2 * (‖φ t‖ * ‖φ' t‖) ≤
      ∫ t : ℝ, 2 * (‖φ t‖ * ‖φ' t‖) := by
    have h_nn : ∀ t, 0 ≤ 2 * (‖φ t‖ * ‖φ' t‖) := fun _ => by positivity
    have h_int : MeasureTheory.Integrable
        (fun t => 2 * (‖φ t‖ * ‖φ' t‖)) := h_prod_integrable.const_mul 2
    rw [show (∫ t in Set.Ioi x, 2 * (‖φ t‖ * ‖φ' t‖)) =
      ∫ t, (Set.Ioi x).indicator (fun t => 2 * (‖φ t‖ * ‖φ' t‖)) t from
      (MeasureTheory.integral_indicator measurableSet_Ioi).symm]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t =>
        Set.indicator_nonneg (fun _ _ => h_nn _) t)
    · exact h_int
    · refine Filter.Eventually.of_forall (fun t => ?_)
      by_cases ht : t ∈ Set.Ioi x
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht, h_nn t]
  have h_global_pull :
      ∫ t : ℝ, 2 * (‖φ t‖ * ‖φ' t‖) = 2 * ∫ t : ℝ, ‖φ t‖ * ‖φ' t‖ := by
    rw [MeasureTheory.integral_const_mul]
  rw [h_global_pull] at h_int_restr_le_global
  calc -(∫ t in Set.Ioi x, 2 * @inner ℝ _ _ (φ t) (φ' t))
      ≤ |∫ t in Set.Ioi x, 2 * @inner ℝ _ _ (φ t) (φ' t)| := h_neg_le_abs
    _ ≤ ∫ t in Set.Ioi x, |2 * @inner ℝ _ _ (φ t) (φ' t)| := h_int_abs_le
    _ ≤ ∫ t in Set.Ioi x, 2 * (‖φ t‖ * ‖φ' t‖) := h_int_pw_bound
    _ ≤ 2 * ∫ t : ℝ, ‖φ t‖ * ‖φ' t‖ := h_int_restr_le_global
    _ ≤ 2 * Real.sqrt ((2 * ↑n + 1) / 2) :=
        mul_le_mul_of_nonneg_left h_holder_raw two_pos.le

private theorem hermiteFunction_agmon_squared (n : ℕ) (x : ℝ) :
    ‖hermiteFunction n x‖ ^ 2 ≤ 2 * Real.sqrt ((2 * ↑n + 1) / 2) := by
  set φ := hermiteFunction n with hφ_def
  have h_diff : ∀ t, DifferentiableAt ℝ φ t :=
    fun t => ((hermiteFunction_contDiff n (k := 1)).differentiable (by decide)).differentiableAt
  have h_g_deriv : ∀ t, HasDerivAt (fun s => ‖φ s‖^2) (2 * @inner ℝ _ _ (φ t) (deriv φ t)) t :=
    fun t => (h_diff t).hasDerivAt.norm_sq
  have h_g_tendsto : Filter.Tendsto (fun t => ‖φ t‖^2) Filter.atTop (nhds 0) :=
    hermiteFunction_norm_sq_tendsto_atTop_zero n
  have h_g'_integrable : MeasureTheory.IntegrableOn
      (fun t => 2 * @inner ℝ _ _ (φ t) (deriv φ t)) (Set.Ioi x) :=
    hermiteFunction_inner_deriv_integrableOn_Ioi n x
  have h_ftc : ∫ t in Set.Ioi x, 2 * @inner ℝ _ _ (φ t) (deriv φ t) = -(‖φ x‖^2) := by
    have h_cont : ContinuousWithinAt (fun s => ‖φ s‖^2) (Set.Ici x) x :=
      ((h_diff x).hasDerivAt.norm_sq.continuousAt).continuousWithinAt
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto h_cont
      (fun t _ => h_g_deriv t) h_g'_integrable h_g_tendsto
    linarith [h]
  have h_cs : -(∫ t in Set.Ioi x, 2 * @inner ℝ _ _ (φ t) (deriv φ t)) ≤
      2 * Real.sqrt ((2 * ↑n + 1) / 2) :=
    hermiteFunction_integral_g'_lower_bound_axiom n x
  linarith [h_ftc, h_cs]

private theorem hermiteFunction_pointwise_bound (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖hermiteFunction n x‖ ≤ C * Real.sqrt (↑(n + 1) : ℝ) := by
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun n => ?_⟩
  have h_nonneg_lhs : (0 : ℝ) ≤ ‖hermiteFunction n x‖ := norm_nonneg _
  have h_nonneg_rhs : (0 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h_sq_rhs : (Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) ^ 2 = 2 * ↑(n + 1) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le (n + 1) : (0:ℝ) ≤ ↑(n + 1))]
  have h_agmon : ‖hermiteFunction n x‖ ^ 2 ≤ 2 * Real.sqrt ((2 * ↑n + 1) / 2) :=
    hermiteFunction_agmon_squared n x
  have h_coarsen : 2 * Real.sqrt ((2 * ↑n + 1) / 2) ≤ 2 * ↑(n + 1) := by
    have h_n1_nonneg : (0 : ℝ) ≤ ↑(n + 1) := by exact_mod_cast Nat.zero_le (n + 1)
    have h_inner_nonneg : (0 : ℝ) ≤ (2 * ↑n + 1) / 2 := by
      have : (0 : ℝ) ≤ 2 * ↑n + 1 := by positivity
      linarith
    have h_sqrt_le : Real.sqrt ((2 * ↑n + 1) / 2) ≤ ↑(n + 1) := by
      rw [show (↑(n + 1) : ℝ) = Real.sqrt ((↑(n + 1) : ℝ) ^ 2) from
            (Real.sqrt_sq h_n1_nonneg).symm]
      apply Real.sqrt_le_sqrt
      have : (2 * ↑n + 1 : ℝ) ≤ 2 * (↑(n + 1)) ^ 2 := by
        push_cast; nlinarith [sq_nonneg ((↑n : ℝ) + 1)]
      linarith
    linarith
  have h_sq_le : ‖hermiteFunction n x‖ ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) ^ 2 := by
    rw [h_sq_rhs]
    calc ‖hermiteFunction n x‖ ^ 2
        ≤ 2 * Real.sqrt ((2 * ↑n + 1) / 2) := h_agmon
      _ ≤ 2 * ↑(n + 1) := h_coarsen
  exact le_of_sq_le_sq h_sq_le h_nonneg_rhs

private theorem hermiteFunction_pointwise_bound_sqrt2 (n : ℕ) (x : ℝ) :
    ‖hermiteFunction n x‖ ≤ Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ) := by
  have h_nonneg_rhs : (0 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h_sq_rhs : (Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) ^ 2 = 2 * ↑(n + 1) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le (n + 1) : (0:ℝ) ≤ ↑(n + 1))]
  have h_agmon : ‖hermiteFunction n x‖ ^ 2 ≤ 2 * Real.sqrt ((2 * ↑n + 1) / 2) :=
    hermiteFunction_agmon_squared n x
  have h_coarsen : 2 * Real.sqrt ((2 * ↑n + 1) / 2) ≤ 2 * ↑(n + 1) := by
    have h_n1_nonneg : (0 : ℝ) ≤ ↑(n + 1) := by exact_mod_cast Nat.zero_le (n + 1)
    have h_sqrt_le : Real.sqrt ((2 * ↑n + 1) / 2) ≤ ↑(n + 1) := by
      rw [show (↑(n + 1) : ℝ) = Real.sqrt ((↑(n + 1) : ℝ) ^ 2) from
            (Real.sqrt_sq h_n1_nonneg).symm]
      apply Real.sqrt_le_sqrt
      have : (2 * ↑n + 1 : ℝ) ≤ 2 * (↑(n + 1)) ^ 2 := by
        push_cast; nlinarith [sq_nonneg ((↑n : ℝ) + 1)]
      linarith
    linarith
  have h_sq_le : ‖hermiteFunction n x‖ ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt (↑(n + 1) : ℝ)) ^ 2 := by
    rw [h_sq_rhs]
    calc ‖hermiteFunction n x‖ ^ 2
        ≤ 2 * Real.sqrt ((2 * ↑n + 1) / 2) := h_agmon
      _ ≤ 2 * ↑(n + 1) := h_coarsen
  exact le_of_sq_le_sq h_sq_le h_nonneg_rhs

private theorem summable_rpow_div_sqrt_factorial (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n => r ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ)) := by
  set N := ⌊r ^ 2⌋₊
  have hN_bound : r / Real.sqrt (↑(N + 1) : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ↑(N + 1)))]
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr).symm
      _ < Real.sqrt (↑(N + 1) : ℝ) := by
        apply Real.sqrt_lt_sqrt (sq_nonneg r)
        have := Nat.lt_floor_add_one (r ^ 2)
        exact_mod_cast this
  apply summable_of_ratio_norm_eventually_le hN_bound
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h_nonneg : ∀ k, 0 ≤ r ^ k / Real.sqrt (↑(Nat.factorial k) : ℝ) :=
    fun k => div_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (h_nonneg (n + 1)), Real.norm_of_nonneg (h_nonneg n)]
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg' (n + 1))]
  rw [show r ^ n * r / (Real.sqrt (↑(n + 1) : ℝ) * Real.sqrt (↑(Nat.factorial n) : ℝ)) =
      (r / Real.sqrt (↑(n + 1) : ℝ)) *
      (r ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ)) by ring]
  apply mul_le_mul_of_nonneg_right _ (h_nonneg n)
  apply div_le_div_of_nonneg_left hr
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos N))
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.add_le_add_right hn 1)))

private theorem summable_sqrt_rpow_div_sqrt_factorial (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun (n : ℕ) => Real.sqrt (↑(n + 1) : ℝ) *
      (r ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ))) := by
  apply Summable.of_nonneg_of_le
  · intro n
    apply mul_nonneg (Real.sqrt_nonneg _)
    exact div_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)
  · intro n
    have h_sqrt_le : Real.sqrt (↑(n + 1) : ℝ) ≤ ↑(n + 1) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg' (n + 1))]
      have : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [sq_abs (↑(n + 1) : ℝ)]
    have h_succ_le_pow : (↑(n + 1) : ℝ) ≤ (2 : ℝ) ^ n := by
      have := n.lt_two_pow_self
      exact_mod_cast this
    have h_sqrt_le_pow : Real.sqrt (↑(n + 1) : ℝ) ≤ (2 : ℝ) ^ n :=
      h_sqrt_le.trans h_succ_le_pow
    calc Real.sqrt (↑(n + 1) : ℝ) * (r ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ))
        ≤ (2 : ℝ) ^ n * (r ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ)) := by
          gcongr
      _ = (2 * r) ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) := by
          rw [mul_pow]; ring
  · exact summable_rpow_div_sqrt_factorial (2 * r) (by linarith)

private theorem csInnerSeries_summable (α : ℂ) (x : ℝ) :
    Summable (fun n => csCoeff α n * hermiteFunction n x) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := hermiteFunction_pointwise_bound x
  apply Summable.of_norm_bounded
    (g := fun (n : ℕ) => C * (Real.sqrt (↑(n + 1) : ℝ) *
      (‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ))))
  · exact (summable_sqrt_rpow_div_sqrt_factorial ‖α‖ (norm_nonneg α)).mul_left C
  · intro n
    rw [norm_mul]
    have h_coeff : ‖csCoeff α n‖ = ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) := by
      unfold csCoeff
      rw [norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [h_coeff]
    calc ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) * ‖hermiteFunction n x‖
        ≤ ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) *
          (C * Real.sqrt (↑(n + 1) : ℝ)) := by
          gcongr; exact hC_bound n
      _ = C * (Real.sqrt (↑(n + 1) : ℝ) *
          (‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ))) := by ring

private theorem hermiteFunction_deriv_pointwise_bound (n : ℕ) (y : ℝ) :
    ‖deriv (hermiteFunction n) y‖ ≤ 4 * ↑(n + 1) := by
  rcases n with _ | m
  ·
    rw [hermiteFunction_zero_deriv, hermiteFunction_zero_ofReal]
    rw [show (-(↑y : ℂ) * ↑(Real.pi ^ (-(1:ℝ)/4) * Real.exp (-y^2/2)))
          = -(↑y * ↑(Real.pi ^ (-(1:ℝ)/4) * Real.exp (-y^2/2))) from by ring]
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real]
    have hπ_nn : (0 : ℝ) ≤ Real.pi ^ (-(1:ℝ)/4) :=
      Real.rpow_nonneg Real.pi_pos.le _
    have hexp_pos : (0 : ℝ) < Real.exp (-y^2/2) := Real.exp_pos _
    have hprod_nn : (0 : ℝ) ≤ Real.pi ^ (-(1:ℝ)/4) * Real.exp (-y^2/2) :=
      mul_nonneg hπ_nn hexp_pos.le
    rw [Real.norm_of_nonneg hprod_nn, Real.norm_eq_abs]
    have hπ_le : Real.pi ^ (-(1:ℝ)/4) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · linarith [Real.pi_gt_three]
      · linarith
    have h_abs_exp : |y| * Real.exp (-y^2/2) ≤ 1 := by
      have h_step1 : |y| ≤ 1 + y^2/2 := by
        have h := sq_nonneg (|y| - 1)
        have habs : |y|^2 = y^2 := sq_abs y
        nlinarith [h, habs]
      have h_step2 : (1 + y^2/2) ≤ Real.exp (y^2/2) := by
        have := Real.add_one_le_exp (y^2/2)
        linarith
      have h_abs_le_exp : |y| ≤ Real.exp (y^2/2) := le_trans h_step1 h_step2
      have : |y| * Real.exp (-y^2/2) ≤ Real.exp (y^2/2) * Real.exp (-y^2/2) :=
        mul_le_mul_of_nonneg_right h_abs_le_exp hexp_pos.le
      have hprod : Real.exp (y^2/2) * Real.exp (-y^2/2) = 1 := by
        rw [← Real.exp_add, show (y^2/2 + -y^2/2 : ℝ) = 0 from by ring, Real.exp_zero]
      linarith
    rw [show (4 : ℝ) * ↑(0 + 1 : ℕ) = 4 from by push_cast; ring]
    calc |y| * (Real.pi ^ (-(1:ℝ)/4) * Real.exp (-y^2/2))
        = Real.pi ^ (-(1:ℝ)/4) * (|y| * Real.exp (-y^2/2)) := by ring
      _ ≤ 1 * 1 :=
          mul_le_mul hπ_le h_abs_exp
            (mul_nonneg (abs_nonneg _) hexp_pos.le) (by norm_num : (0:ℝ) ≤ 1)
      _ ≤ 4 := by norm_num
  ·
    have hneighbor := hermiteFunction_deriv_neighbors m y
    have h_bound_m : ‖hermiteFunction m y‖ ≤ Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ) :=
      hermiteFunction_pointwise_bound_sqrt2 m y
    have h_bound_m2 : ‖hermiteFunction (m + 2) y‖ ≤
        Real.sqrt 2 * Real.sqrt (↑(m + 3) : ℝ) :=
      hermiteFunction_pointwise_bound_sqrt2 (m + 2) y
    have hc1_nn : (0 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hc2_nn : (0 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (↑(m + 2) : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hc1_sq :
        (Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) *
        (Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) = 2 * (↑(m + 1) : ℝ) := by
      rw [show (Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ))
            = (Real.sqrt 2) ^ 2 * (Real.sqrt (↑(m + 1) : ℝ)) ^ 2 from by ring]
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
          Real.sq_sqrt (by exact_mod_cast Nat.zero_le (m + 1) : (0:ℝ) ≤ ↑(m + 1))]
    have hc2_c3 :
        (Real.sqrt 2 * Real.sqrt (↑(m + 2) : ℝ)) *
        (Real.sqrt 2 * Real.sqrt (↑(m + 3) : ℝ)) ≤ 2 * (↑(m + 3) : ℝ) := by
      rw [show (Real.sqrt 2 * Real.sqrt (↑(m + 2) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (↑(m + 3) : ℝ))
            = (Real.sqrt 2 * Real.sqrt 2) *
              (Real.sqrt (↑(m + 2) : ℝ) * Real.sqrt (↑(m + 3) : ℝ)) from by ring,
          Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      rw [← Real.sqrt_mul (by exact_mod_cast Nat.zero_le (m + 2) : (0:ℝ) ≤ ↑(m + 2))]
      have h_sq_ineq : (↑(m + 2) : ℝ) * (↑(m + 3) : ℝ) ≤ (↑(m + 3) : ℝ) ^ 2 := by
        have hle : (↑(m + 2) : ℝ) ≤ (↑(m + 3) : ℝ) := by exact_mod_cast Nat.le_succ _
        have hpos : (0 : ℝ) ≤ (↑(m + 3) : ℝ) := by exact_mod_cast Nat.zero_le (m + 3)
        nlinarith [hle, hpos]
      calc Real.sqrt ((↑(m + 2) : ℝ) * (↑(m + 3) : ℝ))
          ≤ Real.sqrt ((↑(m + 3) : ℝ) ^ 2) := Real.sqrt_le_sqrt h_sq_ineq
        _ = (↑(m + 3) : ℝ) :=
            Real.sqrt_sq (by exact_mod_cast Nat.zero_le (m + 3) : (0:ℝ) ≤ ↑(m + 3))
    have h_norm_two : ‖(2 : ℂ)‖ = 2 := by
      show ‖((2 : ℝ) : ℂ)‖ = 2
      rw [Complex.norm_real]; norm_num
    have h_deriv_ineq : 2 * ‖deriv (hermiteFunction (m + 1)) y‖ ≤
        2 * (↑(m + 1) : ℝ) + 2 * (↑(m + 3) : ℝ) := by
      calc 2 * ‖deriv (hermiteFunction (m + 1)) y‖
          = ‖(2 : ℂ) * deriv (hermiteFunction (m + 1)) y‖ := by
            rw [norm_mul, h_norm_two]
        _ = ‖↑(Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) * hermiteFunction m y -
              ↑(Real.sqrt 2 * Real.sqrt (↑(m + 2) : ℝ)) * hermiteFunction (m + 2) y‖ := by
            rw [hneighbor]
        _ ≤ ‖(↑(Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) : ℂ) * hermiteFunction m y‖ +
            ‖(↑(Real.sqrt 2 * Real.sqrt (↑(m + 2) : ℝ)) : ℂ) * hermiteFunction (m + 2) y‖ :=
            norm_sub_le _ _
        _ = (Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) * ‖hermiteFunction m y‖ +
            (Real.sqrt 2 * Real.sqrt (↑(m + 2) : ℝ)) * ‖hermiteFunction (m + 2) y‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hc1_nn, Real.norm_of_nonneg hc2_nn]
        _ ≤ (Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (↑(m + 1) : ℝ)) +
            (Real.sqrt 2 * Real.sqrt (↑(m + 2) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (↑(m + 3) : ℝ)) := by
            gcongr
        _ ≤ 2 * (↑(m + 1) : ℝ) + 2 * (↑(m + 3) : ℝ) := by
            rw [hc1_sq]; linarith [hc2_c3]
    have h_cast : (2 * (↑(m + 1) : ℝ) + 2 * (↑(m + 3) : ℝ)) = 4 * (↑(m + 2) : ℝ) := by
      push_cast; ring
    have h_goal : (4 : ℝ) * ↑((m + 1) + 1) = 4 * (↑(m + 2) : ℝ) := by push_cast; ring
    rw [h_goal]
    linarith [h_deriv_ineq, h_cast]

private theorem csInnerSeries_deriv_summable_bound (α : ℂ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n y, ‖deriv (fun x => csCoeff α n * hermiteFunction n x) y‖ ≤ u n := by
  refine ⟨fun n => 4 * ↑(n + 1) *
    (‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ)), ?_, ?_⟩
  ·
    apply Summable.of_nonneg_of_le
    · intro n
      refine mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ?_) ?_
      · exact_mod_cast Nat.zero_le (n + 1)
      · exact div_nonneg (pow_nonneg (norm_nonneg α) _) (Real.sqrt_nonneg _)
    · intro n
      have h_nn1_le : (↑(n + 1) : ℝ) ≤ 2 ^ n := by
        have := n.lt_two_pow_self
        exact_mod_cast this
      have h_nn : (0 : ℝ) ≤ ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) :=
        div_nonneg (pow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _)
      calc 4 * ↑(n + 1) * (‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ))
          ≤ 4 * ((2 : ℝ) ^ n) * (‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ)) := by
            gcongr
        _ = 4 * ((2 * ‖α‖) ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ)) := by
            rw [mul_pow]; ring
    · exact (summable_rpow_div_sqrt_factorial (2 * ‖α‖)
        (by positivity : (0:ℝ) ≤ 2 * ‖α‖)).mul_left 4
  ·
    intro n y
    have h_diff : DifferentiableAt ℝ (hermiteFunction n) y :=
      ((hermiteFunction_contDiff n (k := 1)).differentiable
        (by decide)).differentiableAt
    have h_deriv_eq : deriv (fun x => csCoeff α n * hermiteFunction n x) y =
        csCoeff α n * deriv (hermiteFunction n) y :=
      deriv_const_mul_field (csCoeff α n)
    rw [h_deriv_eq, norm_mul]
    have h_coeff : ‖csCoeff α n‖ = ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) := by
      unfold csCoeff
      rw [norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [h_coeff]
    have h_deriv_bound := hermiteFunction_deriv_pointwise_bound n y
    have h_coeff_nn : (0 : ℝ) ≤ ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) :=
      div_nonneg (pow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _)
    calc ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) * ‖deriv (hermiteFunction n) y‖
        ≤ ‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ) * (4 * ↑(n + 1)) := by
          gcongr
      _ = 4 * ↑(n + 1) * (‖α‖ ^ n / Real.sqrt (↑(Nat.factorial n) : ℝ)) := by ring

private theorem deriv_csInnerSeries (α : ℂ) (x : ℝ) :
    deriv (csInnerSeries α) x = ∑' n, deriv (fun y => csCoeff α n * hermiteFunction n y) x := by
  unfold csInnerSeries
  obtain ⟨u, hu, hbound⟩ := csInnerSeries_deriv_summable_bound α
  exact deriv_tsum_apply hu (fun n => csCoeff_hermiteFunction_differentiable α n) hbound
    (csInnerSeries_summable α 0) x

private theorem csInnerSeries_differentiable (α : ℂ) :
    Differentiable ℝ (csInnerSeries α) := by
  obtain ⟨u, hu, hbound⟩ := csInnerSeries_deriv_summable_bound α
  unfold csInnerSeries
  exact differentiable_tsum' hu
    (fun n y => (csCoeff_hermiteFunction_differentiable α n y).hasDerivAt) hbound

private theorem coherentState_differentiable (α : ℂ) :
    Differentiable ℝ (coherentState α) := by
  intro x
  rw [show coherentState α = fun x => Complex.exp (-(Complex.normSq α / 2 : ℂ)) *
    csInnerSeries α x from rfl]
  exact DifferentiableAt.const_mul (csInnerSeries_differentiable α x) _

private theorem deriv_coherentState (α : ℂ) (x : ℝ) :
    deriv (coherentState α) x =
    Complex.exp (-(Complex.normSq α / 2 : ℂ)) *
    deriv (csInnerSeries α) x := by
  rw [show coherentState α = fun x => Complex.exp (-(Complex.normSq α / 2 : ℂ)) *
    csInnerSeries α x from rfl]
  exact deriv_const_mul_field _

private theorem csCoeff_shift (α : ℂ) (n : ℕ) :
    csCoeff α (n + 1) * ↑(Real.sqrt (↑(n + 1) : ℝ)) = α * csCoeff α n := by
  unfold csCoeff
  have h_pos1 : (0 : ℝ) < (↑(n + 1) : ℝ) := by positivity
  have h_fac_pos : (0 : ℝ) < (↑(Nat.factorial (n + 1)) : ℝ) := by positivity
  have h_sqrt_fac_ne : (↑(Real.sqrt (↑(Nat.factorial (n + 1)) : ℝ)) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.mpr h_fac_pos
  have h_sqrt_n1_ne : (↑(Real.sqrt (↑(n + 1) : ℝ)) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.mpr h_pos1
  have h_sqrt_fac : (↑(Real.sqrt (↑(Nat.factorial (n + 1)) : ℝ)) : ℂ) =
      ↑(Real.sqrt (↑(n + 1) : ℝ)) * ↑(Real.sqrt (↑(Nat.factorial n) : ℝ)) := by
    rw [← Complex.ofReal_mul, Nat.factorial_succ, Nat.cast_mul]
    exact congrArg _ (Real.sqrt_mul (by positivity) _)
  rw [div_mul_eq_mul_div, h_sqrt_fac, pow_succ]
  have h_sqrt_fac_n_ne : (↑(Real.sqrt (↑(Nat.factorial n) : ℝ)) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp

private theorem annihilationOp_tsum_exchange (α : ℂ) (x : ℝ) :
    annihilationOp (csInnerSeries α) x =
    ∑' n, annihilationOp (fun y => csCoeff α n * hermiteFunction n y) x := by
  unfold annihilationOp positionOp momentumOp csInnerSeries
  have hderiv_eq : deriv (fun y => ∑' n, csCoeff α n * hermiteFunction n y) x =
      ∑' n, deriv (fun y => csCoeff α n * hermiteFunction n y) x := by
    exact deriv_csInnerSeries α x
  rw [hderiv_eq]
  have hS : Summable (fun n => csCoeff α n * hermiteFunction n x) :=
    csInnerSeries_summable α x
  obtain ⟨u, hu, hbound⟩ := csInnerSeries_deriv_summable_bound α
  have hSD : Summable (fun n => deriv (fun y => csCoeff α n * hermiteFunction n y) x) :=
    (hu.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hbound n x)).of_norm
  simp only [Complex.real_smul]
  rw [← tsum_mul_left (a := (↑x : ℂ))]
  conv_lhs => rw [← tsum_mul_left (a := (-Complex.I : ℂ))]
  conv_lhs => rw [← tsum_mul_left (a := (Complex.I : ℂ))]
  rw [← (hS.mul_left _).tsum_add (hSD.mul_left _ |>.mul_left _)]
  rw [← tsum_mul_left (a := (↑(1 / Real.sqrt 2) : ℂ))]

private theorem annihilationOp_csInnerSeries (α : ℂ) (x : ℝ) :
    annihilationOp (csInnerSeries α) x =
    ∑' n, csCoeff α n * annihilationOp (hermiteFunction n) x := by
  rw [annihilationOp_tsum_exchange]
  congr 1; ext n
  exact annihilationOp_const_mul (csCoeff α n) (hermiteFunction n) x

private theorem csCoeff_annihilation_shift (α : ℂ) (n : ℕ) (x : ℝ) :
    csCoeff α (n + 1) * annihilationOp (hermiteFunction (n + 1)) x =
    α * (csCoeff α n * hermiteFunction n x) := by
  rw [annihilationOp_hermiteFunction_succ]
  rw [← mul_assoc, csCoeff_shift]
  ring

private theorem annihilation_series_eq (α : ℂ) (x : ℝ)
    (hsumm : Summable (fun n => csCoeff α n * annihilationOp (hermiteFunction n) x)) :
    ∑' n, csCoeff α n * annihilationOp (hermiteFunction n) x =
    α * csInnerSeries α x := by
  rw [hsumm.tsum_eq_zero_add]
  simp only [annihilationOp_vacuum, mul_zero, zero_add]
  simp_rw [csCoeff_annihilation_shift]
  rw [tsum_mul_left]
  rfl

private theorem csInnerSeries_annihilation_summable (α : ℂ) (x : ℝ) :
    Summable (fun n => csCoeff α n * annihilationOp (hermiteFunction n) x) := by
  apply (summable_nat_add_iff 1).mp
  have heq : (fun n => csCoeff α (n + 1) * annihilationOp (hermiteFunction (n + 1)) x) =
      (fun n => α * (csCoeff α n * hermiteFunction n x)) :=
    funext (fun n => csCoeff_annihilation_shift α n x)
  rw [heq]
  exact (csInnerSeries_summable α x).mul_left α

theorem coherentState_eigenstate (α : ℂ) (x : ℝ) :
    annihilationOp (coherentState α) x = α * coherentState α x := by
  set K := Complex.exp (-(Complex.normSq α / 2 : ℂ))
  have hcs : coherentState α = fun y => K * csInnerSeries α y :=
    funext fun y => coherentState_eq α y
  rw [hcs, show annihilationOp (fun y => K * csInnerSeries α y) x =
    K * annihilationOp (csInnerSeries α) x from annihilationOp_const_mul _ _ x]
  rw [annihilationOp_csInnerSeries]
  rw [annihilation_series_eq α x (csInnerSeries_annihilation_summable α x)]
  ring

end PhysProof

namespace PhysProof
assert_no_sorry HO_ground_state_energy
assert_no_sorry ccr
assert_no_sorry coherentState
assert_no_sorry hermiteFunction
assert_no_sorry hermiteFunction_eigenstate
assert_no_sorry hermiteFunction_smooth
assert_no_sorry hermiteFunction_contDiff
assert_no_sorry coherentState_eigenstate
assert_no_sorry hermiteFunction_orthonormal
assert_no_sorry creation_annihilation_L2_adjoint
assert_no_sorry hermiteFunction_deriv_product_integrable
assert_no_sorry hermiteFunction_product_integrable
assert_no_sorry hermiteFunction_x_product_integrable
assert_no_sorry hermiteFunction_gaussian_envelope
assert_no_sorry hermiteFunction_succ_deriv
assert_no_sorry summable_sqrt_rpow_div_sqrt_factorial
assert_no_sorry integral_sq_exp_neg_sq
assert_no_sorry hermiteFunction_deriv_L2_sq
assert_no_sorry csInnerSeries_deriv_summable_bound
assert_no_sorry hermiteFunction_pointwise_bound
assert_no_sorry hermiteFunction_deriv_pointwise_bound
assert_no_sorry hermiteFunction_agmon_squared
end PhysProof
