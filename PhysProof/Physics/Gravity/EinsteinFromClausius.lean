import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.ClausiusHorizon
import PhysProof.Physics.Quantum.JacobsonDerivation

/-! Einstein's Equation from the Clausius Relation — Jacobson's 1995 argument in one 4D chart: assuming heat = T dS (S = ηA) on a horizon per null direction, Raychaudhuri's equation and ∇T = 0, the field equation holds with constant Λ. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.EinsteinFromClausius

open CoordinateCurvature ClausiusHorizon Jacobson

abbrev Coordinates := Fin 4 → ℝ

def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

def quad (B : Matrix (Fin 4) (Fin 4) ℝ) (u v : Coordinates) : ℝ := u ⬝ᵥ (B *ᵥ v)

def IsLorentzianAt (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) : Prop :=
  ∃ P : Matrix (Fin 4) (Fin 4) ℝ, P.det ≠ 0 ∧ Pᵀ * g x * P = eta

set_option genInjectivity false in
set_option genSizeOfSpec false in
seal ricciMatrix in
structure LocalHorizon (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x k : Coordinates) where
  δ : ℝ
  path : ℝ → Coordinates
  velocity : ℝ → Coordinates
  start : path 0 = x
  direction : velocity 0 = k
  path_deriv : ∀ l ∈ Ioo (-δ) δ, HasDerivAt path (velocity l) l
  geodesic : ∀ l ∈ Ioo (-δ) δ, ∀ a, HasDerivAt (fun s => velocity s a)
    (-∑ b, ∑ c, christoffel g a b c (path l) * velocity l b * velocity l c) l
  generator : Generator (fun l => quad (ricciMatrix g (path l)) (velocity l) (velocity l))
    (fun l => quad (T (path l)) (velocity l) (velocity l)) δ

def ClausiusOnLocalHorizons (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set Coordinates) (ħ η : ℝ) : Prop :=
  ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
    ∃ κ > 0, ∃ H : LocalHorizon g T x k, H.generator.ClausiusLeadingOrder ħ κ η

def bilinForm (B : Matrix (Fin 4) (Fin 4) ℝ) (hB : Bᵀ = B) : SymBilinForm where
  toFun u v := quad B u v
  symm u v := by
    unfold quad
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, dotProduct_comm]
  bilin_left a u v w := by simp [quad, add_dotProduct, smul_dotProduct]
  bilin_right a u v w := by
    simp [quad, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul]

theorem quad_eta (u v : Coordinates) : quad eta u v = minkowskiMetric.toFun u v := by
  simp only [quad, eta, minkowskiMetric, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  simp

theorem quad_congr (P B : Matrix (Fin 4) (Fin 4) ℝ) (u v : Coordinates) :
    quad (Pᵀ * B * P) u v = quad B (P *ᵥ u) (P *ᵥ v) := by
  unfold quad
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Pᵀ,
    Matrix.vecMul_transpose]

theorem quad_single (B : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    quad B (Pi.single a 1) (Pi.single b 1) = B a b := by
  simp [quad]

theorem null_quadratic_form_proportional {G B : Matrix (Fin 4) (Fin 4) ℝ} (hB : Bᵀ = B)
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.det ≠ 0) (hG : Pᵀ * G * P = eta)
    (hnull : ∀ k, quad G k k = 0 → quad B k k = 0) : ∃ f : ℝ, B = f • G := by
  have hB' : (Pᵀ * B * P)ᵀ = Pᵀ * B * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
  obtain ⟨f, hf⟩ := null_determines_tensor (bilinForm _ hB') fun k hk => by
    change quad (Pᵀ * B * P) k k = 0
    rw [quad_congr]
    apply hnull
    rw [← quad_congr, hG, quad_eta]
    exact hk
  refine ⟨f, ?_⟩
  have hmat : Pᵀ * B * P = Pᵀ * (f • G) * P := by
    ext a b
    have h := hf (Pi.single a 1) (Pi.single b 1)
    change quad (Pᵀ * B * P) _ _ = _ at h
    rw [quad_single, ← quad_eta, quad_single] at h
    rw [h, ← hG, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
  have hut : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det Pᵀ).mpr
    (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose]))
  exact hut.mul_left_cancel (hu.mul_right_cancel hmat)

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}

theorem null_equation_of_clausius {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hC : ClausiusOnLocalHorizons g T U ħ η) {x : Coordinates} (hx : x ∈ U) {k : Coordinates}
    (hk : quad (g x) k k = 0) :
    quad (ricciMatrix g x) k k = 2 * Real.pi / (ħ * η) * quad (T x) k k := by
  obtain ⟨κ, hκ, H, hH⟩ := hC x hx k hk
  have h := (H.generator.clausius_iff hħ hκ hη).mp hH
  simpa only [H.start, H.direction] using h

theorem raise_add_smul (A B : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (x : Coordinates) : raise g (fun y => c • A y + B y) x = c • raise g A x + raise g B x := by
  simp only [raise, Matrix.mul_add, Matrix.mul_smul]

theorem divergence_congr (hU : IsOpen U) {A B : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ y ∈ U, A y = B y) {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g A e x = divergence g B e x := by
  have hr : ∀ y ∈ U, raise g A y = raise g B y := fun y hy => by rw [raise, raise, h y hy]
  unfold divergence
  rw [hr x hx, Finset.sum_congr rfl fun d _ => pd_congr hU (fun y hy => by rw [hr y hy]) hx d]

theorem divergence_smul_add (hg : IsMetricOn g U) {A B : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Smooth U A) (hB : Smooth U B) (c : ℝ) {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (fun y => c • A y + B y) e x = c * divergence g A e x + divergence g B e x := by
  have hrA : Smooth U (raise g A) := hg.smooth_inv.mul hA
  have hrB : Smooth U (raise g B) := hg.smooth_inv.mul hB
  have hd : ∀ d, pd d (fun y => raise g (fun y => c • A y + B y) y d e) x =
      c * pd d (fun y => raise g A y d e) x + pd d (fun y => raise g B y d e) x := by
    intro d
    have hdA := hrA.apply_differentiableAt hg.isOpen hx d e
    have hdB := hrB.apply_differentiableAt hg.isOpen hx d e
    rw [← pd_const_mul c hdA, ← pd_add (hdA.const_mul c) hdB]
    exact pd_congr hg.isOpen (fun y _ => by rw [raise_add_smul]; rfl) hx d
  unfold divergence
  simp only [hd]
  simp only [raise_add_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
  simp only [mul_left_comm c]
  ring

theorem raise_trace_metric (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) (f : ℝ) :
    ∑ d, ((g x)⁻¹ * (f • g x)) d d = 4 * f := by
  rw [Matrix.mul_smul, hg.inv_mul hx]
  simp

theorem einstein_equation_of_clausius (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hC : ClausiusOnLocalHorizons g T U ħ η) :
    ∃ Λ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (2 * Real.pi / (ħ * η)) • T x := by
  have hRsymm : ∀ x ∈ U, (ricciMatrix g x)ᵀ = ricciMatrix g x := fun x hx => by
    ext b d
    exact hg.ricci_symm hx d b
  set c := 2 * Real.pi / (ħ * η) with hc
  have hpoint : ∀ x ∈ U, ∃ f : ℝ, ricciMatrix g x - c • T x = f • g x := by
    intro x hx
    obtain ⟨P, hP, hPg⟩ := hsig x hx
    refine null_quadratic_form_proportional ?_ hP hPg fun k hk => ?_
    · rw [Matrix.transpose_sub, Matrix.transpose_smul, hRsymm x hx, hTsymm x hx]
    · have h := null_equation_of_clausius hħ hη hC hx hk
      have hsub : quad (ricciMatrix g x - c • T x) k k =
          quad (ricciMatrix g x) k k - c * quad (T x) k k := by
        simp [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      rw [hsub, h, sub_self]
  set f : Coordinates → ℝ := fun x =>
    (scalarCurvature g x - c * ∑ d, raise g T x d d) / 4 with hf
  have hric : ∀ x ∈ U, ricciMatrix g x = c • T x + f x • g x := by
    intro x hx
    obtain ⟨f₀, h₀⟩ := hpoint x hx
    have h1 : ricciMatrix g x = c • T x + f₀ • g x := by rw [← h₀]; abel
    have h2 : scalarCurvature g x = c * ∑ d, raise g T x d d + 4 * f₀ := by
      rw [scalarCurvature_eq hg hx, ← raise_trace_metric hg hx f₀, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [raise, h1, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, raise]
    have h3 : f x = f₀ := by simp only [hf]; rw [h2]; ring
    rw [h3, h1]
  have hfs : ContDiffOn ℝ ∞ f U := by
    have htr : ContDiffOn ℝ ∞ (fun x => ∑ d, raise g T x d d) U :=
      ContDiffOn.sum fun d _ => (hg.smooth_inv.mul hT) d d
    exact (hg.smooth_scalarCurvature.sub (contDiffOn_const.mul htr)).div_const 4
  have hfg : Smooth U fun y => f y • g y := fun a b => hfs.mul (hg.smooth a b)
  have hgrad : ∀ x ∈ U, ∀ e, pd e (fun y => f y - 1 / 2 * scalarCurvature g y) x = 0 := by
    intro x hx e
    have h1 := contracted_bianchi hg hx e
    rw [divergence_congr hg.isOpen hric hx e, divergence_smul_add hg hT hfg c hx e,
      hcons x hx e, divergence_smul_metric hg hx (f := f) e] at h1
    have hdR := differentiableAt_of_smoothOn hg.isOpen hg.smooth_scalarCurvature hx
    rw [pd_sub (differentiableAt_of_smoothOn hg.isOpen hfs hx) (hdR.const_mul _),
      pd_const_mul _ hdR]
    linarith
  have hds : ContDiffOn ℝ ∞ (fun y => f y - 1 / 2 * scalarCurvature g y) U :=
    hfs.sub (contDiffOn_const.mul hg.smooth_scalarCurvature)
  obtain ⟨a, ha⟩ := hg.isOpen.exists_is_const_of_fderiv_eq_zero hconn
    (hds.differentiableOn (by simp)) (fun x hx => by
      ext v
      have hv : v = ∑ e, v e • (Pi.single e 1 : Coordinates) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      have hz : fderiv ℝ (fun y => f y - 1 / 2 * scalarCurvature g y) x v = 0 := by
        conv_lhs => rw [hv, map_sum]
        exact Finset.sum_eq_zero fun e _ => by
          rw [map_smul]
          exact (congrArg (v e • ·) (hgrad x hx e)).trans (smul_zero _)
      exact hz)
  refine ⟨-a, fun x hx => ?_⟩
  have hfa : f x = a + scalarCurvature g x / 2 := by
    have := ha x hx
    linarith
  rw [hric x hx, hfa, add_smul, neg_smul]
  abel

theorem einstein_equation_newton_constant (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G)
    (hC : ClausiusOnLocalHorizons g T U ħ (1 / (4 * G * ħ))) :
    ∃ Λ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (8 * Real.pi * G) • T x := by
  have hη : 0 < 1 / (4 * G * ħ) := by positivity
  have hc : 2 * Real.pi / (ħ * (1 / (4 * G * ħ))) = 8 * Real.pi * G := by
    field_simp
    ring
  obtain ⟨Λ, h⟩ := einstein_equation_of_clausius hg hconn hsig hT hTsymm hcons hħ hη hC
  exact ⟨Λ, fun x hx => by rw [h x hx, hc]⟩

theorem clausius_of_einstein_equation {ħ G κ Λ : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hκ : 0 < κ)
    {x k : Coordinates} (hk : quad (g x) k k = 0)
    (hE : ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x = (8 * Real.pi * G) • T x)
    (H : LocalHorizon g T x k) :
    H.generator.ClausiusLeadingOrder ħ κ (1 / (4 * G * ħ)) := by
  have hη : 0 < 1 / (4 * G * ħ) := by positivity
  refine (H.generator.clausius_iff hħ hκ hη).mpr ?_
  simp only [H.start, H.direction]
  have hc : 2 * Real.pi / (ħ * (1 / (4 * G * ħ))) = 8 * Real.pi * G := by
    field_simp
    ring
  have h := congrArg (fun B => quad B k k) hE
  simp only [quad, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h hk ⊢
  rw [hk] at h
  rw [hc]
  linarith

theorem ricci_eta (b d : Fin 4) (x : Coordinates) : ricci (fun _ => eta) b d x = 0 := by
  have h : ∀ i j k, christoffel (fun _ : Coordinates => eta) i j k = fun _ => 0 := by
    intro i j k
    ext y
    simp [christoffel, pd_const]
  simp [ricci, riemann, h, pd_const]

def flatHorizon (x k : Coordinates) : LocalHorizon (fun _ => eta) (fun _ => 0) x k where
  δ := 1
  path l := x + l • k
  velocity _ := k
  start := by simp
  direction := rfl
  path_deriv l _ := by
    simpa using ((hasDerivAt_id l).smul_const k).const_add x
  geodesic l _ a := by
    have h : ∀ i j m, christoffel (fun _ : Coordinates => eta) i j m = fun _ => 0 := by
      intro i j m
      ext y
      simp [christoffel, pd_const]
    simpa [h] using hasDerivAt_const l (k a)
  generator :=
    { expansion := fun _ => 0
      shearMinusTwistSq := fun _ => 0
      area := fun _ => 1
      pos := one_pos
      raychaudhuri := fun l _ => by
        have h : quad (ricciMatrix (fun _ => eta) (x + l • k)) k k = 0 := by
          have : ricciMatrix (fun _ => eta) (x + l • k) = 0 := by
            ext b d
            exact ricci_eta b d _
          simp [this, quad]
        simpa [h] using hasDerivAt_const l (0 : ℝ)
      area_deriv := fun l _ => by simpa using hasDerivAt_const l (1 : ℝ)
      expansion_zero := rfl
      shear_twist_zero := rfl
      area_zero := rfl
      energy_continuous := by simpa [quad] using continuousOn_const }

theorem flat_vacuum_satisfies_clausius :
    ClausiusOnLocalHorizons (fun _ => eta) (fun _ => 0) univ 1 1 := by
  intro x _ k _
  refine ⟨1, one_pos, flatHorizon x k,
    ((flatHorizon x k).generator.clausius_iff one_pos one_pos one_pos).mpr ?_⟩
  have : ricciMatrix (fun _ => eta) ((flatHorizon x k).path 0) = 0 := by
    ext b d
    exact ricci_eta b d _
  simp [this, quad]

end PhysProof.EinsteinFromClausius

assert_no_sorry PhysProof.EinsteinFromClausius.einstein_equation_newton_constant
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_newton_constant
assert_no_sorry PhysProof.EinsteinFromClausius.clausius_of_einstein_equation
assert_pure_kernel PhysProof.EinsteinFromClausius.clausius_of_einstein_equation
assert_no_sorry PhysProof.EinsteinFromClausius.flat_vacuum_satisfies_clausius
assert_pure_kernel PhysProof.EinsteinFromClausius.flat_vacuum_satisfies_clausius
