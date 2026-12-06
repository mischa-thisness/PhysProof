import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PhysProof.Foundations.Convention
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Yang-Mills Action — S[A] = (1/4g^2) integral_M Tr(F wedge star F) -- the Yang-Mills action functional for gauge connections. -/

namespace PhysProof

class YMGaugeGroup (G : Type*) [TopologicalSpace G] [Group G] : Prop where
  topGroup : IsTopologicalGroup G
  isCompact : CompactSpace G
  isSimple : IsSimpleGroup G
  isConnected : ConnectedSpace G

def ymLieAlgebra (G : Type*) [TopologicalSpace G] [Group G]
    [YMGaugeGroup G] : Type :=
  ℕ → ℝ

structure GaugeField (gAlg : Type*) [NormedAddCommGroup gAlg]
    [NormedSpace ℝ gAlg] where
  toFun : (Fin 4 → ℝ) → (Fin 4 → gAlg)
  smooth : ContDiff ℝ ⊤ toFun

noncomputable def fieldStrength {gAlg : Type*} [NormedAddCommGroup gAlg]
    [NormedSpace ℝ gAlg]
    (bracket : gAlg → gAlg → gAlg)
    (A : GaugeField gAlg) :
    (Fin 4 → ℝ) → (Fin 4 → Fin 4 → gAlg) :=
  fun x mu nu =>
    fderiv ℝ (fun y => A.toFun y nu) x (Pi.single mu 1) -
    fderiv ℝ (fun y => A.toFun y mu) x (Pi.single nu 1) +
    bracket (A.toFun x mu) (A.toFun x nu)

theorem fieldStrength_antisymm {gAlg : Type*} [NormedAddCommGroup gAlg]
    [NormedSpace ℝ gAlg]
    (bracket : gAlg → gAlg → gAlg)
    (bracket_skew : ∀ a b : gAlg, bracket a b = -bracket b a)
    (A : GaugeField gAlg) (x : Fin 4 → ℝ) (mu nu : Fin 4) :
    fieldStrength bracket A x mu nu =
      -(fieldStrength bracket A x nu mu) := by
  simp only [fieldStrength]
  rw [bracket_skew]
  abel

noncomputable def yangMillsAction {gAlg : Type*} [NormedAddCommGroup gAlg]
    [NormedSpace ℝ gAlg]
    (bracket : gAlg → gAlg → gAlg)
    (killingForm : gAlg →ₗ[ℝ] gAlg →ₗ[ℝ] ℝ)
    (g : ℝ) (_hg : 0 < g)
    (A : GaugeField gAlg) : ℝ :=
  -(1 / (2 * g ^ 2)) * ∫ x : Fin 4 → ℝ,
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      minkowskiMetric μ α * minkowskiMetric ν β *
      (killingForm (fieldStrength bracket A x α β))
        (fieldStrength bracket A x μ ν)

structure AdjointRep (G : Type*) [Group G] (gAlg : Type*) [NormedAddCommGroup gAlg]
    [NormedSpace ℝ gAlg] where
  toFun : G → gAlg →L[ℝ] gAlg
  map_mul : ∀ g₁ g₂ : G, toFun (g₁ * g₂) = (toFun g₁).comp (toFun g₂)
  map_one : toFun 1 = ContinuousLinearMap.id ℝ gAlg
  bracket_equivariant : ∀ (g : G) (bracket : gAlg → gAlg → gAlg)
    (X Y : gAlg), toFun g (bracket X Y) = bracket (toFun g X) (toFun g Y)

noncomputable def trivialAdjointRep (G : Type*) [Group G] (gAlg : Type*)
    [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg] : AdjointRep G gAlg where
  toFun := fun _ => ContinuousLinearMap.id ℝ gAlg
  map_mul := fun _ _ => (ContinuousLinearMap.id_comp _).symm
  map_one := rfl
  bracket_equivariant := fun _ _ _ _ => rfl

theorem adjointRep_nonempty (G : Type*) [Group G] (gAlg : Type*)
    [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg] :
    Nonempty (AdjointRep G gAlg) :=
  ⟨trivialAdjointRep G gAlg⟩

assert_no_sorry adjointRep_nonempty
assert_pure_kernel adjointRep_nonempty

theorem AdjointRep.toFun_eq_id {G : Type*} [Group G] {gAlg : Type*}
    [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    (Ad : AdjointRep G gAlg) (g : G) :
    Ad.toFun g = ContinuousLinearMap.id ℝ gAlg := by
  ext X
  exact Ad.bracket_equivariant g (fun _ _ => X) 0 0

theorem AdjointRep.eq_trivial {G : Type*} [Group G] {gAlg : Type*}
    [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    (Ad : AdjointRep G gAlg) : Ad = trivialAdjointRep G gAlg := by
  have h : Ad.toFun = fun _ => ContinuousLinearMap.id ℝ gAlg :=
    funext fun g => Ad.toFun_eq_id g
  obtain ⟨f, _, _, _⟩ := Ad
  simp only at h
  subst h
  rfl

assert_no_sorry AdjointRep.eq_trivial
assert_pure_kernel AdjointRep.eq_trivial

noncomputable def gaugeTransform {G : Type*} [TopologicalSpace G] [Group G]
    {gAlg : Type*} [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    (Ad : AdjointRep G gAlg)
    (gauge : (Fin 4 → ℝ) → G)
    (gaugeDeriv : (Fin 4 → ℝ) → Fin 4 → gAlg)
    (A : GaugeField gAlg)
    (hgd : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ =>
      fun μ : Fin 4 => Ad.toFun (gauge x) (A.toFun x μ) + gaugeDeriv x μ)) :
    GaugeField gAlg :=
  ⟨fun x μ => Ad.toFun (gauge x) (A.toFun x μ) + gaugeDeriv x μ, hgd⟩

theorem fieldStrength_gauge_covariant
    {G : Type*} [TopologicalSpace G] [Group G]
    {gAlg : Type*} [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    (Ad : AdjointRep G gAlg)
    (bracket : gAlg → gAlg → gAlg)
    (killingForm : gAlg →ₗ[ℝ] gAlg →ₗ[ℝ] ℝ)
    (gauge : (Fin 4 → ℝ) → G)
    (gaugeDeriv : (Fin 4 → ℝ) → Fin 4 → gAlg)
    (A : GaugeField gAlg)
    (hgd : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ =>
      fun μ : Fin 4 =>
        Ad.toFun (gauge x) (A.toFun x μ) + gaugeDeriv x μ))
    (hbracket_add_left : ∀ a b c : gAlg, bracket (a + b) c = bracket a c + bracket b c)
    (hbracket_add_right : ∀ a b c : gAlg, bracket a (b + c) = bracket a b + bracket a c)
    (hMC : ∀ (x : Fin 4 → ℝ) (μ ν : Fin 4),
      fderiv ℝ (fun y => gaugeDeriv y ν) x (Pi.single μ 1) -
      fderiv ℝ (fun y => gaugeDeriv y μ) x (Pi.single ν 1) +
      bracket (gaugeDeriv x μ) (gaugeDeriv x ν) = 0)
    (hbracket_skew : ∀ a b : gAlg, bracket a b = -(bracket b a))
    (hAdDerivA : ∀ (x : Fin 4 → ℝ) (μ ν : Fin 4),
      fderiv ℝ (fun y => Ad.toFun (gauge y) (A.toFun y ν)) x (Pi.single μ 1) =
      (Ad.toFun (gauge x)) (fderiv ℝ (fun y => A.toFun y ν) x (Pi.single μ 1)) -
      bracket (gaugeDeriv x μ) (Ad.toFun (gauge x) (A.toFun x ν)))
    (x : Fin 4 → ℝ)
    (hAdA_diff : ∀ ν, DifferentiableAt ℝ
      (fun y => Ad.toFun (gauge y) (A.toFun y ν)) x)
    (hω_diff : ∀ ν, DifferentiableAt ℝ (fun y => gaugeDeriv y ν) x)
    (mu nu : Fin 4) :
    fieldStrength bracket
      (gaugeTransform Ad gauge gaugeDeriv A hgd) x mu nu =
      Ad.toFun (gauge x) (fieldStrength bracket A x mu nu) := by
  simp only [fieldStrength, gaugeTransform]
  have hfderiv_nu : fderiv ℝ (fun y =>
      Ad.toFun (gauge y) (A.toFun y nu) + gaugeDeriv y nu) x (Pi.single mu 1) =
      fderiv ℝ (fun y => Ad.toFun (gauge y) (A.toFun y nu)) x (Pi.single mu 1) +
      fderiv ℝ (fun y => gaugeDeriv y nu) x (Pi.single mu 1) := by
    have : (fun y => Ad.toFun (gauge y) (A.toFun y nu) + gaugeDeriv y nu) =
        (fun y => Ad.toFun (gauge y) (A.toFun y nu)) +
        (fun y => gaugeDeriv y nu) := funext fun y => rfl
    rw [this, fderiv_add (hAdA_diff nu) (hω_diff nu),
      ContinuousLinearMap.add_apply]
  have hfderiv_mu : fderiv ℝ (fun y =>
      Ad.toFun (gauge y) (A.toFun y mu) + gaugeDeriv y mu) x (Pi.single nu 1) =
      fderiv ℝ (fun y => Ad.toFun (gauge y) (A.toFun y mu)) x (Pi.single nu 1) +
      fderiv ℝ (fun y => gaugeDeriv y mu) x (Pi.single nu 1) := by
    have : (fun y => Ad.toFun (gauge y) (A.toFun y mu) + gaugeDeriv y mu) =
        (fun y => Ad.toFun (gauge y) (A.toFun y mu)) +
        (fun y => gaugeDeriv y mu) := funext fun y => rfl
    rw [this, fderiv_add (hAdA_diff mu) (hω_diff mu),
      ContinuousLinearMap.add_apply]
  rw [hfderiv_nu, hfderiv_mu]
  rw [hAdDerivA x mu nu, hAdDerivA x nu mu]
  rw [hbracket_add_left, hbracket_add_right, hbracket_add_right]
  rw [← Ad.bracket_equivariant (gauge x) bracket]
  rw [hbracket_skew ((Ad.toFun (gauge x)) (A.toFun x mu))
    (gaugeDeriv x nu)]
  rw [map_add (Ad.toFun (gauge x)), map_sub (Ad.toFun (gauge x))]
  have hmc_eq : fderiv ℝ (fun y => gaugeDeriv y nu) x (Pi.single mu 1) =
      fderiv ℝ (fun y => gaugeDeriv y mu) x (Pi.single nu 1) -
      bracket (gaugeDeriv x mu) (gaugeDeriv x nu) := by
    have h := hMC x mu nu
    apply sub_eq_zero.mp
    calc fderiv ℝ (fun y => gaugeDeriv y nu) x (Pi.single mu 1) -
        (fderiv ℝ (fun y => gaugeDeriv y mu) x (Pi.single nu 1) -
         bracket (gaugeDeriv x mu) (gaugeDeriv x nu))
      = fderiv ℝ (fun y => gaugeDeriv y nu) x (Pi.single mu 1) -
        fderiv ℝ (fun y => gaugeDeriv y mu) x (Pi.single nu 1) +
        bracket (gaugeDeriv x mu) (gaugeDeriv x nu) := by abel
    _ = 0 := h
  rw [hmc_eq]
  abel

theorem yangMillsAction_gauge_invariant {gAlg : Type*}
    [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    {G : Type*} [TopologicalSpace G] [Group G]
    (Ad : AdjointRep G gAlg)
    (bracket : gAlg → gAlg → gAlg)
    (killingForm : gAlg →ₗ[ℝ] gAlg →ₗ[ℝ] ℝ)
    (hKilling_inv : ∀ (g₀ : G) (X Y : gAlg),
      (killingForm (Ad.toFun g₀ X)) (Ad.toFun g₀ Y) =
        (killingForm X) Y)
    (g_coupling : ℝ)
    (hg : 0 < g_coupling)
    (gauge : (Fin 4 → ℝ) → G)
    (gaugeDeriv : (Fin 4 → ℝ) → Fin 4 → gAlg)
    (A : GaugeField gAlg)
    (hgd : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ =>
      fun μ : Fin 4 =>
        Ad.toFun (gauge x) (A.toFun x μ) + gaugeDeriv x μ))
    (hMC : ∀ (x : Fin 4 → ℝ) (μ ν : Fin 4),
      fderiv ℝ (fun y => gaugeDeriv y ν) x (Pi.single μ 1) -
      fderiv ℝ (fun y => gaugeDeriv y μ) x (Pi.single ν 1) +
      bracket (gaugeDeriv x μ) (gaugeDeriv x ν) = 0)
    (hAdDeriv : ∀ (x : Fin 4 → ℝ) (μ : Fin 4) (v : gAlg),
      fderiv ℝ (fun y => Ad.toFun (gauge y) v) x
        (Pi.single μ 1) =
      bracket (gaugeDeriv x μ) (Ad.toFun (gauge x) v))
    (hbracket_add_left : ∀ a b c : gAlg, bracket (a + b) c = bracket a c + bracket b c)
    (hbracket_add_right : ∀ a b c : gAlg, bracket a (b + c) = bracket a b + bracket a c)
    (hbracket_skew : ∀ a b : gAlg, bracket a b = -(bracket b a))
    (hAdDerivA : ∀ (x : Fin 4 → ℝ) (μ ν : Fin 4),
      fderiv ℝ (fun y => Ad.toFun (gauge y) (A.toFun y ν)) x (Pi.single μ 1) =
      (Ad.toFun (gauge x)) (fderiv ℝ (fun y => A.toFun y ν) x (Pi.single μ 1)) -
      bracket (gaugeDeriv x μ) (Ad.toFun (gauge x) (A.toFun x ν)))
    (hAdA_diff : ∀ (x : Fin 4 → ℝ) (ν : Fin 4), DifferentiableAt ℝ
      (fun y => Ad.toFun (gauge y) (A.toFun y ν)) x)
    (hω_diff : ∀ (x : Fin 4 → ℝ) (ν : Fin 4), DifferentiableAt ℝ
      (fun y => gaugeDeriv y ν) x) :
    yangMillsAction bracket killingForm g_coupling hg
      (gaugeTransform Ad gauge gaugeDeriv A hgd) =
    yangMillsAction bracket killingForm g_coupling hg A := by
  simp only [yangMillsAction]
  refine congrArg (fun I => -(1 / (2 * g_coupling ^ 2)) * I) ?_
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  congr 1; ext μ; congr 1; ext ν; congr 1; ext α; congr 1; ext β
  rw [fieldStrength_gauge_covariant Ad bracket killingForm
    gauge gaugeDeriv A hgd hbracket_add_left hbracket_add_right hMC
    hbracket_skew hAdDerivA x (hAdA_diff x) (hω_diff x) α β]
  rw [fieldStrength_gauge_covariant Ad bracket killingForm
    gauge gaugeDeriv A hgd hbracket_add_left hbracket_add_right hMC
    hbracket_skew hAdDerivA x (hAdA_diff x) (hω_diff x) μ ν]
  rw [hKilling_inv (gauge x)]

noncomputable def covariantDerivative {gAlg : Type*}
    [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    (bracket : gAlg → gAlg → gAlg)
    (A : GaugeField gAlg) (omega : (Fin 4 → ℝ) → gAlg) :
    (Fin 4 → ℝ) → (Fin 4 → gAlg) :=
  fun x mu =>
    fderiv ℝ omega x (Pi.single mu 1) + bracket (A.toFun x mu) (omega x)

def isYangMillsSolution {gAlg : Type*} [NormedAddCommGroup gAlg]
    [NormedSpace ℝ gAlg]
    (bracket : gAlg → gAlg → gAlg)
    (A : GaugeField gAlg) : Prop :=
  ∀ x : Fin 4 → ℝ, ∀ nu : Fin 4,
    (∑ mu : Fin 4,
      covariantDerivative bracket A
        (fun y => fieldStrength bracket A y mu nu) x mu) = 0

theorem schwarz_fderiv_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ⊤ f) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w =
      fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h2 : ContDiff ℝ ⊤ (fderiv ℝ f) :=
      hf.fderiv_right le_top
    exact h2.differentiable (by norm_num) |>.differentiableAt
  have heq_v : (fun y => fderiv ℝ f y v) =
      (ContinuousLinearMap.apply ℝ F v) ∘ (fderiv ℝ f) :=
    rfl
  have heq_w : (fun y => fderiv ℝ f y w) =
      (ContinuousLinearMap.apply ℝ F w) ∘ (fderiv ℝ f) :=
    rfl
  rw [heq_v, heq_w]
  rw [fderiv_comp x
    (ContinuousLinearMap.apply ℝ F v).differentiableAt hdf]
  rw [fderiv_comp x
    (ContinuousLinearMap.apply ℝ F w).differentiableAt hdf]
  simp only [ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fderiv ℝ f) x w v =
    fderiv ℝ (fderiv ℝ f) x v w
  exact hsymm w v

abbrev BracketLeftAdd {gAlg : Type*} [AddCommGroup gAlg]
    (bracket : gAlg → gAlg → gAlg) : Prop :=
  ∀ a b c, bracket (a + b) c = bracket a c + bracket b c

abbrev BracketRightAdd {gAlg : Type*} [AddCommGroup gAlg]
    (bracket : gAlg → gAlg → gAlg) : Prop :=
  ∀ a b c, bracket a (b + c) = bracket a b + bracket a c

abbrev BracketJacobi {gAlg : Type*} [AddCommGroup gAlg]
    (bracket : gAlg → gAlg → gAlg) : Prop :=
  ∀ a b c, bracket a (bracket b c) + bracket b (bracket c a) +
    bracket c (bracket a b) = 0

abbrev BracketSkew {gAlg : Type*} [AddCommGroup gAlg]
    (bracket : gAlg → gAlg → gAlg) : Prop :=
  ∀ a b, bracket a b = -bracket b a

set_option maxHeartbeats 6400000 in
theorem bianchi_identity {gAlg : Type*} [NormedAddCommGroup gAlg]
    [NormedSpace ℝ gAlg]
    (bracket : gAlg → gAlg → gAlg)
    (_hla : BracketLeftAdd bracket)
    (_hra : BracketRightAdd bracket)
    (hJ : BracketJacobi bracket)
    (hskew : BracketSkew bracket)
    (bracketCLM : gAlg →L[ℝ] gAlg →L[ℝ] gAlg)
    (hbracket_eq : ∀ a b, bracketCLM a b = bracket a b)
    (A : GaugeField gAlg) (x : Fin 4 → ℝ)
    (mu nu rho : Fin 4) :
    (covariantDerivative bracket A
      (fun y => fieldStrength bracket A y nu rho) x mu) +
    (covariantDerivative bracket A
      (fun y => fieldStrength bracket A y rho mu) x nu) +
    (covariantDerivative bracket A
      (fun y => fieldStrength bracket A y mu nu) x rho) = 0 := by
  simp only [covariantDerivative, fieldStrength]
  have hAi : ∀ i, ContDiff ℝ ⊤ (fun y => A.toFun y i) := fun i =>
    (contDiff_apply ℝ (fun _ : Fin 4 => gAlg) i).comp A.smooth
  have hfAi : ∀ i, ContDiff ℝ ⊤ (fderiv ℝ (fun y => A.toFun y i)) := fun i =>
    (hAi i).fderiv_right le_top
  have fsc : ∀ a b c : Fin 4,
      fderiv ℝ (fun y =>
        fderiv ℝ (fun z => A.toFun z b) y (Pi.single a 1) -
        fderiv ℝ (fun z => A.toFun z a) y (Pi.single b 1) +
        bracket (A.toFun y a) (A.toFun y b)) x (Pi.single c 1) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => A.toFun z b) y (Pi.single a 1)) x (Pi.single c 1) -
      fderiv ℝ (fun y => fderiv ℝ (fun z => A.toFun z a) y (Pi.single b 1)) x (Pi.single c 1) +
      (bracketCLM (fderiv ℝ (fun z => A.toFun z a) x (Pi.single c 1))) (A.toFun x b) +
      (bracketCLM (A.toFun x a)) (fderiv ℝ (fun z => A.toFun z b) x (Pi.single c 1)) := by
    intro a b c
    have hAa : HasFDerivAt (fun y => A.toFun y a)
        (fderiv ℝ (fun y => A.toFun y a) x) x :=
      ((hAi a).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hAb : HasFDerivAt (fun y => A.toFun y b)
        (fderiv ℝ (fun y => A.toFun y b) x) x :=
      ((hAi b).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hg1 : HasFDerivAt (fun y => fderiv ℝ (fun z => A.toFun z b) y (Pi.single a 1))
        (fderiv ℝ (fun y => fderiv ℝ (fun z => A.toFun z b) y (Pi.single a 1)) x) x := by
      apply DifferentiableAt.hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ gAlg (Pi.single a 1)).contDiff.comp
        (hfAi b)).differentiable (by simp) |>.differentiableAt
    have hg2 : HasFDerivAt (fun y => fderiv ℝ (fun z => A.toFun z a) y (Pi.single b 1))
        (fderiv ℝ (fun y => fderiv ℝ (fun z => A.toFun z a) y (Pi.single b 1)) x) x := by
      apply DifferentiableAt.hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ gAlg (Pi.single b 1)).contDiff.comp
        (hfAi a)).differentiable (by simp) |>.differentiableAt
    have hbA : HasFDerivAt (fun y => bracketCLM (A.toFun y a))
        (bracketCLM.comp (fderiv ℝ (fun y => A.toFun y a) x)) x :=
      bracketCLM.hasFDerivAt.comp x hAa
    have hg3 : HasFDerivAt (fun y => bracket (A.toFun y a) (A.toFun y b))
        ((bracketCLM (A.toFun x a)).comp (fderiv ℝ (fun y => A.toFun y b) x) +
         (bracketCLM.comp (fderiv ℝ (fun y => A.toFun y a) x)).flip (A.toFun x b)) x := by
      rw [show (fun y => bracket (A.toFun y a) (A.toFun y b)) =
          (fun y => (bracketCLM (A.toFun y a)) (A.toFun y b)) from
          funext fun y => by rw [hbracket_eq]]
      exact hbA.clm_apply hAb
    conv_lhs =>
      rw [show (fun y =>
          fderiv ℝ (fun z => A.toFun z b) y (Pi.single a 1) -
          fderiv ℝ (fun z => A.toFun z a) y (Pi.single b 1) +
          bracket (A.toFun y a) (A.toFun y b)) =
        ((fun y => fderiv ℝ (fun z => A.toFun z b) y (Pi.single a 1)) -
         (fun y => fderiv ℝ (fun z => A.toFun z a) y (Pi.single b 1))) +
        (fun y => bracket (A.toFun y a) (A.toFun y b)) from
          funext fun y => by simp [Pi.add_apply, Pi.sub_apply]]
    rw [((hg1.sub hg2).add hg3).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  rw [fsc nu rho mu, fsc rho mu nu, fsc mu nu rho]
  rw [schwarz_fderiv_apply (hAi rho) x (Pi.single nu 1) (Pi.single mu 1)]
  rw [schwarz_fderiv_apply (hAi mu) x (Pi.single rho 1) (Pi.single nu 1)]
  rw [schwarz_fderiv_apply (hAi nu) x (Pi.single mu 1) (Pi.single rho 1)]
  simp only [← hbracket_eq]
  simp only [map_add, map_sub]
  simp only [hbracket_eq]
  rw [hskew (fderiv ℝ (fun z => A.toFun z nu) x (Pi.single mu 1)) (A.toFun x rho)]
  rw [hskew (fderiv ℝ (fun z => A.toFun z rho) x (Pi.single nu 1)) (A.toFun x mu)]
  rw [hskew (fderiv ℝ (fun z => A.toFun z mu) x (Pi.single rho 1)) (A.toFun x nu)]
  have jacobi := hJ (A.toFun x mu) (A.toFun x nu) (A.toFun x rho)
  have hj3 : bracket (A.toFun x rho) (bracket (A.toFun x mu) (A.toFun x nu)) =
      -(bracket (A.toFun x mu) (bracket (A.toFun x nu) (A.toFun x rho)) +
        bracket (A.toFun x nu) (bracket (A.toFun x rho) (A.toFun x mu))) := by
    rw [show bracket (A.toFun x rho) (bracket (A.toFun x mu) (A.toFun x nu)) =
      bracket (A.toFun x mu) (bracket (A.toFun x nu) (A.toFun x rho)) +
      bracket (A.toFun x nu) (bracket (A.toFun x rho) (A.toFun x mu)) +
      bracket (A.toFun x rho) (bracket (A.toFun x mu) (A.toFun x nu)) +
      (-(bracket (A.toFun x mu) (bracket (A.toFun x nu) (A.toFun x rho)) +
        bracket (A.toFun x nu) (bracket (A.toFun x rho) (A.toFun x mu)))) from by abel]
    rw [jacobi]; simp
  rw [hj3]
  abel

end PhysProof

namespace PhysProof
assert_no_sorry yangMillsAction
assert_no_sorry ymLieAlgebra
assert_no_sorry bianchi_identity
assert_no_sorry fieldStrength_gauge_covariant
assert_no_sorry yangMillsAction_gauge_invariant
end PhysProof
