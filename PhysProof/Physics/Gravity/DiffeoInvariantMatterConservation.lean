import PhysProof.Linter
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Diffeomorphism-Invariant Matter Conservation — Classical Hilbert stress tensor is conserved on-shell, checked for multi-scalars and Maxwell on a curved patch; does not treat quantum fields on curved spacetime. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open scoped ContDiff

namespace PhysProof.DiffeoInvariantMatterConservation

section SharedCurvedGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def volDensity (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt |(g x).det|

def vectorDivergence (g : (ι → ℝ) → Matrix ι ι ℝ) (X : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ℝ :=
  ∑ a, pd a (fun y => X y a) x + ∑ a, ∑ b, christoffel g a a b x * X x b

def raise2 (g : (ι → ℝ) → Matrix ι ι ℝ) (T : (ι → ℝ) → Matrix ι ι ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  (g x)⁻¹ * T x * (g x)⁻¹

def lieDerivMetric (g : (ι → ℝ) → Matrix ι ι ℝ) (ξ : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    ∑ c, (ξ x c * pd c (fun y => g y a b) x +
      g x c b * pd a (fun y => ξ y c) x +
      g x a c * pd b (fun y => ξ y c) x)

def jacobianMatrix (ψ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun c a => pd a (fun y => ψ y c) x

def pullbackMetric (ψ : (ι → ℝ) → (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  (jacobianMatrix ψ x)ᵀ * g (ψ x) * jacobianMatrix ψ x

def IsCompactlySupportedDiffeoOn (K : Set (ι → ℝ)) (ψ : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ContDiff ℝ ∞ ψ ∧
  (∃ ψinv : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ∞ ψinv ∧
    Function.LeftInverse ψinv ψ ∧ Function.RightInverse ψinv ψ) ∧
  ∀ x, x ∉ K → ψ x = x

end SharedCurvedGeometry

section GeneralDiffeoInvariantConservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsMetricVariationOn (U K : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  γ 0 = g ∧
  (∃ δ : ℝ, 0 < δ ∧
    (∀ ε ∈ Ioo (-δ) δ, IsMetricOn (γ ε) U) ∧
    (∀ a b : ι, ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => γ p.1 p.2 a b) (Ioo (-δ) δ ×ˢ U)) ∧
    (∀ ε ∈ Ioo (-δ) δ, ∀ x, x ∉ K → γ ε x = g x))

def IsMatterVariationOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U K : Set (ι → ℝ)) (Φ : (ι → ℝ) → W) (Φv : ℝ → (ι → ℝ) → W) : Prop :=
  Φv 0 = Φ ∧
  (∃ δ : ℝ, 0 < δ ∧
    ContDiffOn ℝ ∞ (Function.uncurry Φv) (Ioo (-δ) δ ×ˢ U) ∧
    (∀ ε ∈ Ioo (-δ) δ, ∀ x, x ∉ K → Φv ε x = Φ x))

def IsHilbertStressEnergy {W : Type*}
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W)
    (T : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  Smooth U T ∧
  (∀ x ∈ U, (T x)ᵀ = T x) ∧
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ, IsMetricVariationOn U K g γ →
      HasDerivAt (fun ε => S K (γ ε) Φ)
        ((1 / 2) * ∫ x in K,
          (∑ a, ∑ b, raise2 g T x a b * deriv (fun t => γ t x a b) 0) * volDensity g x) 0

def IsMatterStationary {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W) : Prop :=
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ Φv : ℝ → (ι → ℝ) → W, IsMatterVariationOn U K Φ Φv →
      HasDerivAt (fun ε => S K g (Φv ε)) 0 0

def HasAdditiveFirstVariation {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W) : Prop :=
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ, IsMetricVariationOn U K g γ →
    ∀ Φv : ℝ → (ι → ℝ) → W, IsMatterVariationOn U K Φ Φv →
    ∀ d_g d_Φ : ℝ,
      HasDerivAt (fun ε => S K (γ ε) Φ) d_g 0 →
      HasDerivAt (fun ε => S K g (Φv ε)) d_Φ 0 →
      HasDerivAt (fun ε => S K (γ ε) (Φv ε)) (d_g + d_Φ) 0

def IsSmoothLocalFieldPullback {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (pullbackField : ((ι → ℝ) → (ι → ℝ)) → ((ι → ℝ) → W) → ((ι → ℝ) → W))
    (U : Set (ι → ℝ)) (Φ : (ι → ℝ) → W) : Prop :=
  pullbackField id Φ = Φ ∧
  (∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ ψ : (ι → ℝ) → (ι → ℝ), IsCompactlySupportedDiffeoOn K ψ →
      ∀ x, x ∉ K → pullbackField ψ Φ x = Φ x) ∧
  (∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ ξ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ interior K →
      ∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ ∞
          (fun p : ℝ × (ι → ℝ) => pullbackField (fun y => y + p.1 • ξ y) Φ p.2)
          (Ioo (-δ) δ ×ˢ U))

def IsDiffeoInvariantAction {W : Type*}
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (pullbackField : ((ι → ℝ) → (ι → ℝ)) → ((ι → ℝ) → W) → ((ι → ℝ) → W))
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W) : Prop :=
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ ψ : (ι → ℝ) → (ι → ℝ), IsCompactlySupportedDiffeoOn K ψ →
      S K (pullbackMetric ψ g) (pullbackField ψ Φ) = S K g Φ

theorem hilbertStressEnergy_unique {W : Type*}
    {S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ}
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {Φ : (ι → ℝ) → W}
    {T₁ T₂ : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hT₁ : IsHilbertStressEnergy S U g Φ T₁)
    (hT₂ : IsHilbertStressEnergy S U g Φ T₂) :
    ∀ x ∈ U, T₁ x = T₂ x := by
  sorry

theorem diffeo_invariant_matter_conservation
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ}
    {pullbackField : ((ι → ℝ) → (ι → ℝ)) → ((ι → ℝ) → W) → ((ι → ℝ) → W)}
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {Φ : (ι → ℝ) → W} {T : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hT : IsHilbertStressEnergy S U g Φ T)
    (hstat : IsMatterStationary S U g Φ)
    (hadd : HasAdditiveFirstVariation S U g Φ)
    (hpb : IsSmoothLocalFieldPullback pullbackField U Φ)
    (hdiffeo : IsDiffeoInvariantAction S pullbackField U g Φ) :
    ∀ x ∈ U, ∀ e : ι, divergence g T e x = 0 := by
  sorry

end GeneralDiffeoInvariantConservation

section MultiScalarAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def multiScalarKinetic {m : ℕ} (g : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∑ i : Fin m, ∑ c, ∑ d,
    (g x)⁻¹ c d * (pd c (fun y => φ y i) x * pd d (fun y => φ y i) x)

def multiScalarLagrangian {m : ℕ} (V : (Fin m → ℝ) → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : ℝ :=
  -(multiScalarKinetic g φ x + V (φ x))

def multiScalarAction {m : ℕ} (V : (Fin m → ℝ) → ℝ) (K : Set (ι → ℝ))
    (g : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → (Fin m → ℝ)) : ℝ :=
  ∫ x in K, multiScalarLagrangian V g φ x * volDensity g x

def multiScalarStressEnergy {m : ℕ} (V : (Fin m → ℝ) → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    (∑ i : Fin m, pd a (fun y => φ y i) x * pd b (fun y => φ y i) x) -
      g x a b * (multiScalarKinetic g φ x + V (φ x))

def pullbackMultiScalar {m : ℕ} (ψ : (ι → ℝ) → (ι → ℝ))
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : Fin m → ℝ :=
  φ (ψ x)

theorem multiScalar_isHilbertStressEnergy {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsHilbertStressEnergy (multiScalarAction V) U g φ (multiScalarStressEnergy V g φ) := by
  sorry

theorem multiScalar_isMatterStationary_iff {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsMatterStationary (multiScalarAction V) U g φ ↔
      ∀ x ∈ U, ∀ i : Fin m, covariantDalembertian g (fun y => φ y i) x = pd i V (φ x) := by
  sorry

theorem multiScalar_hasAdditiveFirstVariation {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    HasAdditiveFirstVariation (multiScalarAction V) U g φ := by
  sorry

theorem multiScalar_isSmoothLocalFieldPullback {m : ℕ} {U : Set (ι → ℝ)}
    {φ : (ι → ℝ) → (Fin m → ℝ)} (hφ : ContDiffOn ℝ ∞ φ U) :
    IsSmoothLocalFieldPullback (pullbackMultiScalar (m := m)) U φ := by
  sorry

theorem multiScalar_isDiffeoInvariantAction {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} (V : (Fin m → ℝ) → ℝ)
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    IsDiffeoInvariantAction (multiScalarAction V) (pullbackMultiScalar (m := m)) U g φ := by
  sorry

theorem multiScalarStressEnergy_conserved_on_shell {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V)
    (heom : ∀ x ∈ U, ∀ i : Fin m, covariantDalembertian g (fun y => φ y i) x = pd i V (φ x)) :
    ∀ x ∈ U, ∀ e : ι, divergence g (multiScalarStressEnergy V g φ) e x = 0 := by
  sorry

theorem multiScalarStressEnergy_one_eq_scalarStressEnergy
    (g : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) (V : ℝ → ℝ) (x : ι → ℝ) :
    multiScalarStressEnergy (fun u : Fin 1 → ℝ => V (u 0)) g (fun y _ => φ y) x =
      scalarStressEnergy g φ V x := by
  sorry

theorem singleScalar_isHilbertStressEnergy {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsHilbertStressEnergy
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) U g (fun y _ => φ y)
      (scalarStressEnergy g φ V) := by
  sorry

theorem singleScalar_isMatterStationary_iff {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsMatterStationary (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) U g (fun y _ => φ y) ↔
      ∀ x ∈ U, covariantDalembertian g φ x = deriv V (φ x) := by
  sorry

theorem scalarStressEnergy_conserved_from_diffeo_invariance {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V)
    (heom : ∀ x ∈ U, covariantDalembertian g φ x = deriv V (φ x)) :
    ∀ x ∈ U, ∀ e : ι, divergence g (scalarStressEnergy g φ V) e x = 0 := by
  sorry

end MultiScalarAction

section MaxwellAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def emFieldStrength (A : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => pd a (fun y => A y b) x - pd b (fun y => A y a) x

def maxwellInvariant (g : (ι → ℝ) → Matrix ι ι ℝ) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x a b * emFieldStrength A x c d

def maxwellLagrangian (g : (ι → ℝ) → Matrix ι ι ℝ) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ℝ :=
  -(1 / 4) * maxwellInvariant g A x

def maxwellAction (K : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (A : (ι → ℝ) → (ι → ℝ)) : ℝ :=
  ∫ x in K, maxwellLagrangian g A x * volDensity g x

def maxwellStressEnergy (g : (ι → ℝ) → Matrix ι ι ℝ) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a c =>
    (∑ b, ∑ d, (g x)⁻¹ b d * emFieldStrength A x a b * emFieldStrength A x c d) -
      1 / 4 * g x a c * maxwellInvariant g A x

def pullbackOneForm (ψ : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ι → ℝ :=
  fun a => ∑ c, A (ψ x) c * pd a (fun y => ψ y c) x

def covDivContravariant2 (g : (ι → ℝ) → Matrix ι ι ℝ) (M : (ι → ℝ) → Matrix ι ι ℝ)
    (b : ι) (x : ι → ℝ) : ℝ :=
  ∑ a, pd a (fun y => M y a b) x +
    ∑ a, ∑ c, christoffel g a a c x * M x c b +
    ∑ a, ∑ c, christoffel g b a c x * M x a c

theorem emFieldStrength_antisymm (A : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (a b : ι) :
    emFieldStrength A x b a = -emFieldStrength A x a b := by
  sorry

theorem maxwell_isHilbertStressEnergy {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsHilbertStressEnergy maxwellAction U g A (maxwellStressEnergy g A) := by
  sorry

theorem maxwell_isMatterStationary_iff {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsMatterStationary maxwellAction U g A ↔
      ∀ x ∈ U, ∀ b : ι, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0 := by
  sorry

theorem maxwell_hasAdditiveFirstVariation {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    HasAdditiveFirstVariation maxwellAction U g A := by
  sorry

theorem maxwell_isSmoothLocalFieldPullback {U : Set (ι → ℝ)}
    {A : (ι → ℝ) → (ι → ℝ)} (hA : ContDiffOn ℝ ∞ A U) :
    IsSmoothLocalFieldPullback pullbackOneForm U A := by
  sorry

theorem maxwell_isDiffeoInvariantAction {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsDiffeoInvariantAction maxwellAction pullbackOneForm U g A := by
  sorry

theorem maxwellStressEnergy_conserved_on_shell {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U)
    (heom : ∀ x ∈ U, ∀ b : ι,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0) :
    ∀ x ∈ U, ∀ e : ι, divergence g (maxwellStressEnergy g A) e x = 0 := by
  sorry

theorem maxwellStressEnergy_trace_free_4d {U : Set (Fin 4 → ℝ)}
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hg : IsMetricOn g U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    ∑ a : Fin 4, raise g (maxwellStressEnergy g A) x a a = 0 := by
  sorry

end MaxwellAction

section Curved4DWitnesses

theorem coupled_two_scalar_4d_diffeo_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let φ : (Fin 4 → ℝ) → (Fin 2 → ℝ) := fun x => ![(1 / 2 : ℝ) * x 0, (3 / 2 : ℝ) * x 0]
    let V : (Fin 2 → ℝ) → ℝ :=
      fun u => (5 / 2 : ℝ) * Real.exp (-((2 / 5 : ℝ) * u 0 + (6 / 5 : ℝ) * u 1))
    IsMetricOn g univ ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    φ 0 ≠ φ (Pi.single 0 1) ∧
    (∀ x : Fin 4 → ℝ, x 0 ≠ 0 → φ x 0 ≠ φ x 1) ∧
    IsHilbertStressEnergy (multiScalarAction V) univ g φ (multiScalarStressEnergy V g φ) ∧
    IsMatterStationary (multiScalarAction V) univ g φ ∧
    HasAdditiveFirstVariation (multiScalarAction V) univ g φ ∧
    IsSmoothLocalFieldPullback (pullbackMultiScalar (m := 2)) univ φ ∧
    IsDiffeoInvariantAction (multiScalarAction V) (pullbackMultiScalar (m := 2)) univ g φ ∧
    (∀ x : Fin 4 → ℝ, multiScalarStressEnergy V g φ x 0 0 = 15 / 4) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4,
      divergence g (multiScalarStressEnergy V g φ) e x = 0) := by
  sorry

theorem curved_maxwell_4d_diffeo_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let A : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun x => (Pi.single 2 ((x 0 - x 1) ^ 2 / 2) : Fin 4 → ℝ) + (Pi.single 3 (x 2) : Fin 4 → ℝ)
    IsMetricOn g univ ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    (∀ x : Fin 4 → ℝ, maxwellInvariant g A x = 2 * Real.exp (-(4 * x 0))) ∧
    (∀ x : Fin 4 → ℝ, 0 < maxwellStressEnergy g A x 0 0) ∧
    IsHilbertStressEnergy maxwellAction univ g A (maxwellStressEnergy g A) ∧
    IsMatterStationary maxwellAction univ g A ∧
    HasAdditiveFirstVariation maxwellAction univ g A ∧
    IsSmoothLocalFieldPullback pullbackOneForm univ A ∧
    IsDiffeoInvariantAction maxwellAction pullbackOneForm univ g A ∧
    (∀ x : Fin 4 → ℝ, ∀ b : Fin 4,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4, divergence g (maxwellStressEnergy g A) e x = 0) := by
  sorry

theorem single_scalar_quintessence_4d_recovery_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let φ : (Fin 4 → ℝ) → ℝ := fun x => Real.sqrt 2 * x 0
    let V : ℝ → ℝ := fun s => 2 * Real.exp (-(Real.sqrt 2 * s))
    (∀ x : Fin 4 → ℝ,
      multiScalarStressEnergy (fun u : Fin 1 → ℝ => V (u 0)) g (fun y _ => φ y) x =
        scalarStressEnergy g φ V x) ∧
    IsHilbertStressEnergy
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) univ g (fun y _ => φ y)
      (scalarStressEnergy g φ V) ∧
    IsMatterStationary
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) univ g (fun y _ => φ y) ∧
    IsDiffeoInvariantAction
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) (pullbackMultiScalar (m := 1))
      univ g (fun y _ => φ y) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4, divergence g (scalarStressEnergy g φ V) e x = 0) := by
  sorry

theorem off_shell_maxwell_nonconserved_4d_counterexample :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let A : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => Pi.single 2 (x 0 ^ 2 / 2)
    IsHilbertStressEnergy maxwellAction univ g A (maxwellStressEnergy g A) ∧
    IsDiffeoInvariantAction maxwellAction pullbackOneForm univ g A ∧
    ¬ IsMatterStationary maxwellAction univ g A ∧
    (∀ x : Fin 4 → ℝ,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) 2 x = -Real.exp (-(4 * x 0))) ∧
    (∀ x : Fin 4 → ℝ,
      divergence g (maxwellStressEnergy g A) 0 x = -(x 0 * Real.exp (-(4 * x 0)))) ∧
    divergence g (maxwellStressEnergy g A) 0 (Pi.single 0 1) ≠ 0 := by
  sorry

end Curved4DWitnesses

end PhysProof.DiffeoInvariantMatterConservation
