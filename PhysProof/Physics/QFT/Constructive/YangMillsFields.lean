import PhysProof.Physics.QFT.Axioms.SchwingerFamily
import PhysProof.Physics.QFT.Constructive.WilsonContinuumLimit
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Yang-Mills Fields — Continuum limits of local gauge-invariant lattice observables, asymptotic freedom, and one mass gap for every gauge-invariant observable. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PhysProof.WilsonContinuum
open OSSchwartz LatticeRectangle

section localObservables

variable {G : Type*} [TopologicalSpace G] [Group G]

abbrev Window (G : Type*) : Type _ := (Fin 4 → ℤ) × Fin 4 → G

structure IsLocalObservable (r : ℕ) (O : Window G → ℝ) : Prop where
  continuous : Continuous O
  local_range : ∀ V W : Window G, (∀ e, (∀ μ, |e.1 μ| ≤ (r : ℤ)) → V e = W e) → O V = O W
  gauge_invariant : ∀ (g : (Fin 4 → ℤ) → G) (V : Window G),
    O (fun e => g e.1 * V e * (g (e.1 + Pi.single e.2 1))⁻¹) = O V

def windowAt {L : ℕ} (U : Edge 4 L → G) (x : Site 4 L) : Window G :=
  fun e => U (fun μ => x μ + ((e.1 μ : ℤ) : ZMod L), e.2)

def windowActionDensity (ρ : UnitaryEmbedding G) (V : Window G) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then
    1 - (Matrix.trace (ρ.hom (V (0, μ) * V (Pi.single μ 1, ν) * (V (Pi.single ν 1, μ))⁻¹ *
      (V (0, ν))⁻¹) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)).re / ρ.dim
  else 0

end localObservables

section asymptoticFreedom

variable {G : Type*} [TopologicalSpace G] [Group G]

def lieAlgebraSet (ρ : UnitaryEmbedding G) : Set (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
  {X | ∀ t : ℝ, ∃ g : G,
    (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = NormedSpace.exp ((t : ℂ) • X)}

def IsAdjointCasimir (ρ : UnitaryEmbedding G) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (E : Fin m → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ),
    (∀ a, E a ∈ lieAlgebraSet ρ) ∧
    (∀ a b, -(Matrix.trace (E a * E b)).re = if a = b then 1 else 0) ∧
    (∀ X ∈ lieAlgebraSet ρ, X = ∑ a, ((-(Matrix.trace (E a * X)).re : ℝ) : ℂ) • E a) ∧
    (∃ X ∈ lieAlgebraSet ρ, X ≠ 0) ∧
    ∀ X ∈ lieAlgebraSet ρ,
      ∑ a, (E a * (E a * X - X * E a) - (E a * X - X * E a) * E a) = -(c : ℂ) • X

def bareCoupling (ρ : UnitaryEmbedding G) (c β : ℝ) : ℝ :=
  11 * c * ρ.dim / (48 * Real.pi ^ 2 * β)

def twoLoopScale (x : ℝ) : ℝ := Real.exp (-(1 / (2 * x))) * x ^ (-(51 / 121) : ℝ)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LatticeSequence (ρ : UnitaryEmbedding G) where
  spacing : ℕ → ℝ
  spacing_pos : ∀ i, 0 < spacing i
  size : ℕ → ℕ
  size_pos : ∀ i, 0 < size i
  inverseCoupling : ℕ → ℝ
  spacing_tendsto : Tendsto spacing atTop (𝓝 0)
  volume_tendsto : Tendsto (fun i => spacing i * (size i : ℝ)) atTop atTop
  inverseCoupling_tendsto : Tendsto inverseCoupling atTop atTop
  asymptotic_scaling : ∃ c l : ℝ, IsAdjointCasimir ρ c ∧ 0 < l ∧
    Tendsto (fun i => spacing i / twoLoopScale (bareCoupling ρ c (inverseCoupling i))) atTop (𝓝 l)

end asymptoticFreedom

section correlations

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def LatticeSequence.expectation {ρ : UnitaryEmbedding G} (D : LatticeSequence ρ) (i : ℕ)
    (A : (Edge 4 (D.size i) → G) → ℝ) : ℝ :=
  haveI : NeZero (D.size i) := ⟨(D.size_pos i).ne'⟩
  wilsonExpectation ρ (D.inverseCoupling i) A

def LatticeSequence.correlation {ρ : UnitaryEmbedding G} (D : LatticeSequence ρ) (i : ℕ) {n : ℕ}
    (O : Fin n → Window G → ℝ) (f : Test n) : ℝ :=
  haveI : NeZero (D.size i) := ⟨(D.size_pos i).ne'⟩
  D.spacing i ^ (4 * n) * ∑ x : Fin n → Site 4 (D.size i),
    f (assemble fun k => latticePosition (D.spacing i) (x k)) *
      D.expectation i fun U => ∏ k, O k (windowAt U (x k))

structure IsBoundedObservable {L : ℕ} (P : Site 4 L → Prop) (A : (Edge 4 L → G) → ℝ) : Prop where
  continuous : Continuous A
  bounded : ∀ U, |A U| ≤ 1
  local_range : ∀ U V : Edge 4 L → G, (∀ e, P e.1 → U e = V e) → A U = A V
  gauge_invariant : ∀ (g : Site 4 L → G) (U : Edge 4 L → G),
    A (fun e => g e.1 * U e * (g (shift e.1 e.2))⁻¹) = A U

def LatticeSequence.HasFullGap {ρ : UnitaryEmbedding G} (D : LatticeSequence ρ) (Δ : ℝ) : Prop :=
  ∀ R t ε : ℝ, 0 < R → 0 < t → 0 < ε → ∀ᶠ i in atTop, ∀ A B : (Edge 4 (D.size i) → G) → ℝ,
    IsBoundedObservable (fun x => (∀ μ, |latticePosition (D.spacing i) x μ| ≤ R) ∧
      latticePosition (D.spacing i) x 0 ≤ 0) A →
    IsBoundedObservable (fun x => (∀ μ, |latticePosition (D.spacing i) x μ| ≤ R) ∧
      t ≤ latticePosition (D.spacing i) x 0) B →
      |D.expectation i (fun U => A U * B U) - D.expectation i A * D.expectation i B| ≤
        Real.exp (-(Δ * t)) + ε

end correlations

section data

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FieldData (G : Type*) where
  card : ℕ
  type : TensorType (Fin card)
  schwinger : Family (Fin card)
  observable : ℕ → Fin card → Window G → ℝ
  basis : Finset (Fin card)
  action : Fin card
  stress : Fin 4 → Fin 4 → Fin card

variable {G : Type*}

structure FieldData.IsRestriction (F K : FieldData G) (e : Fin F.card → Fin K.card) : Prop where
  injective : Function.Injective e
  observable : ∀ i α, K.observable i (e α) = F.observable i α
  schwinger : ∀ (n : ℕ) (α : Fin n → Fin F.card),
    K.schwinger n (fun k => e (α k)) = F.schwinger n α
  sign : ∀ α, K.type.sign (e α) = F.type.sign α
  rep : ∀ R α β, K.type.rep R (e α) (e β) = F.type.rep R α β
  rep_closed : ∀ R α β, (∀ γ, β ≠ e γ) → K.type.rep R (e α) β = 0
  basis : ∀ β ∈ F.basis, e β ∈ K.basis
  action : e F.action = K.action
  stress : ∀ μ ν, e (F.stress μ ν) = K.stress μ ν

end data

section fields

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def HasAsymptoticFreedomAt {ι : Type} (S : Family ι) (i : ι) : Prop :=
  ∃ (v C : ℝ) (W : Spacetime → ℝ), 0 < C ∧ ContinuousOn W {0}ᶜ ∧
    (∀ f : Test 1, HasCompactSupport f → S 1 (fun _ => i) f = v * OSSchwartz.integral 1 f) ∧
    (∀ f : Test 2, SeparatedSupport f →
      S 2 (fun _ => i) f = ∫ x, (W (point x 1 - point x 0) + v ^ 2) * f x) ∧
    Tendsto (fun x => ‖x‖ ^ 8 * Real.log ‖x‖ ^ 2 * W x) (𝓝[≠] 0) (𝓝 C)

def linkPolynomials (ρ : UnitaryEmbedding G) : Subalgebra ℝ (Window G → ℝ) :=
  Algebra.adjoin ℝ {F | ∃ (e : (Fin 4 → ℤ) × Fin 4) (a b : Fin ρ.dim),
    (F = fun V => ((ρ.hom (V e) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) a b).re) ∨
    (F = fun V => ((ρ.hom (V e) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) a b).im)}

def IndependentFields {ι : Type} (S : Family ι) (b : Finset ι) : Prop :=
  ∀ c : ι → ℝ, (∃ β ∈ b, c β ≠ 0) → ∃ (γ : ι) (f g : Test 1) (h : Test (1 + 1)),
    HasCompactSupport f ∧ HasCompactSupport g ∧ (∀ x ∈ tsupport f, 0 < time (point x 0)) ∧
      (∀ x ∈ tsupport g, 0 < time (point x 0)) ∧ IsReflectedProduct f g h ∧
        ∑ β ∈ b, c β * (S (1 + 1) (Fin.append (fun _ : Fin 1 => γ) (fun _ : Fin 1 => β)) h -
          S 1 (fun _ => γ) (timeReflect f) * S 1 (fun _ => β) g) ≠ 0

def remainder {ι : Type} (O : ι → Window G → ℝ) (b : Finset ι) (z : ι → ℝ) (v : ℝ)
    (B : Window G → ℝ) : Window G → ℝ :=
  fun V => B V - v - ∑ β ∈ b, z β * O β V

structure IsFieldFamily {ρ : UnitaryEmbedding G} (D : LatticeSequence ρ) (d : ℕ) (Δ : ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TensorType ι) (S : Family ι)
    (O : ℕ → ι → Window G → ℝ) (b : Finset ι) (s : ι) (θ : Fin 4 → Fin 4 → ι) : Prop where
  observable : ∃ r, ∀ i α, IsLocalObservable r (O i α) ∧ O i α ∈ linkPolynomials ρ
  tendsto : ∀ (n : ℕ) (α : Fin n → ι) (f : Test n), SeparatedSupport f →
    Tendsto (fun i => D.correlation i (fun k => O i (α k)) f) atTop (𝓝 (S n α f))
  axioms : FamilyOSAxioms T S
  clustering : FamilyExponentialClustering S Δ
  action : ∃ z v : ℕ → ℝ, ∀ i V, O i s V = z i * (windowActionDensity ρ V - v i)
  action_scalar : ∀ R α, T.rep R s α = if α = s then 1 else 0
  action_twoPoint : ConnectedTwoPointAt S s
  action_fourPoint : ConnectedFourPointAt S s
  action_shortDistance : HasAsymptoticFreedomAt S s
  stress : IsStressTensor T S θ
  outer : ∀ τ : G ≃* G, Continuous τ → (∀ g : G, ∃ x, τ x ≠ g * x * g⁻¹) →
    ∃ (α : ι) (r : ℕ) (B : ℕ → Window G → ℝ), ConnectedTwoPointAt S α ∧
      ∀ i, IsLocalObservable r (B i) ∧ ∀ V, O i α V = B i V - B i (fun e => τ (V e))
  independent : IndependentFields S b
  complete : ∃ (z : (Window G → ℝ) → ℕ → ι → ℝ) (v : (Window G → ℝ) → ℕ → ℝ),
    (∀ (r : ℕ) (B : Window G → ℝ), IsLocalObservable r B → B ∈ linkPolynomials ρ →
      ∀ (n : ℕ) (α : Fin n → ι) (f : Test (1 + n)), SeparatedSupport f →
        Tendsto (fun i => (D.spacing i ^ d)⁻¹ * D.correlation i
          (Fin.append (fun _ => remainder (O i) b (z B i) (v B i) B) fun k => O i (α k)) f)
            atTop (𝓝 0)) ∧
    ∀ (r : ℕ) (B B' : Window G → ℝ), IsLocalObservable r B → B ∈ linkPolynomials ρ →
      IsLocalObservable r B' → B' ∈ linkPolynomials ρ → ∀ f : Test 2, SeparatedSupport f →
        Tendsto (fun i => (D.spacing i ^ (2 * d))⁻¹ * D.correlation i
          ![remainder (O i) b (z B i) (v B i) B, remainder (O i) b (z B' i) (v B' i) B'] f)
            atTop (𝓝 0)

def FieldData.IsFamily (F : FieldData G) {ρ : UnitaryEmbedding G} (D : LatticeSequence ρ)
    (d : ℕ) (Δ : ℝ) : Prop :=
  IsFieldFamily D d Δ F.type F.schwinger F.observable F.basis F.action F.stress

end fields

section statement

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

def YangMillsMassGapFields : Prop :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  haveI : IsTopologicalGroup G := hG.topGroup
  haveI : CompactSpace G := hG.compact
  ∃ (ρ : UnitaryEmbedding G) (D : LatticeSequence ρ) (Δ : ℝ) (F : ℕ → FieldData G),
    0 < Δ ∧ D.HasFullGap Δ ∧ (∀ d, (F d).IsFamily D d Δ) ∧
      ∀ d, ∃ e, (F d).IsRestriction (F (d + 1)) e

def HasYangMillsFields : Prop :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  haveI : IsTopologicalGroup G := hG.topGroup
  haveI : CompactSpace G := hG.compact
  ∃ (ρ : UnitaryEmbedding G) (D : LatticeSequence ρ) (Δ : ℝ) (F : ℕ → FieldData G),
    0 < Δ ∧ D.HasFullGap Δ ∧ (∀ d, (F d).IsFamily D d Δ) ∧
      (∀ d, ∃ e, (F d).IsRestriction (F (d + 1)) e) ∧
        ∀ d, HasReconstructedFamily (F d).type (F d).schwinger Δ

theorem YangMillsMassGapFields.hasYangMillsFields (h : YangMillsMassGapFields G)
    (hrec : FamilyReconstruction) : HasYangMillsFields G := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : IsTopologicalGroup G := hG.topGroup
  have _ : CompactSpace G := hG.compact
  obtain ⟨ρ, D, Δ, F, hΔ, hgap, hF, hext⟩ := h
  exact ⟨ρ, D, Δ, F, hΔ, hgap, hF, hext, fun d => hrec (Fin (F d).card) (F d).type (F d).schwinger
    Δ hΔ (hF d).axioms (hF d).clustering ⟨(F d).action, (hF d).action_twoPoint⟩⟩

end statement

section checks

variable {G : Type*} [TopologicalSpace G] [Group G]

theorem windowActionDensity_windowAt {L : ℕ} (ρ : UnitaryEmbedding G) (U : Edge 4 L → G)
    (x : Site 4 L) : windowActionDensity ρ (windowAt U x) = actionDensity ρ U x := by
  have h0 : (fun μ => x μ + (((0 : Fin 4 → ℤ) μ : ℤ) : ZMod L)) = x := by
    funext μ; simp
  have h1 : ∀ ν : Fin 4,
      (fun μ => x μ + (((Pi.single ν 1 : Fin 4 → ℤ) μ : ℤ) : ZMod L)) = shift x ν := by
    intro ν; funext μ
    by_cases h : μ = ν
    · subst h; simp [shift, shiftBy]
    · simp [shift, shiftBy, h]
  unfold windowActionDensity actionDensity windowAt plaquette
  simp only [h0, h1]

end checks

assert_pure_kernel windowActionDensity_windowAt
assert_pure_kernel YangMillsMassGapFields.hasYangMillsFields

end PhysProof.WilsonContinuum
