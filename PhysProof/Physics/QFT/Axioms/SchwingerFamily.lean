import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-! Schwinger Families — The Osterwalder-Schrader axioms for a finite family of real tensor fields, its stress tensor, and the analytic link to Wightman functions. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology SchwartzMap

namespace PhysProof.OSSchwartz

abbrev Rotation : Type := Matrix.orthogonalGroup (Fin 4) ℝ

def rotate (R : Rotation) (x : Spacetime) : Spacetime :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ((R : Matrix (Fin 4) (Fin 4) ℝ).mulVec (WithLp.equiv 2 (Fin 4 → ℝ) x))

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure TensorType (ι : Type) [Fintype ι] [DecidableEq ι] where
  rep : Rotation →* Matrix ι ι ℝ
  continuous_rep : Continuous rep
  sign : ι → ℝ
  sign_eq : ∀ i, sign i = 1 ∨ sign i = -1
  rep_timeReflection : ∀ R : Rotation,
    (R : Matrix (Fin 4) (Fin 4) ℝ) = Matrix.diagonal (fun μ => if μ = 0 then -1 else 1) →
      rep R = Matrix.diagonal sign

abbrev Family (ι : Type) : Type := (n : ℕ) → (Fin n → ι) → Functional n

section statement

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def TensorType.wordSign (T : TensorType ι) (α : Fin n → ι) : ℝ := ∏ i, T.sign (α i)

structure FamilyOSAxioms (T : TensorType ι) (S : Family ι) : Prop where
  normalized : ∀ (α : Fin 0 → ι) (f : Test 0), S 0 α f = f 0
  linear_growth : ∃ (r : ℕ) (a : ℝ) (b : ℕ), ∀ (n : ℕ) (α : Fin n → ι) (f : Test n),
    VanishesAtCoincidence f → |S n α f| ≤ a * (n.factorial : ℝ) ^ b * schwartzSize (n * r) f
  translation_invariant : ∀ (n : ℕ) (α : Fin n → ι) (a : Spacetime) (f : Test n),
    VanishesAtCoincidence f → S n α (blockTranslate a f) = S n α f
  rotation_covariant : ∀ (n : ℕ) (R : Rotation) (α : Fin n → ι) (f g : Test n),
    VanishesAtCoincidence f → (∀ x, g (assemble fun i => rotate R (point x i)) = f x) →
      S n α g = ∑ β : Fin n → ι, (∏ i, T.rep R (α i) (β i)) * S n β f
  permutation_invariant : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (α : Fin n → ι) (f : Test n),
    VanishesAtCoincidence f → S n α (permute σ f) = S n (fun i => α (σ.symm i)) f
  reflection_positive : ∀ (N : ℕ) (f : (n : ℕ) → (Fin n → ι) → Test n)
    (h : (j k : ℕ) → (Fin j → ι) → (Fin k → ι) → Test (j + k)),
    (∀ n α, PositiveTimeOrdered (f n α)) →
      (∀ j k α β, IsReflectedProduct (f j α) (f k β) (h j k α β)) →
        0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
          T.wordSign α * S (j + k) (Fin.append α β) (h j k α β)
  cluster : ∀ (j k : ℕ) (α : Fin j → ι) (β : Fin k → ι) (f : Test j) (g : Test k)
    (a : Spacetime) (h : ℝ → Test (j + k)),
    PositiveTimeOrdered f → PositiveTimeOrdered g → time a = 0 → a ≠ 0 →
      (∀ t, IsReflectedProduct f (blockTranslate (t • a) g) (h t)) →
        Tendsto (fun t => S (j + k) (Fin.append α β) (h t)) atTop
          (𝓝 (S j α (timeReflect f) * S k β g))

def FamilyExponentialClustering (S : Family ι) (Δ : ℝ) : Prop :=
  ∀ (j k : ℕ) (α : Fin j → ι) (β : Fin k → ι) (f : Test j) (g : Test k),
    PositiveTimeOrdered f → PositiveTimeOrdered g →
      ∃ C : ℝ, ∀ (t : ℝ) (h : Test (j + k)), 0 ≤ t →
        IsReflectedProduct f (blockTranslate (timeSpacetime t) g) h →
          |S (j + k) (Fin.append α β) h - S j α (timeReflect f) * S k β g| ≤
            C * Real.exp (-(Δ * t))

def ConnectedTwoPointAt (S : Family ι) (i : ι) : Prop :=
  ∃ (f : Test 1) (h : Test (1 + 1)), HasCompactSupport f ∧
    (∀ x ∈ tsupport f, 0 < time (point x 0)) ∧ IsReflectedProduct f f h ∧
      S (1 + 1) (fun _ => i) h ≠ S 1 (fun _ => i) (timeReflect f) * S 1 (fun _ => i) f

def TensorType.wick (T : TensorType ι) (i : ι) : ℂ := if T.sign i = 1 then 1 else Complex.I

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure IsFamilyContinuation (T : TensorType ι) (qft : WightmanTheory ι H) (S : Family ι)
    (n : ℕ) (α : Fin n → ι) (F : (Fin n → Fin 4 → ℂ) → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F (orderedTube n)
  boundary_value : ∀ f : Fin n → PhysProof.SchwartzSpace4,
    Tendsto (fun ε : ℝ => ∫ x : Fin n → EuclideanSpace ℝ (Fin 4),
      F (tubeApproach ε x) * ∏ i, ((f i (x i) : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (smearedWightmanFunction qft (List.ofFn fun i => (α i, f i))))
  euclidean_value : ∀ f : Test n, TimeOrdered f →
    ((S n α f : ℝ) : ℂ) =
      (∏ i, T.wick (α i)) * ∫ x : Configuration n, F (imaginaryTime x) * ((f x : ℝ) : ℂ)

def FamilySchwingerTie (T : TensorType ι) (S : Family ι) (qft : WightmanTheory ι H) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι), ∃ F : (Fin n → Fin 4 → ℂ) → ℂ, IsFamilyContinuation T qft S n α F

def HasReconstructedFamily (T : TensorType ι) (S : Family ι) (Δ : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (qft : WightmanTheory ι H), Nonempty (HermitianCyclicFields qft) ∧
      qft.isNontrivial ∧ qft.hasMassGap Δ ∧ FamilySchwingerTie T S qft

end statement

def FamilyReconstruction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : TensorType ι) (S : Family ι) (Δ : ℝ),
    0 < Δ → FamilyOSAxioms T S → FamilyExponentialClustering S Δ →
      (∃ i, ConnectedTwoPointAt S i) → HasReconstructedFamily T S Δ

section shortDistance

variable {ι : Type}

def IsPointProduct {n : ℕ} (f : Fin n → Test 1) (h : Test n) : Prop :=
  ∀ x, h x = ∏ i, f i (assemble fun _ => point x i)

def ConnectedFourPointAt (S : Family ι) (i : ι) : Prop :=
  ∃ (f : Fin 4 → Test 1) (h : Test 4) (p : Fin 4 → Fin 4 → Test 2),
    (∀ a, HasCompactSupport (f a) ∧ OSSchwartz.integral 1 (f a) = 0) ∧
    (∀ a b, a ≠ b → Disjoint (tsupport (f a)) (tsupport (f b))) ∧
    IsPointProduct f h ∧ (∀ a b, IsPointProduct ![f a, f b] (p a b)) ∧
    S 4 (fun _ => i) h ≠
      S 2 (fun _ => i) (p 0 1) * S 2 (fun _ => i) (p 2 3) +
      S 2 (fun _ => i) (p 0 2) * S 2 (fun _ => i) (p 1 3) +
      S 2 (fun _ => i) (p 0 3) * S 2 (fun _ => i) (p 1 2)

end shortDistance

section stressTensor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pointDirection {n : ℕ} (i : Fin n) (ν : Fin 4) : Configuration n :=
  assemble fun k => if k = i then (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single ν 1) else 0

structure IsStressTensor (T : TensorType ι) (S : Family ι) (θ : Fin 4 → Fin 4 → ι) : Prop where
  injective : ∀ μ ν κ l, θ μ ν = θ κ l → μ = κ ∧ ν = l
  tensor : ∀ (R : Rotation) (μ ν κ l : Fin 4), T.rep R (θ μ ν) (θ κ l) =
    (R : Matrix (Fin 4) (Fin 4) ℝ) μ κ * (R : Matrix (Fin 4) (Fin 4) ℝ) ν l
  closed : ∀ (R : Rotation) (μ ν : Fin 4) (i : ι), (∀ κ l, i ≠ θ κ l) → T.rep R (θ μ ν) i = 0
  symmetric : ∀ (n : ℕ) (α : Fin n → ι) (μ ν : Fin 4) (f : Test (1 + n)),
    VanishesAtCoincidence f →
      S (1 + n) (Fin.append (fun _ => θ μ ν) α) f = S (1 + n) (Fin.append (fun _ => θ ν μ) α) f
  translations : ∀ (n : ℕ) (α : Fin n → ι) (ν : Fin 4) (f : Test n) (χ : Test 1)
    (c : Fin n → ℝ) (h : Fin 4 → Test (1 + n)) (g : Fin n → Test n),
    HasCompactSupport f → HasCompactSupport χ →
      (∀ x ∈ tsupport f, ∀ j k : Fin n, j ≠ k → point x j ≠ point x k) →
      (∀ x ∈ tsupport f, ∀ i, ∀ᶠ y in 𝓝 (assemble fun _ : Fin 1 => point x i), χ y = c i) →
      (∀ μ y, h μ y = lineDeriv ℝ χ (firstPoints y) (pointDirection 0 μ) * f (lastPoints y)) →
      (∀ i x, g i x = lineDeriv ℝ f x (pointDirection i ν)) →
        ∑ μ, S (1 + n) (Fin.append (fun _ => θ μ ν) α) (h μ) = ∑ i, c i * S n α (g i)

end stressTensor

end PhysProof.OSSchwartz
