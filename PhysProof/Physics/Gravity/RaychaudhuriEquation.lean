import PhysProof.Physics.Gravity.ContractedBianchi

/-! Raychaudhuri's Equation from the Metric — Along a smooth geodesic vector field K, the divergence θ changes at the rate −tr(∇K)² − Ric(K,K), in coordinates and any dimension. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.CoordinateCurvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def covDeriv (g : (ι → ℝ) → Matrix ι ι ℝ) (K : (ι → ℝ) → ι → ℝ) (a b : ι) (x : ι → ℝ) : ℝ :=
  pd b (fun y => K y a) x + ∑ c, christoffel g a b c x * K x c

def fieldExpansion (g : (ι → ℝ) → Matrix ι ι ℝ) (K : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a, covDeriv g K a a x

def gradientTraceSq (g : (ι → ℝ) → Matrix ι ι ℝ) (K : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, covDeriv g K a b x * covDeriv g K b a x

def IsGeodesicField (g : (ι → ℝ) → Matrix ι ι ℝ) (K : (ι → ℝ) → ι → ℝ)
    (U : Set (ι → ℝ)) : Prop :=
  ∀ y ∈ U, ∀ a, ∑ b, K y b * covDeriv g K a b y = 0

section Algebra

omit [DecidableEq ι] in
theorem sum_reverse (F : ι → ι → ι → ℝ) :
    ∑ b, ∑ d, ∑ a, F a d b = ∑ a, ∑ d, ∑ b, F a d b :=
  calc ∑ b, ∑ d, ∑ a, F a d b = ∑ b, ∑ a, ∑ d, F a d b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ d, F a d b := Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, F a d b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq ι] in
theorem ricci_contraction_algebra (k : ι → ℝ) (G : ι → ι → ι → ℝ) (D : ι → ι → ι → ι → ℝ)
    (N : ι → ι → ℝ) (hN : ∀ a b, ∑ c, G a b c * k c = N a b)
    (hN' : ∀ a c, ∑ b, k b * G a b c = N a c) :
    ∑ b, ∑ d, (∑ a, (D a a d b - D d a a b +
        ∑ e, (G a a e * G e d b - G a d e * G e a b))) * k b * k d =
      ∑ a, ∑ b, ∑ c, k b * (D a a b c * k c) - ∑ a, ∑ b, ∑ c, k b * (D b a a c * k c) +
        ∑ a, ∑ e, G a a e * ∑ b, k b * N e b - ∑ a, ∑ e, N a e * N e a := by
  have hterm : ∀ b d, (∑ a, (D a a d b - D d a a b +
        ∑ e, (G a a e * G e d b - G a d e * G e a b))) * k b * k d =
      ∑ a, k d * (D a a d b * k b) - ∑ a, k d * (D d a a b * k b) +
        ∑ a, ∑ e, G a a e * (k d * (G e d b * k b)) -
          ∑ a, ∑ e, k d * G a d e * (G e a b * k b) := by
    intro b d
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : ∑ e, (G a a e * G e d b - G a d e * G e a b) * (k b * k d) =
        ∑ e, G a a e * (k d * (G e d b * k b)) - ∑ e, k d * G a d e * (G e a b * k b) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [← Finset.sum_mul] at h
    linear_combination h
  have h3 : ∀ a, ∑ d, ∑ b, ∑ e, G a a e * (k d * (G e d b * k b)) =
      ∑ e, G a a e * ∑ b, k b * N e b := by
    intro a
    calc ∑ d, ∑ b, ∑ e, G a a e * (k d * (G e d b * k b))
        = ∑ e, ∑ b, ∑ d, G a a e * (k d * (G e d b * k b)) :=
          sum_reverse fun e b d => G a a e * (k d * (G e d b * k b))
      _ = ∑ e, G a a e * ∑ b, k b * N e b := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hN, Finset.mul_sum, Finset.mul_sum]
  have h4 : ∀ a, ∑ d, ∑ b, ∑ e, k d * G a d e * (G e a b * k b) = ∑ e, N a e * N e a := by
    intro a
    calc ∑ d, ∑ b, ∑ e, k d * G a d e * (G e a b * k b)
        = ∑ e, ∑ b, ∑ d, k d * G a d e * (G e a b * k b) :=
          sum_reverse fun e b d => k d * G a d e * (G e a b * k b)
      _ = ∑ e, N a e * N e a := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm, ← hN' a e, ← hN e a, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => hterm b d]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_reverse fun a d b => k d * (D a a d b * k b),
    sum_reverse fun a d b => k d * (D d a a b * k b),
    sum_reverse fun a d b => ∑ e, G a a e * (k d * (G e d b * k b)),
    sum_reverse fun a d b => ∑ e, k d * G a d e * (G e a b * k b)]
  simp only [h3, h4]

omit [DecidableEq ι] in
theorem raychaudhuri_algebra (k : ι → ℝ) (P : ι → ι → ℝ) (G Q : ι → ι → ι → ℝ)
    (D : ι → ι → ι → ι → ℝ) (hG : ∀ a b c, G a b c = G a c b) (hQ : ∀ a b c, Q a b c = Q b a c)
    (h1 : ∀ c, ∑ b, k b * (P c b + ∑ e, G c b e * k e) = 0)
    (h2 : ∑ a, ∑ b, (P b a * (P a b + ∑ c, G a b c * k c) +
      k b * (Q a b a + ∑ c, (D a a b c * k c + G a b c * P c a))) = 0) :
    ∑ b, k b * ∑ a, (Q b a a + ∑ c, (D b a a c * k c + G a a c * P c b)) =
      -(∑ a, ∑ b, (P a b + ∑ c, G a b c * k c) * (P b a + ∑ c, G b a c * k c)) -
        ∑ b, ∑ d, (∑ a, (D a a d b - D d a a b +
          ∑ e, (G a a e * G e d b - G a d e * G e a b))) * k b * k d := by
  obtain ⟨N, hN⟩ : ∃ N : ι → ι → ℝ, ∀ a b, ∑ c, G a b c * k c = N a b :=
    ⟨fun a b => ∑ c, G a b c * k c, fun _ _ => rfl⟩
  have hN' : ∀ a c, ∑ b, k b * G a b c = N a c := fun a c => by
    rw [← hN]
    exact Finset.sum_congr rfl fun b _ => by rw [hG a b c, mul_comm]
  rw [ricci_contraction_algebra k G D N hN hN']
  simp only [hN] at h1 h2 ⊢
  have hp : ∑ a, ∑ b, k b * ∑ c, G a b c * P c a = ∑ a, ∑ b, N a b * P b a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hN', Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have e1 : ∑ a, ∑ b, P a b * P b a + ∑ a, ∑ b, N a b * P b a + ∑ a, ∑ b, k b * Q a b a +
      ∑ a, ∑ b, ∑ c, k b * (D a a b c * k c) + ∑ a, ∑ b, N a b * P b a = 0 := by
    rw [← h2]
    nth_rewrite 2 [← hp]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have h1' : ∀ c, ∑ b, k b * P c b = -∑ b, k b * N c b := fun c => by
    have h := h1 c
    simp only [mul_add, Finset.sum_add_distrib] at h
    linarith
  have e2 : ∑ b, k b * ∑ a, (Q b a a + ∑ c, (D b a a c * k c + G a a c * P c b)) =
      ∑ a, ∑ b, k b * Q a b a + ∑ a, ∑ b, ∑ c, k b * (D b a a c * k c) -
        ∑ a, ∑ e, G a a e * ∑ b, k b * N e b := by
    have hW : ∀ a, ∑ b, ∑ c, k b * (G a a c * P c b) = -∑ e, G a a e * ∑ b, k b * N e b := by
      intro a
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_neg, ← h1' c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [Finset.mul_sum (s := Finset.univ) (f := fun a => Q _ a a + _)]
    rw [Finset.sum_comm]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [← hW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hQ b a a, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  have hswap : ∑ a, ∑ b, P a b * N b a = ∑ a, ∑ b, N a b * P b a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have e4 : ∑ a, ∑ b, (P a b + N a b) * (P b a + N b a) =
      ∑ a, ∑ b, P a b * P b a + ∑ a, ∑ b, P a b * N b a + ∑ a, ∑ b, N a b * P b a +
        ∑ a, ∑ b, N a b * N b a := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2, e4, hswap]
  linarith

end Algebra

variable {U : Set (ι → ℝ)} {x : ι → ℝ} {g : (ι → ℝ) → Matrix ι ι ℝ} {K : (ι → ℝ) → ι → ℝ}

theorem fderiv_eq_sum_pd (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ b, v b * pd b f x := by
  have hv : v = ∑ b, v b • (Pi.single b 1 : ι → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]; rfl

theorem IsMetricOn.smooth_covDeriv (hg : IsMetricOn g U)
    (hK : ∀ a, ContDiffOn ℝ ∞ (fun y => K y a) U) (a b : ι) :
    ContDiffOn ℝ ∞ (covDeriv g K a b) U :=
  (smooth_pd hg.isOpen (hK a) b).add
    (ContDiffOn.sum fun c _ => (hg.smooth_christoffel a b c).mul (hK c))

theorem IsMetricOn.smooth_fieldExpansion (hg : IsMetricOn g U)
    (hK : ∀ a, ContDiffOn ℝ ∞ (fun y => K y a) U) : ContDiffOn ℝ ∞ (fieldExpansion g K) U :=
  ContDiffOn.sum fun a _ => hg.smooth_covDeriv hK a a

theorem pd_covDeriv (hg : IsMetricOn g U) (hK : ∀ a, ContDiffOn ℝ ∞ (fun y => K y a) U)
    (hx : x ∈ U) (e a b : ι) :
    pd e (covDeriv g K a b) x = pd e (pd b fun y => K y a) x +
      ∑ c, (pd e (christoffel g a b c) x * K x c +
        christoffel g a b c x * pd e (fun y => K y c) x) := by
  have hΓ : ∀ c, DifferentiableAt ℝ (christoffel g a b c) x := fun c =>
    differentiableAt_of_smoothOn hg.isOpen (hg.smooth_christoffel a b c) hx
  have hKd : ∀ c, DifferentiableAt ℝ (fun y => K y c) x := fun c =>
    differentiableAt_of_smoothOn hg.isOpen (hK c) hx
  have h1 : DifferentiableAt ℝ (pd b fun y => K y a) x :=
    differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hK a) b) hx
  have h2 : DifferentiableAt ℝ (fun y => ∑ c, christoffel g a b c y * K y c) x :=
    DifferentiableAt.fun_sum fun c _ => (hΓ c).mul (hKd c)
  change pd e (fun y => pd b (fun z => K z a) y + ∑ c, christoffel g a b c y * K y c) x = _
  have hs := pd_sum Finset.univ (F := fun c y => christoffel g a b c y * K y c)
    (fun c _ => (hΓ c).mul (hKd c)) e
  rw [pd_add h1 h2, hs]
  exact congrArg _ (Finset.sum_congr rfl fun c _ => pd_mul (hΓ c) (hKd c) e)

theorem raychaudhuri_equation (hg : IsMetricOn g U)
    (hK : ∀ a, ContDiffOn ℝ ∞ (fun y => K y a) U) (hgeo : IsGeodesicField g K U) (hx : x ∈ U) :
    ∑ b, K x b * pd b (fieldExpansion g K) x =
      -gradientTraceSq g K x - ∑ b, ∑ d, ricci g b d x * K x b * K x d := by
  have hB : ∀ a b, DifferentiableAt ℝ (covDeriv g K a b) x := fun a b =>
    differentiableAt_of_smoothOn hg.isOpen (hg.smooth_covDeriv hK a b) hx
  have hKd : ∀ c, DifferentiableAt ℝ (fun y => K y c) x := fun c =>
    differentiableAt_of_smoothOn hg.isOpen (hK c) hx
  have h2 : ∀ a, ∑ b, (pd a (fun y => K y b) x * covDeriv g K a b x +
      K x b * pd a (covDeriv g K a b) x) = 0 := by
    intro a
    have h0 : pd a (fun y => ∑ b, K y b * covDeriv g K a b y) x = 0 := by
      rw [pd_congr hg.isOpen (fun y hy => hgeo y hy a) hx a]
      exact pd_const 0 a
    have hs := pd_sum Finset.univ (F := fun b y => K y b * covDeriv g K a b y)
      (fun b _ => (hKd b).mul (hB a b)) a
    rw [← h0, hs]
    exact Finset.sum_congr rfl fun b _ => (pd_mul (hKd b) (hB a b) a).symm
  have hθ : ∀ b, pd b (fieldExpansion g K) x = ∑ a, pd b (covDeriv g K a a) x := fun b =>
    pd_sum Finset.univ (fun a _ => hB a a) b
  have key := raychaudhuri_algebra (K x) (fun a b => pd b (fun y => K y a) x)
    (fun a b c => christoffel g a b c x) (fun a b c => pd a (pd b fun y => K y c) x)
    (fun d a b c => pd d (christoffel g a b c) x)
    (fun a b c => hg.christoffel_symm hx a b c)
    (fun a b c => pd_comm hg.isOpen (hK c) hx a b) (fun c => hgeo x hx c)
    (by
      rw [← Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) => h2 a]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [pd_covDeriv hg hK hx]
      rfl)
  simp only [hθ, pd_covDeriv hg hK hx]
  exact key

end PhysProof.CoordinateCurvature

assert_no_sorry PhysProof.CoordinateCurvature.raychaudhuri_equation
assert_pure_kernel PhysProof.CoordinateCurvature.raychaudhuri_equation
