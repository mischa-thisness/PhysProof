import PhysProof.Physics.Gravity.NullCurvatureTensorRigidity
import PhysProof.Physics.Gravity.ChainObservationalEquivalence

/-! Local Curvature Clausius Invariance — Pointwise algebraic curvature at the point only rescales G; excludes curvature derivatives, higher powers, extra fields, preferred directions, non-conservation, and noisy or nonlocal rules. -/

noncomputable section

open Set Filter Topology Matrix Asymptotics
open PhysProof
open PhysProof.LCQFT
open PhysProof.CoordinateCurvature
open PhysProof.ClausiusHorizon
open PhysProof.EinsteinFromClausius
open PhysProof.ChainObservationalEquivalence
open PhysProof.NullCurvatureTensorRigidity hiding scalarCurvature

namespace PhysProof.ClausiusLocalCurvatureInvariance

def IsLorentzFrame (g : MetricField) (x : Coordinates) (P : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  P.det ≠ 0 ∧ Pᵀ * g x * P = minkowskiMetric

def loweredRiemann (g : MetricField) (x : Coordinates) (i j p q : Fin 4) : ℝ :=
  ∑ e : Fin 4, g x i e * riemann g e j p q x

def frameRiemannComponents (g : MetricField) (x : Coordinates) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (a b c d : Fin 4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
    P i a * P j b * P p c * P q d * loweredRiemann g x i j p q

def riemannAtPoint {g : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U)
    {x : Coordinates} (hx : x ∈ U) (P : Matrix (Fin 4) (Fin 4) ℝ) : AlgCurvatureTensor4 where
  toFun := frameRiemannComponents g x P
  antisymm_left a b c d := by
    have hlow : ∀ i j p q : Fin 4, loweredRiemann g x i j p q = -loweredRiemann g x j i p q := by
      intro i j p q
      have h0 := hg.curv_mul_inv hx p q
      have h1 := congrArg (fun M => g x * M * g x) h0
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h1
      have h2 : g x * (curv g p q x * (g x)⁻¹) * g x = g x * curv g p q x := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (g x * curv g p q x), hg.inv_mul hx,
          Matrix.mul_one]
      have h3 : g x * ((g x)⁻¹ * (curv g p q x)ᵀ) * g x = (curv g p q x)ᵀ * g x := by
        rw [← Matrix.mul_assoc (g x), hg.mul_inv hx, Matrix.one_mul]
      rw [h2, h3] at h1
      have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply] at hij
      have hL : ∑ e : Fin 4, g x i e * curv g p q x e j = loweredRiemann g x i j p q :=
        Finset.sum_congr rfl fun e _ => by rw [curv_apply]
      have hR : ∑ e : Fin 4, curv g p q x e i * g x e j = loweredRiemann g x j i p q :=
        Finset.sum_congr rfl fun e _ => by rw [curv_apply, hg.symm_apply hx j e, mul_comm]
      rw [hL, hR] at hij
      linarith
    unfold frameRiemannComponents
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hlow i j p q]
    ring
  antisymm_right a b c d := by
    have hlow : ∀ i j p q : Fin 4, loweredRiemann g x i j p q = -loweredRiemann g x i j q p := by
      intro i j p q
      unfold loweredRiemann
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← curv_apply, ← curv_apply, curv_antisymm p q, Matrix.neg_apply]
      ring
    unfold frameRiemannComponents
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [hlow i j p q]
    ring
  bianchi a b c d := by
    have hlow : ∀ i j p q : Fin 4,
        loweredRiemann g x i j p q + loweredRiemann g x i p q j +
          loweredRiemann g x i q j p = 0 := by
      intro i j p q
      unfold loweredRiemann
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hb := hg.first_bianchi hx e j p q
      linear_combination g x i e * hb
    unfold frameRiemannComponents
    have h2 :
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            P i a * P j c * P p d * P q b * loweredRiemann g x i j p q) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            P i a * P j b * P p c * P q d * loweredRiemann g x i p q j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      trans (∑ p : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4,
          P i a * P p c * P q d * P j b * loweredRiemann g x i p q j)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => by ring
    have h3 :
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            P i a * P j d * P p b * P q c * loweredRiemann g x i j p q) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            P i a * P j b * P p c * P q d * loweredRiemann g x i q j p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h2, h3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have hb := hlow i j p q
    linear_combination P i a * P j b * P p c * P q d * hb

def pointwiseModifiedEntropyChange {g T : MetricField} {x k : Coordinates}
    (H : LocalHorizon g T x k) (η deltaS : ℝ) (ε : ℝ) : ℝ :=
  H.generator.entropyChange η ε + (ε ^ 2 / 2) * deltaS

def ModifiedPointwiseClausius {g : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U)
    (T : StressField) (ħ η : ℝ) (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ) : Prop :=
  ∀ x (hx : x ∈ U), ∀ P : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzFrame g x P →
    ∀ u : MinkowskiSpace, IsFutureNull u →
      ∀ κ > 0, ∀ H : LocalHorizon g T x (P *ᵥ u),
        (fun ε =>
          heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
            unruhTemperature ħ κ *
              pointwiseModifiedEntropyChange H η (F (riemannAtPoint hg hx P) u) ε)
          =o[𝓝[>] 0] fun ε => ε ^ 2

def SatisfiesModifiedPointwiseClausius (U : Set Coordinates) (ħ G : ℝ)
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ) (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧
  ∃ hadm : AdmissibleSpacetime U s.1 s.2,
    ModifiedPointwiseClausius hadm.1 s.2 ħ (1 / (4 * G * ħ)) F ∧
    ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0

def ModifiedPointwiseSolutions (U : Set Coordinates) (ħ G : ℝ)
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ) : Set (MetricField × StressField) :=
  { s | SatisfiesModifiedPointwiseClausius U ħ G F s }

def FixedFramePointwiseClausius {g : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U)
    (T : StressField) (ħ η : ℝ) (P : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ) : Prop :=
  ∀ x (hx : x ∈ U), IsLorentzFrame g x (P x) ∧
    ∀ u : MinkowskiSpace, IsFutureNull u →
      ∀ κ > 0, ∀ H : LocalHorizon g T x (P x *ᵥ u),
        (fun ε =>
          heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
            unruhTemperature ħ κ *
              pointwiseModifiedEntropyChange H η (F (riemannAtPoint hg hx (P x)) u) ε)
          =o[𝓝[>] 0] fun ε => ε ^ 2

def FixedFramePointwiseSolutions (U : Set Coordinates) (ħ G : ℝ)
    (P : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ) : Set (MetricField × StressField) :=
  { s | 0 < ħ ∧ 0 < G ∧
    ∃ hadm : AdmissibleSpacetime U s.1 s.2,
      FixedFramePointwiseClausius hadm.1 s.2 ħ (1 / (4 * G * ħ)) P F ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0 }

def expFLRW4Frame (c : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => Real.exp (-(c * x 0)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

def flrw4AnisoFrameTensor (c : ℝ) : StressField :=
  fun _ => Matrix.diagonal ![c ^ 2, 0, -(c ^ 2), 0]

def flrw4AnisoFrameSource (c ħ G β : ℝ) : StressField :=
  fun x => coastingFluid4 c G x + (ħ * β / (2 * Real.pi)) • flrw4AnisoFrameTensor c x

def NoisyClausiusOnHorizons (g T : MetricField) (U : Set Coordinates)
    (ħ η σ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
    ∀ κ > 0, ∀ H : LocalHorizon g T x k,
      ∃ r : ℝ, |r| ≤ σ * (k ⬝ᵥ k) ∧
        (fun ε =>
          heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
            unruhTemperature ħ κ * pointwiseModifiedEntropyChange H η r ε)
          =o[𝓝[>] 0] fun ε => ε ^ 2

def NoisyClausiusSolutions (U : Set Coordinates) (ħ G σ : ℝ) :
    Set (MetricField × StressField) :=
  { s | 0 < ħ ∧ 0 < G ∧ 0 ≤ σ ∧
    AdmissibleSpacetime U s.1 s.2 ∧
    NoisyClausiusOnHorizons s.1 s.2 U ħ (1 / (4 * G * ħ)) σ ∧
    ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0 }

def flatNoiseStress (ħ σ : ℝ) : StressField :=
  fun _ => (ħ * σ / (4 * Real.pi)) • Matrix.diagonal ![3, 1, 1, 1]

theorem pointwise_curvature_clausius_solutions_eq_gr_rescaled_G
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G)
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (hscale : ∀ R k, IsFutureNull k → ∀ (s : ℝ), 0 < s →
      F R (s • k) = s ^ 2 * F R k)
    (hlorentz : ∀ (Λ : RestrictedLorentzGroup) R k, IsFutureNull k →
      F (lorentzActRiemann Λ R) (lorentzAction Λ k) = F R k) :
    ∃! c : ℝ,
      (∀ R k, IsFutureNull k → F R k = c * ricciNull R k) ∧
      (0 < 1 / (4 * G * ħ) + c →
        let G_eff : ℝ := 1 / (4 * ħ * (1 / (4 * G * ħ) + c))
        0 < G_eff ∧
        0 < 1 + 4 * G * ħ * c ∧
        G_eff = G / (1 + 4 * G * ħ * c) ∧
        ModifiedPointwiseSolutions U ħ G F = NonlinearGRSolutions U G_eff ∧
        ∀ (α : Type) (O : MetricField × StressField → α),
          O '' ModifiedPointwiseSolutions U ħ G F = O '' NonlinearGRSolutions U G_eff) := by
  sorry

theorem clausius_rescaled_G_witness_and_four_doors
    {c ħ G α β ζ ε σ γ_log A₁ A₂ : ℝ}
    (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G)
    (hα : α ≠ 0) (hα_eff : 0 < 1 / (4 * G * ħ) + α)
    (hβ : β ≠ 0) (hζ : 0 < ζ) (hε : ε ≠ 0) (hσ : 0 < σ)
    (hγ : γ_log ≠ 0) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂)
    (hpos₁ : 0 < 1 + logAreaFractionalShift G ħ γ_log A₁) :
    let G_eff : ℝ := 1 / (4 * ħ * (1 / (4 * G * ħ) + α))
    0 < G_eff ∧
    0 < 1 + 4 * G * ħ * α ∧
    G_eff = G / (1 + 4 * G * ħ * α) ∧
    G_eff ≠ G ∧
    ModifiedPointwiseSolutions univ ħ G (fun _ _ => 0) = NonlinearGRSolutions univ G ∧
    ModifiedPointwiseSolutions univ ħ G (fun R k => α * ricciNull R k) =
      NonlinearGRSolutions univ G_eff ∧
    (expFLRW4 c, coastingFluid4 c G_eff) ∈
      ModifiedPointwiseSolutions univ ħ G (fun R k => α * ricciNull R k) ∧
    (expFLRW4 c, coastingFluid4 c G_eff) ∉ NonlinearGRSolutions univ G ∧
    ModifiedPointwiseSolutions univ ħ G (fun R k => α * ricciNull R k) ≠
      NonlinearGRSolutions univ G ∧
    (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∈ HigherCurvatureSolutions univ ħ G α ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4HigherCurvatureSource c G α) e x = 0) ∧
    (∀ G' : ℝ, (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∉ NonlinearGRSolutions univ G') ∧
    (expFLRW4 c, flrw4AnisoFrameSource c ħ G β) ∈
      FixedFramePointwiseSolutions univ ħ G (expFLRW4Frame c)
        (fun R u => β * frameComponentScalar R u) ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4AnisoFrameSource c ħ G β) e x = 0) ∧
    (∀ G' : ℝ, (expFLRW4 c, flrw4AnisoFrameSource c ħ G β) ∉ NonlinearGRSolutions univ G') ∧
    (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ∈
      NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4ShearNonEquilibriumSource c ħ G ζ) e x = 0) ∧
    (∀ G' : ℝ,
      (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ∉ NonlinearGRSolutions univ G') ∧
    LogAreaSolutions univ ħ G γ_log A₁ ≠ LogAreaSolutions univ ħ G γ_log A₂ ∧
    (¬ ∃ G' : ℝ,
      LogAreaSolutions univ ħ G γ_log A₁ = NonlinearGRSolutions univ G' ∧
      LogAreaSolutions univ ħ G γ_log A₂ = NonlinearGRSolutions univ G') ∧
    (expFLRW4 c, flrw4VariableLambdaSource c G ε) ∈
      VariableLambdaSolutions univ ħ G ε (fun x => x 0) ∧
    divergence (expFLRW4 c) (flrw4VariableLambdaSource c G ε) 0 0 ≠ 0 ∧
    (∀ G' : ℝ, (expFLRW4 c, flrw4VariableLambdaSource c G ε) ∉ NonlinearGRSolutions univ G') ∧
    NoisyClausiusSolutions univ ħ G 0 = NonlinearGRSolutions univ G ∧
    ((fun _ => eta), flatNoiseStress ħ σ) ∈ NoisyClausiusSolutions univ ħ G σ ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (fun _ => eta) (flatNoiseStress ħ σ) e x = 0) ∧
    (∀ G' : ℝ, ((fun _ => eta), flatNoiseStress ħ σ) ∉ NonlinearGRSolutions univ G') := by
  sorry

end PhysProof.ClausiusLocalCurvatureInvariance
