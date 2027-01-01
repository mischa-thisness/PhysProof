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

private theorem eta_eq_minkowskiMetric : eta = minkowskiMetric := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [eta, minkowskiMetric]

private theorem isLorentzianAt_iff_exists_isLorentzFrame (g : MetricField) (x : Coordinates) :
    IsLorentzianAt g x ↔ ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzFrame g x P := by
  simp only [IsLorentzianAt, IsLorentzFrame, eta_eq_minkowskiMetric]

private theorem lorentzInner_eq_quad_minkowskiMetric (u v : Coordinates) :
    lorentzInner u v = quad minkowskiMetric u v := by
  unfold lorentzInner quad
  simp only [minkowskiMetric, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  simp

private theorem quad_neg_self (B : Matrix (Fin 4) (Fin 4) ℝ) (k : Coordinates) :
    quad B (-k) (-k) = quad B k k := by
  simp [quad, Matrix.mulVec_neg]

private theorem frame_inv_metric {g : MetricField} {x : Coordinates}
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsLorentzFrame g x P) :
    P * minkowskiMetric * Pᵀ = (g x)⁻¹ := by
  have h1 : Pᵀ * (g x * P * minkowskiMetric) = 1 := by
    calc Pᵀ * (g x * P * minkowskiMetric)
        = (Pᵀ * g x * P) * minkowskiMetric := by simp [Matrix.mul_assoc]
      _ = minkowskiMetric * minkowskiMetric := by rw [hP.2]
      _ = 1 := minkowskiMetric_sq_eq_one
  have h2 : g x * (P * minkowskiMetric * Pᵀ) = 1 := by
    have hcomm := mul_eq_one_comm.mp h1
    simpa only [Matrix.mul_assoc] using hcomm
  exact (Matrix.inv_eq_right_inv h2).symm

private theorem ricciTensor_riemannAtPoint {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsLorentzFrame g x P) :
    ricciTensor (riemannAtPoint hg hx P) = Pᵀ * ricciMatrix g x * P := by
  have hinv := frame_inv_metric hP
  have hframe_contract : ∀ i p : Fin 4,
      ∑ b : Fin 4, ∑ d : Fin 4, minkowskiMetric b d * (P i b * P p d) = (g x)⁻¹ i p := by
    intro i p
    have hip := congrFun (congrFun hinv i) p
    rw [← hip]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  have hginv_g : ∀ p e : Fin 4,
      ∑ i : Fin 4, (g x)⁻¹ i p * g x i e = if p = e then 1 else 0 := by
    intro p e
    have hpe := congrFun (congrFun (hg.inv_mul hx) p) e
    simp only [Matrix.mul_apply, Matrix.one_apply] at hpe
    rw [← hpe]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym : (g x)⁻¹ i p = (g x)⁻¹ p i := congrFun (congrFun (hg.inv_transpose hx) p) i
    rw [hsym]
  ext a c
  simp only [ricciTensor, riemannAtPoint, frameRiemannComponents, Matrix.of_apply]
  have hswap :
      (∑ b : Fin 4, ∑ d : Fin 4, minkowskiMetric b d *
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          P i b * P j a * P p d * P q c * loweredRiemann g x i j p q) =
      ∑ j : Fin 4, ∑ q : Fin 4, P j a * P q c *
        ∑ p : Fin 4, ∑ i : Fin 4, (g x)⁻¹ i p * loweredRiemann g x i j p q := by
    simp_rw [Finset.mul_sum]
    calc ∑ b : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q)
        = ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            (minkowskiMetric b d * (P i b * P p d)) *
              (P j a * P q c * loweredRiemann g x i j p q) := by
          trans (∑ b : Fin 4, ∑ i : Fin 4, ∑ d : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          trans (∑ i : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun i _ => ?_
          trans (∑ b : Fin 4, ∑ j : Fin 4, ∑ d : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          trans (∑ j : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun j _ => ?_
          trans (∑ b : Fin 4, ∑ p : Fin 4, ∑ d : Fin 4, ∑ q : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          trans (∑ p : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ q : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun p _ => ?_
          trans (∑ b : Fin 4, ∑ q : Fin 4, ∑ d : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          trans (∑ q : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              minkowskiMetric b d * (P i b * P j a * P p d * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_comm
          exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            (g x)⁻¹ i p * (P j a * P q c * loweredRiemann g x i j p q) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [← Finset.sum_mul, hframe_contract i p]
      _ = ∑ j : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4, ∑ i : Fin 4,
            P j a * P q c * ((g x)⁻¹ i p * loweredRiemann g x i j p q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          trans (∑ i : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
              (g x)⁻¹ i p * (P j a * P q c * loweredRiemann g x i j p q))
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hswap]
  have hinner : ∀ j q : Fin 4,
      ∑ p : Fin 4, ∑ i : Fin 4, (g x)⁻¹ i p * loweredRiemann g x i j p q =
        ricciMatrix g x j q := by
    intro j q
    simp only [ricciMatrix, Matrix.of_apply, ricci]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold loweredRiemann
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ e : Fin 4,
        ∑ i : Fin 4, (g x)⁻¹ i p * (g x i e * riemann g e j p q x) =
          (if p = e then 1 else 0) * riemann g e j p q x := fun e => by
      have : ∑ i : Fin 4, (g x)⁻¹ i p * (g x i e * riemann g e j p q x) =
          (∑ i : Fin 4, (g x)⁻¹ i p * g x i e) * riemann g e j p q x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hginv_g p e]
    simp_rw [hstep]
    simp
  simp_rw [hinner]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring

private theorem ricciNull_riemannAtPoint {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsLorentzFrame g x P) (u : MinkowskiSpace) :
    ricciNull (riemannAtPoint hg hx P) u = quad (ricciMatrix g x) (P *ᵥ u) (P *ᵥ u) := by
  unfold ricciNull
  rw [ricciTensor_riemannAtPoint hg hx hP]
  exact quad_congr P (ricciMatrix g x) u u

private theorem pointwiseModifiedClausius_localHorizon_iff
    {g T : MetricField} {x k : Coordinates} (H : LocalHorizon g T x k)
    {ħ κ : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ) (η deltaS : ℝ) :
    ((fun ε =>
        heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
          unruhTemperature ħ κ * pointwiseModifiedEntropyChange H η deltaS ε)
      =o[𝓝[>] 0] fun ε => ε ^ 2) ↔
      η * quad (ricciMatrix g x) k k + deltaS = (2 * Real.pi / ħ) * quad (T x) k k := by
  have hsum : (fun ε =>
      (heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
        unruhTemperature ħ κ * pointwiseModifiedEntropyChange H η deltaS ε) -
      (κ * quad (T x) k k / 2 -
        unruhTemperature ħ κ * (η * quad (ricciMatrix g x) k k / 2 + deltaS / 2)) * ε ^ 2)
      =o[𝓝[>] 0] fun ε => ε ^ 2 := by
    have hQ := H.generator.heatFlux_isLittleO κ
    have hS := H.generator.entropyChange_isLittleO η
    simp only [H.start, H.direction] at hQ hS
    refine (hQ.sub (hS.const_mul_left (unruhTemperature ħ κ))).congr_left fun ε => ?_
    unfold pointwiseModifiedEntropyChange
    ring
  have hcoef : κ * quad (T x) k k / 2 -
      unruhTemperature ħ κ * (η * quad (ricciMatrix g x) k k / 2 + deltaS / 2) = 0 ↔
      η * quad (ricciMatrix g x) k k + deltaS = (2 * Real.pi / ħ) * quad (T x) k k := by
    unfold unruhTemperature
    have hπ := Real.pi_pos
    constructor
    · intro h
      have hmul : κ * (2 * Real.pi * quad (T x) k k -
          ħ * (η * quad (ricciMatrix g x) k k + deltaS)) = 0 := by
        field_simp [hπ.ne'] at h
        linarith
      have hinner := (mul_eq_zero.mp hmul).resolve_left hκ.ne'
      field_simp [hħ.ne']
      linarith
    · intro h
      rw [← add_div, h]
      field_simp [hπ.ne', hħ.ne']
      ring
  rw [← hcoef]
  constructor
  · intro h
    refine not_isLittleO_sq ((h.sub hsum).congr_left fun ε => ?_)
    ring
  · intro h
    refine hsum.congr_left fun ε => ?_
    rw [h]
    ring

private theorem modifiedPointwiseClausius_iff_clausius_of_const_ricci
    {U : Set Coordinates} {g T : MetricField} (hadm : AdmissibleSpacetime U g T)
    {ħ η c : ℝ} (hħ : 0 < ħ) (hηc : 0 < η + c)
    {F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ}
    (hF : ∀ R u, IsFutureNull u → F R u = c * ricciNull R u) :
    ModifiedPointwiseClausius hadm.1 T ħ η F ↔
      ClausiusOnEveryLocalHorizon g T U ħ (η + c) := by
  rw [clausius_on_every_localHorizon_iff_null_equation hadm.1 hadm.2.2.1 hħ hηc]
  constructor
  · intro hM x hx k hk
    obtain ⟨P, hP⟩ := (isLorentzianAt_iff_exists_isLorentzFrame g x).mp (hadm.2.1 x hx)
    let u : Coordinates := P⁻¹ *ᵥ k
    have hPu : P *ᵥ u = k := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.1),
        Matrix.one_mulVec]
    have hu_null : lorentzInner u u = 0 := by
      rw [lorentzInner_eq_quad_minkowskiMetric, ← hP.2, quad_congr, hPu, hk]
    have hfrom_future : ∀ w : Coordinates, IsFutureNull w →
        quad (ricciMatrix g x) (P *ᵥ w) (P *ᵥ w) =
          2 * Real.pi / (ħ * (η + c)) * quad (T x) (P *ᵥ w) (P *ᵥ w) := by
      intro w hw
      obtain ⟨H⟩ := exists_localHorizon hadm.1 hadm.2.2.1 hx (P *ᵥ w)
      have hcl := (pointwiseModifiedClausius_localHorizon_iff H hħ one_pos η
        (F (riemannAtPoint hadm.1 hx P) w)).mp (hM x hx P hP w hw 1 one_pos H)
      rw [hF _ w hw, ricciNull_riemannAtPoint hadm.1 hx hP w] at hcl
      field_simp [hħ.ne', hηc.ne'] at hcl ⊢
      linarith
    rcases lt_trichotomy (u 0) 0 with hneg | hzero | hpos
    · have hneg_u : IsFutureNull (-u) := by
        refine ⟨by simp [hneg], ?_⟩
        rw [lorentzInner_eq_quad_minkowskiMetric, quad_neg_self,
          ← lorentzInner_eq_quad_minkowskiMetric, hu_null]
      have hres := hfrom_future (-u) hneg_u
      rw [Matrix.mulVec_neg, hPu, quad_neg_self, quad_neg_self] at hres
      exact hres
    · have hu0 : u = 0 := by
        have hsq : -(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 = 0 := by
          have := hu_null
          simp only [lorentzInner, minkowskiMetric, Matrix.mulVec_diagonal, dotProduct,
            Fin.sum_univ_four] at this
          simp only [↓reduceIte, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide,
            show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide] at this
          linarith
        rw [hzero] at hsq
        have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
        have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
        have h3 : u 3 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
        funext i
        fin_cases i <;> simp [hzero, h1, h2, h3]
      have hk0 : k = 0 := by rw [← hPu, hu0, Matrix.mulVec_zero]
      rw [hk0]
      simp [quad]
    · have hres := hfrom_future u ⟨hpos, hu_null⟩
      rwa [hPu] at hres
  · intro hN x hx P hP u hu κ hκ H
    have hk : quad (g x) (P *ᵥ u) (P *ᵥ u) = 0 := by
      rw [← quad_congr, hP.2, ← lorentzInner_eq_quad_minkowskiMetric, hu.2]
    have hEq := hN x hx (P *ᵥ u) hk
    refine (pointwiseModifiedClausius_localHorizon_iff H hħ hκ η
      (F (riemannAtPoint hadm.1 hx P) u)).mpr ?_
    rw [hF _ u hu, ricciNull_riemannAtPoint hadm.1 hx hP u, hEq]
    field_simp [hħ.ne', hηc.ne']

private theorem modifiedPointwiseSolutions_eq_gr_of_const_ricci
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G c : ℝ}
    (hħ : 0 < ħ) (hG : 0 < G) (hc_eff : 0 < 1 / (4 * G * ħ) + c)
    {F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ}
    (hF : ∀ R u, IsFutureNull u → F R u = c * ricciNull R u) :
    let G_eff : ℝ := 1 / (4 * ħ * (1 / (4 * G * ħ) + c))
    0 < G_eff ∧
    0 < 1 + 4 * G * ħ * c ∧
    G_eff = G / (1 + 4 * G * ħ * c) ∧
    ModifiedPointwiseSolutions U ħ G F = NonlinearGRSolutions U G_eff := by
  dsimp only
  set η_eff : ℝ := 1 / (4 * G * ħ) + c
  set G_eff : ℝ := 1 / (4 * ħ * η_eff)
  have hG_eff : 0 < G_eff := by positivity
  have hden : 0 < 1 + 4 * G * ħ * c := by
    have h4 : 0 < 4 * G * ħ := by positivity
    have hmul : 0 < (4 * G * ħ) * η_eff := mul_pos h4 hc_eff
    have heq : (4 * G * ħ) * η_eff = 1 + 4 * G * ħ * c := by
      dsimp only [η_eff]
      field_simp [hG.ne', hħ.ne']
    linarith
  have hGeff_eq : G_eff = G / (1 + 4 * G * ħ * c) := by
    dsimp only [G_eff, η_eff]
    field_simp [hG.ne', hħ.ne', hc_eff.ne', hden.ne']
  have hη_eq : 1 / (4 * G_eff * ħ) = η_eff := by
    dsimp only [G_eff]
    field_simp [hħ.ne', hc_eff.ne']
  have hset : ModifiedPointwiseSolutions U ħ G F = NonlinearGRSolutions U G_eff := by
    ext ⟨g, T⟩
    simp only [ModifiedPointwiseSolutions, NonlinearGRSolutions, Set.mem_ofPred_eq,
      SatisfiesModifiedPointwiseClausius, SatisfiesNonlinearGR]
    constructor
    · rintro ⟨_, _, hadm, hM, hcons⟩
      have hC : ClausiusOnEveryLocalHorizon g T U ħ (1 / (4 * G_eff * ħ)) := by
        rw [hη_eq]
        exact (modifiedPointwiseClausius_iff_clausius_of_const_ricci hadm hħ hc_eff hF).mp hM
      refine ⟨hG_eff, hadm, ?_⟩
      exact (einstein_equation_iff_clausius_and_conservation
        hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hħ hG_eff).mpr ⟨hC, hcons⟩
    · rintro ⟨_, hadm, hE⟩
      obtain ⟨hC, hcons⟩ := (einstein_equation_iff_clausius_and_conservation
        hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hħ hG_eff).mp hE
      rw [hη_eq] at hC
      have hM := (modifiedPointwiseClausius_iff_clausius_of_const_ricci hadm hħ hc_eff hF).mpr hC
      exact ⟨hħ, hG, hadm, hM, hcons⟩
  exact ⟨hG_eff, hden, hGeff_eq, hset⟩

private theorem expFLRW4_isMetricOn (c : ℝ) : IsMetricOn (expFLRW4 c) univ :=
  CurvedNullToTensor.expFLRW_isMetricOn c

private theorem minkowskiMat4_eq_minkowskiMetric :
    CurvedNullToTensor.minkowskiMat (d := 4) = minkowskiMetric := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag, minkowskiMetric]

private theorem expFLRW4Frame_isLorentzFrame (c : ℝ) (x : Coordinates) :
    IsLorentzFrame (expFLRW4 c) x (expFLRW4Frame c x) := by
  refine ⟨?_, ?_⟩
  · have hmul : expFLRW4Frame c x *
        (Real.exp (c * x 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
      simp only [expFLRW4Frame, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · simp only [expFLRW4Frame, expFLRW4, CurvedNullToTensor.expFLRW, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul]
    have hexp : Real.exp (-(c * x 0)) * (Real.exp (2 * c * x 0) * Real.exp (-(c * x 0))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h0 : -(c * x 0) + (2 * c * x 0 + -(c * x 0)) = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hexp, one_smul, minkowskiMat4_eq_minkowskiMetric]

private theorem riemann_expFLRW4_a_2_d_2 (c : ℝ) (a d : Fin 4) (x : Coordinates) :
    riemann (expFLRW4 c) a 2 d 2 x =
      if a = d ∧ (a = 1 ∨ a = 3) then c ^ 2 else 0 := by
  simp only [riemann, expFLRW4, CurvedNullToTensor.christoffel_expFLRW, pd_const, sub_self,
    zero_add, Fin.sum_univ_four]
  unfold CurvedNullToTensor.expFLRWChristoffel CurvedNullToTensor.minkowskiDiag
  fin_cases a <;> fin_cases d <;> simp <;> ring

private theorem frameComponentScalar_expFLRW4 (c : ℝ) (x : Coordinates) (u : MinkowskiSpace)
    (hu : lorentzInner u u = 0) :
    frameComponentScalar
        (riemannAtPoint (expFLRW4_isMetricOn c) (mem_univ x)
          (expFLRW4Frame c x)) u =
      quad (flrw4AnisoFrameTensor c x)
        (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) := by
  have hR : ∀ a d : Fin 4,
      (riemannAtPoint (expFLRW4_isMetricOn c) (mem_univ x)
          (expFLRW4Frame c x)).toFun a 2 d 2 =
        if a = d ∧ (a = 1 ∨ a = 3) then c ^ 2 * Real.exp (-(2 * c * x 0)) else 0 := by
    intro a d
    simp only [riemannAtPoint, frameRiemannComponents, expFLRW4Frame, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (2 : Fin 4)]
      · rw [Finset.sum_eq_single d]
        · rw [Finset.sum_eq_single (2 : Fin 4)]
          · simp only [↓reduceIte, mul_one]
            have hexp : Real.exp (-(c * x 0)) * Real.exp (-(c * x 0)) *
                Real.exp (-(c * x 0)) * Real.exp (-(c * x 0)) =
                Real.exp (-(4 * c * x 0)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            rw [hexp]
            have hlow : loweredRiemann (expFLRW4 c) x a 2 d 2 =
                Real.exp (2 * c * x 0) * CurvedNullToTensor.minkowskiDiag a a *
                  riemann (expFLRW4 c) a 2 d 2 x := by
              unfold loweredRiemann
              rw [Finset.sum_eq_single a]
              · simp [expFLRW4, CurvedNullToTensor.expFLRW, CurvedNullToTensor.minkowskiMat]
              · intro e _ hea
                simp [expFLRW4, CurvedNullToTensor.expFLRW, CurvedNullToTensor.minkowskiMat,
                  CurvedNullToTensor.minkowskiDiag, Ne.symm hea]
              · simp
            rw [hlow, riemann_expFLRW4_a_2_d_2]
            have hexp2 : Real.exp (-(4 * c * x 0)) * Real.exp (2 * c * x 0) =
                Real.exp (-(2 * c * x 0)) := by
              rw [← Real.exp_add]; congr 1; ring
            unfold CurvedNullToTensor.minkowskiDiag
            fin_cases a <;> fin_cases d <;> simp
            · linear_combination c ^ 2 * hexp2
            · linear_combination c ^ 2 * hexp2
          · intro q _ hq; simp [hq]
          · simp
        · intro p _ hp; simp [hp]
        · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi; simp [hi]
    · simp
  have hL : frameComponentScalar
      (riemannAtPoint (expFLRW4_isMetricOn c) (mem_univ x)
        (expFLRW4Frame c x)) u =
      c ^ 2 * Real.exp (-(2 * c * x 0)) * ((u 1) ^ 2 + (u 3) ^ 2) := by
    unfold frameComponentScalar
    simp_rw [hR]
    simp [Fin.sum_univ_four]
    ring
  have hRquad : quad (flrw4AnisoFrameTensor c x)
      (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) =
      c ^ 2 * Real.exp (-(2 * c * x 0)) * ((u 0) ^ 2 - (u 2) ^ 2) := by
    have hexp : Real.exp (-(c * x 0)) * Real.exp (-(c * x 0)) = Real.exp (-(2 * c * x 0)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    unfold quad flrw4AnisoFrameTensor expFLRW4Frame
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hdiag : u ⬝ᵥ (Matrix.diagonal ![c ^ 2, 0, -(c ^ 2), 0] *ᵥ u) =
        c ^ 2 * ((u 0) ^ 2 - (u 2) ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal, Fin.isValue]
      have h0 : (![c ^ 2, 0, -(c ^ 2), 0] : Fin 4 → ℝ) 0 = c ^ 2 := by simp
      have h1 : (![c ^ 2, 0, -(c ^ 2), 0] : Fin 4 → ℝ) 1 = 0 := by simp
      have h2 : (![c ^ 2, 0, -(c ^ 2), 0] : Fin 4 → ℝ) 2 = -(c ^ 2) := by simp
      have h3 : (![c ^ 2, 0, -(c ^ 2), 0] : Fin 4 → ℝ) 3 = 0 := by simp
      rw [h0, h1, h2, h3]
      ring
    rw [hdiag]
    linear_combination c ^ 2 * ((u 0) ^ 2 - (u 2) ^ 2) * hexp
  have hnull : -(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 = 0 := by
    have := hu
    simp only [lorentzInner, minkowskiMetric, Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_four] at this
    simp only [↓reduceIte, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide] at this
    linarith
  rw [hL, hRquad]
  linear_combination c ^ 2 * Real.exp (-(2 * c * x 0)) * hnull

private theorem pd_exp_scaled_time_aux (a : ℝ) (e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => Real.exp (a * y 0)) x =
      if e = 0 then a * Real.exp (a * x 0) else 0 := by
  let L : Coordinates →L[ℝ] ℝ := a • (ContinuousLinearMap.proj (0 : Fin 4))
  have hL : HasFDerivAt (fun y : Coordinates => a * y 0) L x :=
    ((ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt).const_mul a
  have hExp : HasFDerivAt (fun y : Coordinates => Real.exp (a * y 0))
      (Real.exp (a * x 0) • L) x := hL.exp
  rw [pd, hExp.fderiv]
  by_cases he : e = 0
  · subst he; simp [L]; ring
  · simp [L, he, Ne.symm he]

private theorem flrw4AnisoFrameTensor_conserved (c : ℝ) (e : Fin 4) (x : Coordinates) :
    divergence (expFLRW4 c) (flrw4AnisoFrameTensor c) e x = 0 := by
  have hraise : ∀ y : Coordinates, ∀ d f : Fin 4,
      raise (expFLRW4 c) (flrw4AnisoFrameTensor c) y d f =
        if d = f ∧ (d = 0 ∨ d = 2) then (-(c ^ 2)) * Real.exp ((-(2 * c)) * y 0) else 0 := by
    intro y d f
    unfold raise flrw4AnisoFrameTensor
    have hinv : (expFLRW4 c y)⁻¹ = CurvedNullToTensor.expFLRWInv (d := 4) c y :=
      CurvedNullToTensor.expFLRW_inv (d := 4) c y
    rw [hinv]
    simp only [Matrix.mul_apply, CurvedNullToTensor.expFLRWInv, Matrix.smul_apply, smul_eq_mul,
      CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag,
      Matrix.diagonal_apply, Fin.sum_univ_four]
    fin_cases d <;> fin_cases f <;> simp <;> ring_nf
  have hdiff : DifferentiableAt ℝ (fun y : Coordinates => Real.exp ((-(2 * c)) * y 0)) x :=
    (Real.differentiable_exp.comp
      ((ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiable.const_mul
        (-(2 * c)))) x
  have hpd_term : ∀ d : Fin 4,
      pd d (fun y => raise (expFLRW4 c) (flrw4AnisoFrameTensor c) y d e) x =
        if d = 0 ∧ e = 0 then 2 * c ^ 3 * Real.exp ((-(2 * c)) * x 0) else 0 := by
    intro d
    have hfun : (fun y => raise (expFLRW4 c) (flrw4AnisoFrameTensor c) y d e) =
        fun y => if d = e ∧ (d = 0 ∨ d = 2) then (-(c ^ 2)) * Real.exp ((-(2 * c)) * y 0) else 0 :=
      funext fun y => hraise y d e
    rw [hfun]
    by_cases hde : d = e ∧ (d = 0 ∨ d = 2)
    · have hfun' : (fun y : Coordinates =>
          if d = e ∧ (d = 0 ∨ d = 2) then (-(c ^ 2)) * Real.exp ((-(2 * c)) * y 0) else 0) =
          fun y => (-(c ^ 2)) * Real.exp ((-(2 * c)) * y 0) := funext fun _ => ite_eq_left hde
      rw [hfun', pd_const_mul (-(c ^ 2)) hdiff d, pd_exp_scaled_time_aux (-(2 * c)) d x]
      rcases hde with ⟨rfl, hd0 | hd2⟩
      · subst hd0; simp; ring
      · subst hd2; simp
    · have hfun' : (fun y : Coordinates =>
          if d = e ∧ (d = 0 ∨ d = 2) then (-(c ^ 2)) * Real.exp ((-(2 * c)) * y 0) else 0) =
          fun _ => 0 := funext fun _ => ite_eq_right hde
      rw [hfun', pd_const]
      split_ifs with h0
      · exact (hde ⟨h0.1.trans h0.2.symm, Or.inl h0.1⟩).elim
      · rfl
  unfold divergence
  simp_rw [hpd_term, hraise, expFLRW4, CurvedNullToTensor.christoffel_expFLRW]
  unfold CurvedNullToTensor.expFLRWChristoffel CurvedNullToTensor.minkowskiDiag
  fin_cases e
  · simp [Fin.sum_univ_four]; ring
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]

private theorem flrw4AnisoFrameSource_door2a {c ħ G β : ℝ}
    (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) (hβ : β ≠ 0) :
    (expFLRW4 c, flrw4AnisoFrameSource c ħ G β) ∈
      FixedFramePointwiseSolutions univ ħ G (expFLRW4Frame c)
        (fun R u => β * frameComponentScalar R u) ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4AnisoFrameSource c ħ G β) e x = 0) ∧
    (∀ G' : ℝ, (expFLRW4 c, flrw4AnisoFrameSource c ħ G β) ∉ NonlinearGRSolutions univ G') := by
  have hπ := Real.pi_pos
  have h8G : (8 * Real.pi * G : ℝ) ≠ 0 := by positivity
  have hg := expFLRW4_isMetricOn c
  have hT0 : Smooth univ (coastingFluid4 c G) := fun _ _ => contDiffOn_const
  have hA : Smooth univ (flrw4AnisoFrameTensor c) := fun _ _ => contDiffOn_const
  have hTsm : Smooth univ (flrw4AnisoFrameSource c ħ G β) := fun _ _ => contDiffOn_const
  have hTsymm : ∀ x ∈ (univ : Set Coordinates),
      (flrw4AnisoFrameSource c ħ G β x)ᵀ = flrw4AnisoFrameSource c ħ G β x := fun x _ => by
    unfold flrw4AnisoFrameSource flrw4AnisoFrameTensor
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.diagonal_transpose]
    congr 1
    ext a b
    simp only [Matrix.transpose_apply, coastingFluid4, CurvedNullToTensor.coastingFluid,
      Matrix.of_apply]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hadm : AdmissibleSpacetime univ (expFLRW4 c) (flrw4AnisoFrameSource c ħ G β) :=
    ⟨hg, fun x _ => (isLorentzianAt_iff_exists_isLorentzFrame _ x).mpr
      ⟨expFLRW4Frame c x, expFLRW4Frame_isLorentzFrame c x⟩, hTsm, hTsymm⟩
  have hDiv : ∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4AnisoFrameSource c ħ G β) e x = 0 := by
    intro x e
    have hcongr : ∀ y ∈ (univ : Set Coordinates),
        flrw4AnisoFrameSource c ħ G β y =
          (ħ * β / (2 * Real.pi)) • flrw4AnisoFrameTensor c y + coastingFluid4 c G y :=
      fun y _ => by simp [flrw4AnisoFrameSource, add_comm]
    have hdiv_coast : divergence (expFLRW4 c) (coastingFluid4 c G) e x = 0 :=
      CurvedNullToTensor.coastingFluid_conserved h8G e x
    rw [divergence_congr hg.isOpen hcongr (mem_univ x) e,
      divergence_smul_add hg hA hT0 (ħ * β / (2 * Real.pi)) (mem_univ x) e,
      flrw4AnisoFrameTensor_conserved c e x, hdiv_coast]
    ring
  have hIn : (expFLRW4 c, flrw4AnisoFrameSource c ħ G β) ∈
      FixedFramePointwiseSolutions univ ħ G (expFLRW4Frame c)
        (fun R u => β * frameComponentScalar R u) := by
    refine ⟨hħ, hG, hadm, fun x hx => ⟨expFLRW4Frame_isLorentzFrame c x, fun u hu κ hκ H => ?_⟩,
      fun x _ e => hDiv x e⟩
    refine (pointwiseModifiedClausius_localHorizon_iff H hħ hκ (1 / (4 * G * ħ))
      (β * frameComponentScalar (riemannAtPoint hadm.1 hx (expFLRW4Frame c x)) u)).mpr ?_
    have hk_null : quad (expFLRW4 c x) (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) = 0 := by
      rw [← quad_congr, (expFLRW4Frame_isLorentzFrame c x).2,
        ← lorentzInner_eq_quad_minkowskiMetric, hu.2]
    have hE := CurvedNullToTensor.expFLRW_einstein_tensor_eq (d := 4) (α := c) h8G x
    have hRic : quad (ricciMatrix (expFLRW4 c) x)
        (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) =
        (8 * Real.pi * G) * quad (coastingFluid4 c G x)
          (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) := by
      have hq := congrArg (fun M => quad M (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u)) hE
      simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hq
      change quad (ricciMatrix (expFLRW4 c) x) _ _ -
          scalarCurvature (expFLRW4 c) x / 2 * quad (expFLRW4 c x) _ _ =
          8 * Real.pi * G * quad (coastingFluid4 c G x) _ _ at hq
      rw [hk_null, mul_zero, sub_zero] at hq
      exact hq
    have hframe := frameComponentScalar_expFLRW4 c x u hu.2
    have hTquad : quad (flrw4AnisoFrameSource c ħ G β x)
        (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) =
        quad (coastingFluid4 c G x) (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) +
        (ħ * β / (2 * Real.pi)) *
          quad (flrw4AnisoFrameTensor c x) (expFLRW4Frame c x *ᵥ u) (expFLRW4Frame c x *ᵥ u) := by
      unfold quad flrw4AnisoFrameSource
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hRic, hframe, hTquad]
    field_simp [hħ.ne', hG.ne', hπ.ne']
    ring
  have hNotGR : ∀ G' : ℝ,
      (expFLRW4 c, flrw4AnisoFrameSource c ħ G β) ∉ NonlinearGRSolutions univ G' := by
    intro G' hmem
    rcases hmem with ⟨hG', _, Λ, hE⟩
    have h0 := hE 0 (mem_univ 0)
    have h11 := congrFun (congrFun h0 1) 1
    have h22 := congrFun (congrFun h0 2) 2
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      expFLRW4, CurvedNullToTensor.ricciMatrix_expFLRW, CurvedNullToTensor.expFLRW,
      CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag,
      flrw4AnisoFrameSource, flrw4AnisoFrameTensor, coastingFluid4,
      CurvedNullToTensor.coastingFluid, Matrix.of_apply, Matrix.diagonal_apply,
      ↓reduceIte, Fin.isValue] at h11 h22
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have hv1 : (![c ^ 2, 0, -(c ^ 2), 0] : Fin 4 → ℝ) 1 = 0 := by simp
    have hv2 : (![c ^ 2, 0, -(c ^ 2), 0] : Fin 4 → ℝ) 2 = -(c ^ 2) := by simp
    simp only [h10, h20, ↓reduceIte, hv1, hv2] at h11 h22
    have hdiff : (8 * Real.pi * G') * (ħ * β / (2 * Real.pi) * c ^ 2) = 0 := by linarith
    have hne : (8 * Real.pi * G') * (ħ * β / (2 * Real.pi) * c ^ 2) ≠ 0 :=
      mul_ne_zero (by positivity)
        (mul_ne_zero (div_ne_zero (mul_ne_zero hħ.ne' hβ) (by positivity)) (pow_ne_zero 2 hc))
    exact hne hdiff
  exact ⟨hIn, hDiv, hNotGR⟩

private theorem noisyClausius_zero_eq_gr {ħ G : ℝ} (hħ : 0 < ħ) :
    NoisyClausiusSolutions univ ħ G 0 = NonlinearGRSolutions univ G := by
  rw [← nonlinear_chain_solutions_eq_gr_solutions (G := G) isPreconnected_univ hħ]
  ext ⟨g, T⟩
  simp only [NoisyClausiusSolutions, NonlinearChainSolutions, Set.mem_ofPred_eq,
    SatisfiesNonlinearChain]
  constructor
  · rintro ⟨hħ', hG, _, hadm, hN, hcons⟩
    refine ⟨hħ', hG, hadm, fun x hx k hk κ hκ H => ?_, hcons⟩
    obtain ⟨r, hr, hcl⟩ := hN x hx k hk κ hκ H
    have hr0 : r = 0 := by
      rw [zero_mul] at hr
      exact abs_nonpos_iff.mp hr
    rw [hr0] at hcl
    simpa only [Generator.ClausiusLeadingOrder, pointwiseModifiedEntropyChange,
      mul_zero, add_zero] using hcl
  · rintro ⟨hħ', hG, hadm, hC, hcons⟩
    refine ⟨hħ', hG, le_rfl, hadm, fun x hx k hk κ hκ H => ⟨0, by simp, ?_⟩, hcons⟩
    simpa only [Generator.ClausiusLeadingOrder, pointwiseModifiedEntropyChange,
      mul_zero, add_zero] using hC x hx k hk κ hκ H

private theorem flatNoiseStress_door4 {ħ G σ : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hσ : 0 < σ) :
    ((fun _ => eta), flatNoiseStress ħ σ) ∈ NoisyClausiusSolutions univ ħ G σ ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (fun _ => eta) (flatNoiseStress ħ σ) e x = 0) ∧
    (∀ G' : ℝ, ((fun _ => eta), flatNoiseStress ħ σ) ∉ NonlinearGRSolutions univ G') := by
  have hπ := Real.pi_pos
  have heta_sq : eta * eta = 1 := by
    rw [eta_eq_minkowskiMetric]
    exact minkowskiMetric_sq_eq_one
  have heta_metric : IsMetricOn (fun _ : Coordinates => eta) univ :=
    { isOpen := isOpen_univ
      smooth := fun _ _ => contDiffOn_const
      symm := fun _ _ => by simp [eta]
      det_ne_zero := fun _ _ => by
        have h := congrArg Matrix.det heta_sq
        rw [Matrix.det_mul, Matrix.det_one] at h
        exact left_ne_zero_of_mul_eq_one h }
  have hadm : AdmissibleSpacetime univ (fun _ => eta) (flatNoiseStress ħ σ) :=
    ⟨heta_metric,
      fun _ _ => ⟨1, by simp, by simp⟩,
      fun _ _ => contDiffOn_const,
      fun _ _ => by simp [flatNoiseStress]⟩
  have hchrist0 : ∀ a b c : Fin 4, ∀ x : Coordinates,
      christoffel (fun _ : Coordinates => eta) a b c x = 0 := fun a b c x => by
    simp [christoffel, pd_const]
  have hDiv : ∀ x : Coordinates, ∀ e : Fin 4,
      divergence (fun _ => eta) (flatNoiseStress ħ σ) e x = 0 := fun x e => by
    unfold divergence
    simp only [hchrist0, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    unfold raise flatNoiseStress
    exact pd_const _ d
  have hRic0 : ∀ x : Coordinates, ricciMatrix (fun _ => eta) x = 0 := fun x => by
    ext a b
    exact ricci_eta a b x
  have hIn : ((fun _ => eta), flatNoiseStress ħ σ) ∈ NoisyClausiusSolutions univ ħ G σ := by
    refine ⟨hħ, hG, hσ.le, hadm, fun x _ k hk κ hκ H => ?_, fun x _ e => hDiv x e⟩
    refine ⟨σ * (k ⬝ᵥ k), ?_, ?_⟩
    · have hnn : 0 ≤ k ⬝ᵥ k := by
        simp only [dotProduct, Fin.sum_univ_four]
        nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
      rw [abs_of_nonneg (mul_nonneg hσ.le hnn)]
    · refine (pointwiseModifiedClausius_localHorizon_iff H hħ hκ (1 / (4 * G * ħ))
        (σ * (k ⬝ᵥ k))).mpr ?_
      rw [hRic0 x]
      have hq0 : quad (0 : Matrix (Fin 4) (Fin 4) ℝ) k k = 0 := by simp [quad]
      rw [hq0, mul_zero, zero_add]
      have hnull : -(k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2 = 0 := by
        have := hk
        simp only [quad, eta, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal,
          Fin.isValue] at this
        have h0 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 0 = -1 := by simp
        have h1 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 1 = 1 := by simp
        have h2 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 := by simp
        have h3 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 := by simp
        rw [h0, h1, h2, h3] at this
        linarith
      have hTquad : quad (flatNoiseStress ħ σ x) k k =
          (ħ * σ / (4 * Real.pi)) * (3 * (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) := by
        unfold quad flatNoiseStress
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal, Fin.isValue]
        have h0 : (![3, 1, 1, 1] : Fin 4 → ℝ) 0 = 3 := by simp
        have h1 : (![3, 1, 1, 1] : Fin 4 → ℝ) 1 = 1 := by simp
        have h2 : (![3, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 := by simp
        have h3 : (![3, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 := by simp
        rw [h0, h1, h2, h3]
        ring
      have hdot : k ⬝ᵥ k = (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_four]
        ring
      have h3 : 3 * (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2 =
          2 * ((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) := by linarith
      rw [hTquad, h3, hdot]
      field_simp [hħ.ne', hπ.ne']
      ring
  have hNotGR : ∀ G' : ℝ,
      ((fun _ => eta), flatNoiseStress ħ σ) ∉ NonlinearGRSolutions univ G' := by
    intro G' hmem
    rcases hmem with ⟨hG', _, Λ, hE⟩
    have h0 := hE 0 (mem_univ 0)
    have hsc0 : scalarCurvature (fun _ => eta) 0 = 0 := by
      unfold scalarCurvature
      simp [ricci_eta]
    unfold einsteinEqAt at h0
    rw [hRic0 0, hsc0] at h0
    have h00 := congrFun (congrFun h0 0) 0
    have h11 := congrFun (congrFun h0 1) 1
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, zero_div, zero_mul, sub_zero, zero_add, eta, flatNoiseStress,
      Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h11
    have hsum : 8 * Real.pi * G' * (ħ * σ / (4 * Real.pi) * 4) = 0 := by linarith
    have hne : 8 * Real.pi * G' * (ħ * σ / (4 * Real.pi) * 4) ≠ 0 := by positivity
    exact hne hsum
  exact ⟨hIn, hDiv, hNotGR⟩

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
  obtain ⟨c, hcF, hcUniq⟩ :=
    lorentzInvariant_null_curvature_scalar_eq_const_ricci F hadd hscale hlorentz
  refine ⟨c, ⟨hcF, fun hc_eff => ?_⟩, fun c' hc' => hcUniq c' hc'.1⟩
  obtain ⟨hG_eff, hden, hGeff_eq, hset⟩ :=
    modifiedPointwiseSolutions_eq_gr_of_const_ricci hconn hħ hG hc_eff hcF
  exact ⟨hG_eff, hden, hGeff_eq, hset, fun _ O => congrArg (O '' ·) hset⟩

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
  dsimp only
  set G_eff : ℝ := 1 / (4 * ħ * (1 / (4 * G * ħ) + α))
  obtain ⟨hG_eff, hden, hGeff_eq, hset_α⟩ :=
    modifiedPointwiseSolutions_eq_gr_of_const_ricci (c := α)
      isPreconnected_univ hħ hG hα_eff (F := fun R k => α * ricciNull R k) (fun _ _ _ => rfl)
  have hGeff_ne : G_eff ≠ G := by
    intro heq
    dsimp only [G_eff] at heq
    rw [hGeff_eq] at heq
    have h1 : G = G * (1 + 4 * G * ħ * α) := (div_eq_iff hden.ne').mp heq
    have h2 : 4 * G * ħ * α = 0 := by
      have hG0 : G * (4 * G * ħ * α) = 0 := by linarith
      exact (mul_eq_zero.mp hG0).resolve_left hG.ne'
    have hne : 4 * G * ħ * α ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hG.ne') hħ.ne') hα
    exact hne h2
  have hset_zero :
      ModifiedPointwiseSolutions univ ħ G (fun _ _ => 0) = NonlinearGRSolutions univ G := by
    have h0eff : 0 < 1 / (4 * G * ħ) + (0 : ℝ) := by positivity
    obtain ⟨_, _, hG0_eq, hset0⟩ :=
      modifiedPointwiseSolutions_eq_gr_of_const_ricci (c := 0)
        isPreconnected_univ hħ hG h0eff (F := fun _ _ => 0) (fun _ _ _ => by ring)
    have hG0 : 1 / (4 * ħ * (1 / (4 * G * ħ) + 0)) = G := by
      rw [hG0_eq]; simp
    rwa [hG0] at hset0
  have hflrw_gr : (expFLRW4 c, coastingFluid4 c G_eff) ∈ NonlinearGRSolutions univ G_eff :=
    (witness_curved_flrw_in_chain_and_gr hc hħ hG_eff).2.1
  have hflrw_in_α : (expFLRW4 c, coastingFluid4 c G_eff) ∈
      ModifiedPointwiseSolutions univ ħ G (fun R k => α * ricciNull R k) := by
    rw [hset_α]
    exact hflrw_gr
  have hflrw_not_G : (expFLRW4 c, coastingFluid4 c G_eff) ∉ NonlinearGRSolutions univ G := by
    intro hmem
    have htf1 := congrFun (congrFun
      (traceFreeFieldResidual_eq_zero_of_gr hflrw_gr (mem_univ 0)) 0) 0
    have htf2 := congrFun (congrFun
      (traceFreeFieldResidual_eq_zero_of_gr hmem (mem_univ 0)) 0) 0
    simp only [traceFreeFieldResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at htf1 htf2
    have hric00 : ricciMatrix (expFLRW4 c) 0 0 0 -
        scalarCurvature (expFLRW4 c) 0 / 4 * expFLRW4 c 0 0 0 = 3 / 2 * c ^ 2 := by
      rw [expFLRW4, CurvedNullToTensor.ricciMatrix_expFLRW,
        CurvedNullToTensor.scalarCurvature_expFLRW]
      simp [CurvedNullToTensor.expFLRW, CurvedNullToTensor.minkowskiMat,
        CurvedNullToTensor.minkowskiDiag]
      ring
    have hS_ne : coastingFluid4 c G_eff 0 0 0 -
        metricTrace (expFLRW4 c) (coastingFluid4 c G_eff) 0 / 4 * expFLRW4 c 0 0 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero, hric00] at htf1
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc) htf1
    have hdiff : (8 * Real.pi * (G_eff - G)) *
        (coastingFluid4 c G_eff 0 0 0 -
          metricTrace (expFLRW4 c) (coastingFluid4 c G_eff) 0 / 4 * expFLRW4 c 0 0 0) = 0 := by
      linarith
    have h8 : (8 * Real.pi : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
    have hGdiff : G_eff - G = 0 := by
      have h1 := (mul_eq_zero.mp hdiff).resolve_right hS_ne
      exact (mul_eq_zero.mp h1).resolve_left h8
    exact hGeff_ne (sub_eq_zero.mp hGdiff)
  have hset_ne : ModifiedPointwiseSolutions univ ħ G (fun R k => α * ricciNull R k) ≠
      NonlinearGRSolutions univ G := fun heq => hflrw_not_G (heq ▸ hflrw_in_α)
  have hHC := higherCurvature_separates_from_gr hc hħ hG hα
  have hDoor2a := flrw4AnisoFrameSource_door2a hc hħ hG hβ
  have hNE := nonEquilibrium_separates_from_all_gr hc hħ hG hζ
  have hpos₂ : 0 < 1 + logAreaFractionalShift G ħ γ_log A₂ := by
    have hA₂ : 0 < A₂ := lt_trans hA₁ hA₁₂
    unfold logAreaFractionalShift at hpos₁ ⊢
    rcases lt_or_gt_of_ne hγ with hγneg | hγpos
    · have hMneg : 4 * γ_log * G * ħ < 0 := by
        have h4 : 0 < 4 * G * ħ := by positivity
        nlinarith
      have hinv : A₂⁻¹ < A₁⁻¹ := inv_strictAnti₀ hA₁ hA₁₂
      have hlt : 4 * γ_log * G * ħ / A₁ < 4 * γ_log * G * ħ / A₂ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_lt_mul_of_neg_left hinv hMneg
      linarith
    · have hfrac : 0 < 4 * γ_log * G * ħ / A₂ := by positivity
      linarith
  have hLog := logArea_separates_at_fixed_G_and_two_scales hc hħ hG hγ hA₁ hA₁₂ hpos₁ hpos₂
  have hVL := variable_lambda_separates_from_gr hc hħ hG hε
  have hVL_all := variable_lambda_separates_from_all_gr (c := c) hG hε
  have hVL_div : divergence (expFLRW4 c) (flrw4VariableLambdaSource c G ε) 0 0 ≠ 0 := by
    have hflux := hVL.2.1.2.2.2.2 0 (mem_univ 0) 0
    have hpd0 : pd 0 (fun y : Coordinates => y 0) 0 = 1 := by
      have h : HasFDerivAt (fun y : Coordinates => y 0)
          (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ) 0 :=
        (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
      rw [pd, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    rw [hpd0, mul_one] at hflux
    intro h0
    rw [h0, mul_zero] at hflux
    exact hε hflux.symm
  have hNoise0 := noisyClausius_zero_eq_gr (G := G) hħ
  have hDoor4 := flatNoiseStress_door4 hħ hG hσ
  exact ⟨hG_eff, hden, hGeff_eq, hGeff_ne, hset_zero, hset_α, hflrw_in_α, hflrw_not_G, hset_ne,
    hHC.1, hHC.2.1, hHC.2.2.1,
    hDoor2a.1, hDoor2a.2.1, hDoor2a.2.2,
    hNE.2.1, hNE.2.2.1, hNE.2.2.2.1,
    hLog.2.2.2.2.2.2.2.2.2.2.2.1, hLog.2.2.2.2.2.2.2.2.2.2.2.2,
    hVL.2.1, hVL_div, hVL_all,
    hNoise0, hDoor4.1, hDoor4.2.1, hDoor4.2.2⟩

assert_no_sorry pointwise_curvature_clausius_solutions_eq_gr_rescaled_G
assert_pure_kernel pointwise_curvature_clausius_solutions_eq_gr_rescaled_G
assert_statement_coupled pointwise_curvature_clausius_solutions_eq_gr_rescaled_G
  [PhysProof.NullCurvatureTensorRigidity.AlgCurvatureTensor4,
   PhysProof.NullCurvatureTensorRigidity.AlgCurvatureTensor4.add,
   PhysProof.LCQFT.IsFutureNull,
   PhysProof.RestrictedLorentzGroup,
   PhysProof.NullCurvatureTensorRigidity.lorentzActRiemann,
   PhysProof.lorentzAction,
   PhysProof.NullCurvatureTensorRigidity.ricciNull,
   ModifiedPointwiseSolutions,
   PhysProof.ChainObservationalEquivalence.NonlinearGRSolutions]

end PhysProof.ClausiusLocalCurvatureInvariance

assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.IsLorentzFrame
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.loweredRiemann
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.frameRiemannComponents
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.riemannAtPoint
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.pointwiseModifiedEntropyChange
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.ModifiedPointwiseClausius
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.SatisfiesModifiedPointwiseClausius
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.ModifiedPointwiseSolutions
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.FixedFramePointwiseClausius
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.FixedFramePointwiseSolutions
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.expFLRW4Frame
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.flrw4AnisoFrameTensor
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.flrw4AnisoFrameSource
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.NoisyClausiusOnHorizons
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.NoisyClausiusSolutions
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.flatNoiseStress

assert_no_sorry
  PhysProof.ClausiusLocalCurvatureInvariance.clausius_rescaled_G_witness_and_four_doors
assert_pure_kernel
  PhysProof.ClausiusLocalCurvatureInvariance.clausius_rescaled_G_witness_and_four_doors
assert_statement_coupled
  PhysProof.ClausiusLocalCurvatureInvariance.clausius_rescaled_G_witness_and_four_doors
  [PhysProof.ClausiusLocalCurvatureInvariance.ModifiedPointwiseSolutions,
   PhysProof.ChainObservationalEquivalence.NonlinearGRSolutions,
   PhysProof.NullCurvatureTensorRigidity.ricciNull,
   PhysProof.ChainObservationalEquivalence.expFLRW4,
   PhysProof.ChainObservationalEquivalence.coastingFluid4,
   PhysProof.ChainObservationalEquivalence.flrw4HigherCurvatureSource,
   PhysProof.ChainObservationalEquivalence.HigherCurvatureSolutions,
   PhysProof.ClausiusLocalCurvatureInvariance.flrw4AnisoFrameSource,
   PhysProof.ClausiusLocalCurvatureInvariance.FixedFramePointwiseSolutions,
   PhysProof.ClausiusLocalCurvatureInvariance.expFLRW4Frame,
   PhysProof.NullCurvatureTensorRigidity.frameComponentScalar,
   PhysProof.ChainObservationalEquivalence.flrw4ShearNonEquilibriumSource,
   PhysProof.ChainObservationalEquivalence.NonEquilibriumSolutions,
   PhysProof.ChainObservationalEquivalence.flrw4ShearDissipation,
   PhysProof.ChainObservationalEquivalence.LogAreaSolutions,
   PhysProof.ChainObservationalEquivalence.logAreaFractionalShift,
   PhysProof.ChainObservationalEquivalence.flrw4VariableLambdaSource,
   PhysProof.ChainObservationalEquivalence.VariableLambdaSolutions,
   PhysProof.CoordinateCurvature.divergence,
   PhysProof.ClausiusLocalCurvatureInvariance.NoisyClausiusSolutions,
   PhysProof.ClausiusLocalCurvatureInvariance.flatNoiseStress,
   PhysProof.EinsteinFromClausius.eta]
