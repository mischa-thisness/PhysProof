import PhysProof.Analysis.ODE.SmoothLocalFlow
import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Physics.Gravity.LightBeamHorizon

/-! Light Beams Exist for Every Smooth Metric — Through each point of a 4D chart, in each null direction, runs a beam of null geodesics with ∇K = 0 there. For div T = 0, field equation ⟺ heat = T dS to order ε² on one beam per direction. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.EinsteinFromClausius

open CoordinateCurvature ClausiusHorizon

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates} {x k : Coordinates}

theorem hasDerivAt_ray {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y u : F) :
    HasDerivAt (fun s : ℝ => y + s • u) u 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y

theorem eventually_ray_mem {O : Set Coordinates} (hO : IsOpen O) {y : Coordinates} (hy : y ∈ O)
    (u : Coordinates) : ∀ᶠ s : ℝ in 𝓝 0, y + s • u ∈ O :=
  (hasDerivAt_ray y u).continuousAt.eventually_mem (by simpa using hO.mem_nhds hy)

theorem fderiv_ray {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Coordinates → F}
    {y u : Coordinates} {w : F} (hf : DifferentiableAt ℝ f y)
    (h : HasDerivAt (fun s : ℝ => f (y + s • u)) w 0) : fderiv ℝ f y u = w := by
  have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • u) := by simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_ray y u)).unique h

theorem hasDerivAt_quad {G : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {G' : Matrix (Fin 4) (Fin 4) ℝ}
    {u v : ℝ → Coordinates} {u' v' : Coordinates} {t : ℝ}
    (hG : ∀ a b, HasDerivAt (fun s => G s a b) (G' a b) t)
    (hu : ∀ a, HasDerivAt (fun s => u s a) (u' a) t)
    (hv : ∀ a, HasDerivAt (fun s => v s a) (v' a) t) :
    HasDerivAt (fun s => quad (G s) (u s) (v s))
      (quad G' (u t) (v t) + quad (G t) u' (v t) + quad (G t) (u t) v') t := by
  simp only [quad_eq_sum]
  refine (HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun d _ =>
    ((hG b d).mul (hu b)).mul (hv d)).congr_deriv ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Pi.mul_apply]
  ring

theorem IsMetricOn.hasDerivAt_quad_parallel (hg : IsMetricOn g U) {p w : ℝ → Coordinates}
    {v : Coordinates} {t : ℝ} (hpU : p t ∈ U) (hp : HasDerivAt p v t)
    (hw : ∀ a, HasDerivAt (fun s => w s a)
      (-∑ b, ∑ c, christoffel g a b c (p t) * v b * w t c) t) :
    HasDerivAt (fun s => quad (g (p s)) (w s) (w s)) 0 t := by
  set A : Matrix (Fin 4) (Fin 4) ℝ := ∑ b, v b • conn g b (p t) with hA
  have hw' : ∀ a, -∑ b, ∑ c, christoffel g a b c (p t) * v b * w t c = (-(A *ᵥ w t)) a := by
    intro a
    simp only [hA, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, conn, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring)
  have hG : ∀ a b, HasDerivAt (fun s => g (p s) a b) ((g (p t) * A + Aᵀ * g (p t)) a b) t := by
    intro a b
    have hd := (differentiableAt_of_smoothOn hg.isOpen (hg.smooth a b) hpU).hasFDerivAt
    refine (hd.comp_hasDerivAt t hp).congr_deriv ?_
    rw [fderiv_eq_sum_pd]
    have hm : ∀ c, pd c (fun y => g y a b) (p t) =
        (g (p t) * conn g c (p t) + (conn g c (p t))ᵀ * g (p t)) a b := fun c =>
      congrFun (congrFun (hg.mpd_metric hpU c) a) b
    simp only [hm, hA, Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_add_distrib, ← smul_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
  refine (hasDerivAt_quad hG (fun a => (hw a).congr_deriv (hw' a))
    (fun a => (hw a).congr_deriv (hw' a))).congr_deriv ?_
  simp only [quad, Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec (w t) Aᵀ, Matrix.vecMul_transpose]
  ring

theorem contDiffOn_quad {M : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {u v : Coordinates → Coordinates}
    {V : Set Coordinates} (hM : Smooth V M) (hu : ∀ a, ContDiffOn ℝ ∞ (fun y => u y a) V)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) V) :
    ContDiffOn ℝ ∞ (fun y => quad (M y) (u y) (v y)) V := by
  simp only [quad_eq_sum]
  exact ContDiffOn.sum fun b _ => ContDiffOn.sum fun d _ => ((hM b d).mul (hu b)).mul (hv d)

theorem hasDerivAt_line {f : Coordinates → ℝ} {y : Coordinates} (hf : DifferentiableAt ℝ f y)
    (c : Fin 4) : HasDerivAt (fun s : ℝ => f (y + s • Pi.single c 1)) (pd c f y) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • (Pi.single c 1 : Coordinates)) := by
    simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_ray y _)

theorem quad_smul_add (B : Matrix (Fin 4) (Fin 4) ℝ) (hB : Bᵀ = B) (u m : Coordinates) (r : ℝ) :
    quad B (u + r • m) (u + r • m) = quad B u u + 2 * r * quad B u m + r ^ 2 * quad B m m := by
  have hs : quad B m u = quad B u m := (bilinForm B hB).symm m u
  have h1 : quad B (u + r • m) (u + r • m) =
      quad B u u + r * quad B u m + (r * quad B m u + r * (r * quad B m m)) := by
    simp [quad, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul]
    ring
  rw [h1, hs]
  ring

theorem null_root {q β α : ℝ} (hpos : 0 < β ^ 2 - α * q) (hden : β + √(β ^ 2 - α * q) ≠ 0) :
    q + 2 * (-q / (β + √(β ^ 2 - α * q))) * β + (-q / (β + √(β ^ 2 - α * q))) ^ 2 * α = 0 := by
  have hD := Real.sq_sqrt hpos.le
  set D := √(β ^ 2 - α * q)
  field_simp
  linear_combination q * hD

theorem exists_dual_vector (hg : IsMetricOn g U) (hx : x ∈ U) (hk0 : k ≠ 0) :
    ∃ m : Coordinates, quad (g x) k m = 1 := by
  have hkk : k ⬝ᵥ k ≠ 0 := fun h => hk0 (dotProduct_self_eq_zero.mp h)
  refine ⟨(k ⬝ᵥ k)⁻¹ • ((g x)⁻¹ *ᵥ k), ?_⟩
  rw [quad, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hg.mul_inv hx, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hkk]

def firstOrderParallel (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x k : Coordinates) :
    Coordinates → Coordinates :=
  fun y a => k a - ∑ c, (y c - x c) * ∑ b, christoffel g a c b x * k b

theorem contDiff_firstOrderParallel (a : Fin 4) :
    ContDiff ℝ ∞ (fun y => firstOrderParallel g x k y a) :=
  contDiff_const.sub (ContDiff.sum fun c _ =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).contDiff).sub
      contDiff_const).mul contDiff_const)

theorem firstOrderParallel_self : firstOrderParallel g x k x = k := by
  ext a
  simp [firstOrderParallel]

theorem pd_firstOrderParallel (a c : Fin 4) :
    pd c (fun y => firstOrderParallel g x k y a) x = -∑ b, christoffel g a c b x * k b := by
  have hl := hasDerivAt_line (f := fun y => firstOrderParallel g x k y a)
    ((contDiff_firstOrderParallel a).differentiable (by simp) x) c
  have he : (fun s : ℝ => firstOrderParallel g x k (x + s • Pi.single c 1) a) =
      fun s => k a - s * ∑ b, christoffel g a c b x * k b := by
    ext s
    simp [firstOrderParallel, Pi.single_apply]
  rw [he] at hl
  refine hl.unique ?_
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (∑ b, christoffel g a c b x * k b)).const_sub (k a)

theorem pd_quad_firstOrderParallel (hg : IsMetricOn g U) (hx : x ∈ U) (c : Fin 4) :
    pd c (fun y => quad (g y) (firstOrderParallel g x k y) (firstOrderParallel g x k y)) x = 0 := by
  have hq : ContDiffOn ℝ ∞
      (fun y => quad (g y) (firstOrderParallel g x k y) (firstOrderParallel g x k y)) U :=
    contDiffOn_quad hg.smooth (fun a => (contDiff_firstOrderParallel a).contDiffOn)
      fun a => (contDiff_firstOrderParallel a).contDiffOn
  refine (hasDerivAt_line (differentiableAt_of_smoothOn hg.isOpen hq hx) c).unique ?_
  have h0 : x + (0 : ℝ) • (Pi.single c 1 : Coordinates) = x := by simp
  refine IsMetricOn.hasDerivAt_quad_parallel hg
    (p := fun s : ℝ => x + s • (Pi.single c 1 : Coordinates))
    (w := fun s => firstOrderParallel g x k (x + s • Pi.single c 1)) (v := Pi.single c 1)
    (by rw [h0]; exact hx) (hasDerivAt_ray x _) fun a => ?_
  refine (hasDerivAt_line (f := fun y => firstOrderParallel g x k y a)
    ((contDiff_firstOrderParallel a).differentiable (by simp) x) c).congr_deriv ?_
  rw [pd_firstOrderParallel, h0, firstOrderParallel_self]
  simp [Pi.single_apply]

theorem exists_null_correction (hg : IsMetricOn g U) (hx : x ∈ U) {B : Coordinates → Coordinates}
    {m : Coordinates} (hB : ∀ a, ContDiff ℝ ∞ (fun y => B y a))
    (hq0 : quad (g x) (B x) (B x) = 0) (hβ0 : quad (g x) (B x) m = 1)
    (hqpd : ∀ c, pd c (fun y => quad (g y) (B y) (B y)) x = 0) :
    ∃ (V : Set Coordinates) (r : Coordinates → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContDiffOn ℝ ∞ r V ∧ r x = 0 ∧ (∀ c, pd c r x = 0) ∧
      ∀ y ∈ V, quad (g y) (B y + r y • m) (B y + r y • m) = 0 := by
  obtain ⟨q, hqdef⟩ : ∃ q : Coordinates → ℝ, q = fun y => quad (g y) (B y) (B y) := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : Coordinates → ℝ, β = fun y => quad (g y) (B y) m := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : Coordinates → ℝ, α = fun y => quad (g y) m m := ⟨_, rfl⟩
  have hq : ContDiffOn ℝ ∞ q U := hqdef ▸
    contDiffOn_quad hg.smooth (fun a => (hB a).contDiffOn) fun a => (hB a).contDiffOn
  have hβ : ContDiffOn ℝ ∞ β U := hβdef ▸
    contDiffOn_quad hg.smooth (fun a => (hB a).contDiffOn) fun _ => contDiffOn_const
  have hα : ContDiffOn ℝ ∞ α U := hαdef ▸
    contDiffOn_quad hg.smooth (fun _ => contDiffOn_const) fun _ => contDiffOn_const
  have hqx : q x = 0 := by rw [hqdef]; exact hq0
  have hβx : β x = 1 := by rw [hβdef]; exact hβ0
  have hqc : ∀ c, pd c q x = 0 := by rw [hqdef]; exact hqpd
  obtain ⟨R, hRdef⟩ : ∃ R : Coordinates → ℝ, R = fun y => β y ^ 2 - α y * q y := ⟨_, rfl⟩
  have hR : ContDiffOn ℝ ∞ R U := hRdef ▸ (hβ.pow 2).sub (hα.mul hq)
  have hRx : R x = 1 := by rw [hRdef]; simp [hqx, hβx]
  have hV₁ : IsOpen (U ∩ R ⁻¹' Ioi 0) :=
    hR.continuousOn.isOpen_inter_preimage hg.isOpen isOpen_Ioi
  obtain ⟨D, hDdef⟩ : ∃ D : Coordinates → ℝ, D = fun y => β y + √(R y) := ⟨_, rfl⟩
  have hD : ContDiffOn ℝ ∞ D (U ∩ R ⁻¹' Ioi 0) := hDdef ▸
    (hβ.mono inter_subset_left).add
      ((hR.mono inter_subset_left).sqrt fun y hy => ne_of_gt hy.2)
  have hDx : D x = 2 := by rw [hDdef]; simp only [hRx, hβx, Real.sqrt_one]; norm_num
  have hV : IsOpen (U ∩ R ⁻¹' Ioi 0 ∩ D ⁻¹' Ioi 0) :=
    hD.continuousOn.isOpen_inter_preimage hV₁ isOpen_Ioi
  have hx₁ : x ∈ U ∩ R ⁻¹' Ioi 0 := ⟨hx, show (0 : ℝ) < R x by rw [hRx]; exact one_pos⟩
  have hqd := differentiableAt_of_smoothOn hg.isOpen hq hx
  have hDi : DifferentiableAt ℝ (fun y => (D y)⁻¹) x :=
    (differentiableAt_of_smoothOn hV₁ hD hx₁).fun_inv (by rw [hDx]; norm_num)
  refine ⟨U ∩ R ⁻¹' Ioi 0 ∩ D ⁻¹' Ioi 0, fun y => -1 * q y * (D y)⁻¹, hV,
    ⟨hx₁, show (0 : ℝ) < D x by rw [hDx]; exact two_pos⟩, fun y hy => hy.1.1, ?_, by simp [hqx],
    fun c => ?_, fun y hy => ?_⟩
  · exact (contDiffOn_const.mul
      (hq.mono fun y (hy : y ∈ U ∩ R ⁻¹' Ioi 0 ∩ D ⁻¹' Ioi 0) => hy.1.1)).mul
      ((hD.mono inter_subset_left).inv fun y hy => ne_of_gt hy.2)
  · rw [pd_mul (hqd.const_mul (-1)) hDi, pd_const_mul _ hqd, hqc, hqx]
    ring
  · rw [quad_smul_add _ (hg.symm y hy.1.1)]
    have h1 : 0 < R y := hy.1.2
    have h2 : D y ≠ 0 := ne_of_gt hy.2
    have h3 : -1 * q y * (D y)⁻¹ = -q y / D y := by rw [div_eq_mul_inv]; ring
    have h := null_root (q := q y) (β := β y) (α := α y) (by rw [hRdef] at h1; exact h1)
      (by rw [hDdef, hRdef] at h2; exact h2)
    have hqy : quad (g y) (B y) (B y) = q y := by rw [hqdef]
    have hβy : quad (g y) (B y) m = β y := by rw [hβdef]
    have hαy : quad (g y) m m = α y := by rw [hαdef]
    have hDy : D y = β y + √(β y ^ 2 - α y * q y) := by rw [hDdef, hRdef]
    beta_reduce
    rw [hqy, hβy, hαy, h3, hDy]
    exact h

theorem exists_null_field (hg : IsMetricOn g U) (hx : x ∈ U) (hk : quad (g x) k k = 0)
    (hk0 : k ≠ 0) : ∃ (V : Set Coordinates) (N : Coordinates → Coordinates), IsOpen V ∧ x ∈ V ∧
      V ⊆ U ∧ (∀ a, ContDiffOn ℝ ∞ (fun y => N y a) V) ∧ N x = k ∧
      (∀ y ∈ V, quad (g y) (N y) (N y) = 0) ∧ ∀ a c, covDeriv g N a c x = 0 := by
  obtain ⟨m, hm⟩ := exists_dual_vector hg hx hk0
  obtain ⟨V, r, hV, hxV, hVU, hr, hrx, hrpd, hnull⟩ := exists_null_correction hg hx
    (B := firstOrderParallel g x k) (m := m) contDiff_firstOrderParallel
    (by rw [firstOrderParallel_self, hk]) (by rw [firstOrderParallel_self, hm])
    (pd_quad_firstOrderParallel hg hx)
  refine ⟨V, fun y => firstOrderParallel g x k y + r y • m, hV, hxV, hVU, fun a => ?_, ?_, hnull,
    fun a c => ?_⟩
  · exact (contDiff_firstOrderParallel a).contDiffOn.add (hr.mul contDiffOn_const)
  · simp only [firstOrderParallel_self, hrx, zero_smul, add_zero]
  · have hrd := differentiableAt_of_smoothOn hV hr hxV
    have h1 : pd c (fun y => (firstOrderParallel g x k y + r y • m) a) x =
        -∑ b, christoffel g a c b x * k b := by
      have he : (fun y => (firstOrderParallel g x k y + r y • m) a) =
          fun y => firstOrderParallel g x k y a + r y * m a := rfl
      rw [he, pd_add ((contDiff_firstOrderParallel a).differentiable (by simp) x)
        (hrd.mul_const _), pd_mul hrd (differentiableAt_const _), hrpd, hrx, pd_firstOrderParallel]
      ring
    rw [covDeriv, h1]
    simp only [firstOrderParallel_self, hrx, zero_smul, add_zero, neg_add_cancel]

def rayField (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (p : Coordinates × Coordinates) :
    Coordinates × Coordinates := (p.2, geodesicAcceleration g p.1 p.2)

theorem contDiffOn_rayField (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (rayField g) (U ×ˢ (univ : Set Coordinates)) := by
  have hv : ∀ a, ContDiffOn ℝ ∞ (fun p : Coordinates × Coordinates => p.2 a)
      (U ×ˢ (univ : Set Coordinates)) := fun a => contDiffOn_pi.mp contDiffOn_snd a
  refine contDiffOn_snd.prodMk (contDiffOn_pi.mpr fun a => ?_)
  exact (ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
    (((hg.smooth_christoffel a b c).comp contDiffOn_fst
      fun p (hp : p ∈ U ×ˢ (univ : Set Coordinates)) => hp.1).mul (hv b)).mul
      (hv c)).neg

theorem exists_ray_chart (hg : IsMetricOn g U) {V : Set Coordinates}
    {N : Coordinates → Coordinates} (hV : IsOpen V) (hxV : x ∈ V) (hVU : V ⊆ U)
    (hN : ∀ a, ContDiffOn ℝ ∞ (fun y => N y a) V)
    (hnull : ∀ y ∈ V, quad (g y) (N y) (N y) = 0) (i : Fin 4) :
    ∃ (O : Set Coordinates) (Ψ W : Coordinates → Coordinates), IsOpen O ∧ x ∈ O ∧
      ContDiffOn ℝ ∞ Ψ O ∧ ContDiffOn ℝ ∞ W O ∧ MapsTo Ψ O U ∧
      (∀ z ∈ O, HasDerivAt (fun s : ℝ => Ψ (z + s • Pi.single i 1)) (W z) 0) ∧
      (∀ z ∈ O, HasDerivAt (fun s : ℝ => W (z + s • Pi.single i 1))
        (geodesicAcceleration g (Ψ z) (W z)) 0) ∧
      (∀ z ∈ O, z i = x i → Ψ z = z ∧ W z = N z) ∧
      ∀ z ∈ O, quad (g (Ψ z)) (W z) (W z) = 0 := by
  obtain ⟨ε, hε, V', Φ, hV', hxV', hVU', hΦ, hΦ0, hΦU, hode⟩ :=
    SmoothFlow.exists_smooth_local_flow (hg.isOpen.prod isOpen_univ) (rayField g)
      (contDiffOn_rayField hg) (x₀ := (x, N x)) ⟨hVU hxV, mem_univ _⟩
  let P : Coordinates → Coordinates := fun z => z - (z i - x i) • Pi.single i 1
  have hP : ContDiff ℝ ∞ P :=
    contDiff_id.sub ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff).sub
      contDiff_const).smul contDiff_const)
  have hPi : ∀ z, z i = x i → P z = z := fun z hz => by simp [P, hz]
  have hPs : ∀ z (s : ℝ), P (z + s • Pi.single i 1) = P z := fun z s => by
    ext a
    simp [P]
    ring
  have hNv : ContDiffOn ℝ ∞ N V := contDiffOn_pi.mpr hN
  have hO₁ : IsOpen (P ⁻¹' V) := hV.preimage hP.continuous
  have hQ : ContDiffOn ℝ ∞ (fun z => (P z, N (P z))) (P ⁻¹' V) :=
    hP.contDiffOn.prodMk (hNv.comp hP.contDiffOn fun z hz => hz)
  have hO₂ : IsOpen (P ⁻¹' V ∩ (fun z => (P z, N (P z))) ⁻¹' V') :=
    hQ.continuousOn.isOpen_inter_preimage hO₁ hV'
  have hτ : ContDiff ℝ ∞ (fun z : Coordinates => z i - x i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff).sub contDiff_const
  let O := P ⁻¹' V ∩ (fun z => (P z, N (P z))) ⁻¹' V' ∩
    (fun z : Coordinates => z i - x i) ⁻¹' Ioo (-ε) ε
  have hO : IsOpen O := hO₂.inter (isOpen_Ioo.preimage hτ.continuous)
  let S : Coordinates → Coordinates × Coordinates := fun z => Φ ((P z, N (P z)), z i - x i)
  have hS : ContDiffOn ℝ ∞ S O :=
    hΦ.comp ((hQ.mono fun z (hz : z ∈ O) => hz.1.1).prodMk hτ.contDiffOn) fun z hz => ⟨hz.1.2, hz.2⟩
  have hSd : ∀ z ∈ O, HasDerivAt (fun s : ℝ => S (z + s • Pi.single i 1)) (rayField g (S z)) 0 := by
    intro z hz
    have he : (fun s : ℝ => S (z + s • Pi.single i 1)) =
        fun s => Φ ((P z, N (P z)), (z i - x i) + s) := by
      ext1 s
      have hi : (z + s • (Pi.single i 1 : Coordinates)) i - x i = (z i - x i) + s := by
        simp
        ring
      simp only [S, hPs, hi]
    rw [he]
    refine HasDerivAt.comp_const_add (f := fun t => Φ ((P z, N (P z)), t)) (z i - x i) 0 ?_
    rw [add_zero]
    exact hode _ hz.1.2 _ hz.2
  have hS0 : ∀ z ∈ O, z i = x i → S z = (z, N z) := by
    intro z hz hzi
    have h := hΦ0 _ hz.1.2
    simp only [S, hPi z hzi, hzi, sub_self]
    rw [← hPi z hzi]
    simpa only [hPi z hzi] using h
  have hxO : x ∈ O := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_preimage, hPi x rfl]; exact hxV
    · rw [mem_preimage, hPi x rfl]; exact hxV'
    · rw [mem_preimage, sub_self]; constructor <;> linarith
  refine ⟨O, fun z => (S z).1, fun z => (S z).2, hO, hxO, hS.fst, hS.snd,
    fun z hz => (hΦU (x := ((P z, N (P z)), z i - x i)) ⟨hz.1.2, hz.2⟩).1,
    fun z hz => (hSd z hz).fst, fun z hz => (hSd z hz).snd, fun z hz hzi => ?_, fun z hz => ?_⟩
  · simp only [hS0 z hz hzi, and_self]
  · let y := (P z, N (P z))
    have hd : ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s => quad (g (Φ (y, s)).1) (Φ (y, s)).2 (Φ (y, s)).2) 0 t := by
      intro t ht
      have ho := hode y hz.1.2 t ht
      exact IsMetricOn.hasDerivAt_quad_parallel hg (p := fun s => (Φ (y, s)).1)
        (w := fun s => (Φ (y, s)).2) (hΦU (x := (y, t)) ⟨hz.1.2, ht⟩).1 ho.fst
        fun a => hasDerivAt_pi.mp ho.snd a
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hz.2 (show (0 : ℝ) ∈ Ioo (-ε) ε by constructor <;> linarith)
    refine hc.trans ?_
    have h0 : Φ (y, 0) = (P z, N (P z)) := hΦ0 y hz.1.2
    simp only [h0]
    exact hnull _ hz.1.1

theorem isInvertible_of_ray_chart {L : Coordinates →L[ℝ] Coordinates} {i : Fin 4} (hki : k i ≠ 0)
    (hLi : L (Pi.single i 1) = k) (hLu : ∀ u : Coordinates, u i = 0 → L u = u) :
    L.IsInvertible := by
  have hinj : Function.Injective (L : Coordinates →ₗ[ℝ] Coordinates) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hv' : L v = 0 := hv
    have hu : (v - v i • (Pi.single i 1 : Coordinates)) i = 0 := by simp
    have h1 : L v = v - v i • (Pi.single i 1 : Coordinates) + v i • k := by
      conv_lhs => rw [← sub_add_cancel v (v i • (Pi.single i 1 : Coordinates))]
      rw [map_add, map_smul, hLi, hLu _ hu]
    rw [hv'] at h1
    have h2 : v i = 0 := by
      have h3 := congrFun h1 i
      simpa [hki] using h3
    rw [h2] at h1
    simpa using h1.symm
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext v; simp⟩

theorem exists_lightBeam_of_ne_zero (hg : IsMetricOn g U) (hx : x ∈ U) (hk : quad (g x) k k = 0)
    (hk0 : k ≠ 0) : ∃ b : LightBeam g U x k, ∀ a c, covDeriv g b.field a c x = 0 := by
  obtain ⟨V, N, hV, hxV, hVU, hN, hNx, hnull, hcov⟩ := exists_null_field hg hx hk hk0
  obtain ⟨i, hki⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.mp hk0
  obtain ⟨O, Ψ, W, hO, hxO, hΨ, hW, hΨU, hΨd, hWd, hslice, hWnull⟩ :=
    exists_ray_chart hg hV hxV hVU hN hnull i
  have hΨx : Ψ x = x := (hslice x hxO rfl).1
  have hWx : W x = k := (hslice x hxO rfl).2.trans hNx
  have hΨat : ∀ z ∈ O, ContDiffAt ℝ ∞ Ψ z := fun z hz => hΨ.contDiffAt (hO.mem_nhds hz)
  have hΨD : ∀ z ∈ O, DifferentiableAt ℝ Ψ z := fun z hz => (hΨat z hz).differentiableAt (by simp)
  have hLi : fderiv ℝ Ψ x (Pi.single i 1) = k := fderiv_ray (hΨD x hxO) (hWx ▸ hΨd x hxO)
  have hLu : ∀ u : Coordinates, u i = 0 → fderiv ℝ Ψ x u = u := by
    intro u hu
    refine fderiv_ray (hΨD x hxO) ((hasDerivAt_ray x u).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_ray_mem hO hxO u] with s hs
    exact (hslice _ hs (by simp [hu])).1
  have hinv := isInvertible_of_ray_chart hki hLi hLu
  obtain ⟨L', hL'⟩ := hinv
  have hΨ' : HasFDerivAt Ψ (L' : Coordinates →L[ℝ] Coordinates) x := by
    rw [hL']; exact (hΨD x hxO).hasFDerivAt
  let e := (hΨat x hxO).toOpenPartialHomeomorph Ψ hΨ' (by simp)
  have he : ∀ z, e z = Ψ z := fun _ => rfl
  have hxe : x ∈ e.source := (hΨat x hxO).mem_toOpenPartialHomeomorph_source hΨ' (by simp)
  have hcont : ContinuousAt (fderiv ℝ Ψ) x :=
    ((hΨat x hxO).fderiv_right (m := 0) (by simp)).continuousAt
  have hinvev : ∀ᶠ z in 𝓝 x, (fderiv ℝ Ψ z).IsInvertible :=
    hcont.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨L', hL'⟩)
  obtain ⟨O', hO'sub, hO', hxO'⟩ : ∃ O' ⊆ {z | z ∈ O ∧ z ∈ e.source ∧
      (fderiv ℝ Ψ z).IsInvertible}, IsOpen O' ∧ x ∈ O' := mem_nhds_iff.mp
    ((hO.eventually_mem hxO).and ((e.open_source.eventually_mem hxe).and hinvev))
  have hOO : ∀ z ∈ O', z ∈ O := fun z hz => (hO'sub hz).1
  have hOe : O' ⊆ e.source := fun z hz => (hO'sub hz).2.1
  have hsymm : ∀ z ∈ O', e.symm (Ψ z) = z := fun z hz => e.left_inv (hOe hz)
  have hK : ∀ z ∈ O', ∀ a, ContDiffAt ℝ ∞ (fun y => W (e.symm y) a) (Ψ z) := by
    intro z hz a
    obtain ⟨M, hM⟩ := (hO'sub hz).2.2
    have hs : ContDiffAt ℝ ∞ e.symm (Ψ z) := by
      refine e.contDiffAt_symm (f₀' := M) (e.map_source (hOe hz)) ?_ ?_
      · rw [hsymm z hz, hM]
        exact (hΨD z (hOO z hz)).hasFDerivAt
      · rw [hsymm z hz]
        exact hΨat z (hOO z hz)
    have hWa : ContDiffAt ℝ ∞ (fun y => W y a) (e.symm (Ψ z)) := by
      rw [hsymm z hz]
      exact contDiffAt_pi.mp (hW.contDiffAt (hO.mem_nhds (hOO z hz))) a
    exact hWa.comp (Ψ z) hs
  have hdom : IsOpen (Ψ '' O') := e.isOpen_image_of_subset_source hO' hOe
  have hgeo : IsGeodesicField g (fun y => W (e.symm y)) (Ψ '' O') := by
    rintro _ ⟨z, hz, rfl⟩ a
    have hKd := ((hK z hz a).differentiableAt (by simp)).hasFDerivAt
    have hz0 : Ψ (z + (0 : ℝ) • Pi.single i 1) = Ψ z := by simp
    have h1 : HasDerivAt (fun s : ℝ => W (e.symm (Ψ (z + s • Pi.single i 1))) a)
        (fderiv ℝ (fun y => W (e.symm y) a) (Ψ z) (W z)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun y => W (e.symm y) a)
        (f := fun s : ℝ => Ψ (z + s • Pi.single i 1)) (0 : ℝ)
        (by rw [hz0]; exact hKd) (hΨd z (hOO z hz))
    have h2 : HasDerivAt (fun s : ℝ => W (e.symm (Ψ (z + s • Pi.single i 1))) a)
        (geodesicAcceleration g (Ψ z) (W z) a) 0 := by
      refine (hasDerivAt_pi.mp (hWd z (hOO z hz)) a).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ray_mem hO' hz (Pi.single i 1)] with s hs
      rw [hsymm _ hs]
    have h3 := h1.unique h2
    rw [fderiv_eq_sum_pd] at h3
    simp only [covDeriv, hsymm z hz, mul_add, Finset.sum_add_distrib, h3, geodesicAcceleration,
      Finset.mul_sum]
    rw [neg_add_eq_zero]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hKx : W (e.symm x) = k := by
    have h := hsymm x hxO'
    rw [hΨx] at h
    rw [h, hWx]
  have hxd : x ∈ Ψ '' O' := ⟨x, hxO', hΨx⟩
  have hcovx : ∀ a c, covDeriv g (fun y => W (e.symm y)) a c x = 0 := by
    have hne : ∀ a c, c ≠ i → covDeriv g (fun y => W (e.symm y)) a c x = 0 := by
      intro a c hc
      have hKa := hK x hxO' a
      rw [hΨx] at hKa
      have h1 := hasDerivAt_line (f := fun y => W (e.symm y) a) (hKa.differentiableAt (by simp)) c
      have h2 := hasDerivAt_line (f := fun y => N y a)
        (differentiableAt_of_smoothOn hV (hN a) hxV) c
      have h3 : (fun s : ℝ => W (e.symm (x + s • Pi.single c 1)) a) =ᶠ[𝓝 0]
          fun s => N (x + s • Pi.single c 1) a := by
        filter_upwards [eventually_ray_mem hO' hxO' (Pi.single c 1)] with s hs
        have hsl := hslice _ (hOO _ hs) (by simp [hc.symm])
        have hy := hsymm _ hs
        rw [hsl.1] at hy
        rw [hy, hsl.2]
      have h4 : pd c (fun y => W (e.symm y) a) x = pd c (fun y => N y a) x :=
        h1.unique (h2.congr_of_eventuallyEq h3)
      have h5 := hcov a c
      rw [covDeriv, hNx] at h5
      rw [covDeriv, h4, hKx]
      exact h5
    intro a c
    by_cases hc : c = i
    · subst hc
      have h := hgeo x hxd a
      rw [Finset.sum_eq_single c (fun b _ hb => by rw [hne a b hb, mul_zero])
        (fun h => absurd (Finset.mem_univ c) h)] at h
      exact (mul_eq_zero.mp h).resolve_left (by beta_reduce; rw [hKx]; exact hki)
    · exact hne a c hc
  exact ⟨{
    domain := Ψ '' O'
    field := fun y => W (e.symm y)
    isOpen := hdom
    subset := by rintro _ ⟨z, hz, rfl⟩; exact hΨU (hOO z hz)
    mem := hxd
    smooth := by rintro a _ ⟨z, hz, rfl⟩; exact (hK z hz a).contDiffWithinAt
    null := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [hsymm z hz]
      exact hWnull z (hOO z hz)
    geodesic := hgeo
    direction := hKx
    expansion_zero := by simp only [fieldExpansion, hcovx, Finset.sum_const_zero]
    gradient_zero := by
      simp only [gradientTraceSq, hcovx, mul_zero, Finset.sum_const_zero] }, hcovx⟩

theorem exists_lightBeam (hg : IsMetricOn g U) (hx : x ∈ U) (hk : quad (g x) k k = 0) :
    ∃ b : LightBeam g U x k, ∀ a c, covDeriv g b.field a c x = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hc : ∀ a b y, covDeriv g (fun _ => 0) a b y = 0 := fun a b y => by
      simp [covDeriv, pd_const]
    exact ⟨{
      domain := U
      field := fun _ => 0
      isOpen := hg.isOpen
      subset := subset_rfl
      mem := hx
      smooth := fun _ => contDiffOn_const
      null := fun y _ => by simp [quad]
      geodesic := fun y _ a => by simp [hc]
      direction := rfl
      expansion_zero := by simp [fieldExpansion, hc]
      gradient_zero := by simp [gradientTraceSq, hc] }, fun a b => hc a b x⟩
  · exact exists_lightBeam_of_ne_zero hg hx hk hk0

theorem einstein_equation_iff_clausius_on_light_beams (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T)
    (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0)
    {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    (∃ Λ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (8 * Real.pi * G) • T x) ↔ ClausiusOnLightBeams g T U ħ (1 / (4 * G * ħ)) := by
  refine ⟨fun ⟨Λ, hE⟩ x hx k hk => ?_, fun hC =>
    einstein_equation_of_clausius_on_light_beams hg hconn hsig hT hTsymm hcons hħ hG hC⟩
  obtain ⟨b, -⟩ := exists_lightBeam hg hx hk
  obtain ⟨h⟩ := b.exists_horizon hg
  exact ⟨1, one_pos, b, h,
    clausius_on_light_beam_of_einstein_equation hg hT hħ hG one_pos (hE x hx) b h⟩

end PhysProof.EinsteinFromClausius

assert_no_sorry PhysProof.EinsteinFromClausius.exists_lightBeam
assert_pure_kernel PhysProof.EinsteinFromClausius.exists_lightBeam
assert_no_sorry PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_light_beams
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_light_beams
