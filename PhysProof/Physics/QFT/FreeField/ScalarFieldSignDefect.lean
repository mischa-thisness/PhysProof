import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Free Scalar Sign Defect — Kernel record: the pre- free-scalar axioms were jointly inconsistent; a Fourier sign. -/

noncomputable section

namespace PhysProof.FreeScalarSignDefect

open MeasureTheory Filter Topology

abbrev timeShift (t : ℝ) : PoincareCover := ((Pi.single 0 t : MinkowskiSpace), (1 : SL2C))

section L2

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

theorem L2_norm_sq_eq_integral (v : Lp ℂ 2 μ) (G : α → ℂ) (hv : (v : α → ℂ) =ᵐ[μ] G) :
    ‖v‖ ^ 2 = ∫ a, ‖G a‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  refine (congrArg _ (integral_congr_ae (g := fun a => ((‖G a‖ ^ 2 : ℝ) : ℂ)) ?_)).trans ?_
  · filter_upwards [hv] with a ha
    rw [ha, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  · rw [integral_complex_ofReal]; rfl

theorem memLp_two_integrable_sq {F : α → ℂ} (hF : MemLp F 2 μ) :
    Integrable (fun a => ‖F a‖ ^ 2) μ := by
  have := hF.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [Real.rpow_two] using this

end L2

variable (m : ℝ) (hm : 0 < m)

def schwartzLp (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Lp ℂ 2 (massShellMeasure m hm) :=
  (G.memLp 2 (by norm_num) (massShellMeasure m hm)).toLp G

def schwartzL2 (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) : OneParticleSpace m hm :=
  schwartzLp m hm G

def rMul (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  σ * (2 * Real.pi) * onShellEnergy m hm p

theorem rMul_tg (σ : ℝ) : Function.HasTemperateGrowth (rMul m hm σ) :=
  (Function.HasTemperateGrowth.const (σ * (2 * Real.pi))).mul
    (onShellEnergy_hasTemperateGrowth m hm)

theorem memLp_K (σ : ℝ) (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    MemLp (fun p => (rMul m hm σ p : ℂ) * G p) 2 (massShellMeasure m hm) := by
  set g := SchwartzMap.smulLeftCLM ℂ (rMul m hm σ) G
  have hg : (⇑g : EuclideanSpace ℝ (Fin 3) → ℂ) = fun p => (rMul m hm σ p : ℂ) * G p := by
    funext p
    rw [SchwartzMap.smulLeftCLM_apply_apply (rMul_tg m hm σ)]
    rfl
  rw [← hg]
  exact g.memLp 2 (by norm_num) (massShellMeasure m hm)

def Qm (σ t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((t : ℂ) * Complex.I)⁻¹ *
    (Complex.exp (Complex.I * ((σ * (2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ)) - 1)
    - (rMul m hm σ p : ℂ)

theorem Qm_continuous (σ t : ℝ) : Continuous (Qm m hm σ t) := by
  have hω := (onShellEnergy_contDiff m hm).continuous
  unfold Qm rMul
  fun_prop

theorem Qm_bound (σ t : ℝ) (ht : t ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖Qm m hm σ t p‖ ≤ 2 * ‖(rMul m hm σ p : ℂ)‖ := by
  set w := onShellEnergy m hm p with hw
  set e := Complex.exp (Complex.I * ((σ * (2 * Real.pi * t * w) : ℝ) : ℂ)) with he
  have h1 : ‖e - 1‖ ≤ ‖(σ * (2 * Real.pi * t * w) : ℝ)‖ :=
    Real.norm_exp_I_mul_ofReal_sub_one_le
  have h2 : ‖((t : ℂ) * Complex.I)⁻¹‖ = |t|⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have ht' : 0 < |t| := abs_pos.mpr ht
  have h3 : ‖((t : ℂ) * Complex.I)⁻¹ * (e - 1)‖ ≤ ‖(rMul m hm σ p : ℂ)‖ := by
    rw [norm_mul, h2, Complex.norm_real, Real.norm_eq_abs, rMul, ← hw]
    calc |t|⁻¹ * ‖e - 1‖ ≤ |t|⁻¹ * ‖(σ * (2 * Real.pi * t * w) : ℝ)‖ := by gcongr
      _ = |σ * (2 * Real.pi) * w| := by
        rw [Real.norm_eq_abs,
          show σ * (2 * Real.pi * t * w) = t * (σ * (2 * Real.pi) * w) by ring,
          abs_mul, ← mul_assoc, inv_mul_cancel₀ ht'.ne', one_mul]
  have hQ : Qm m hm σ t p = ((t : ℂ) * Complex.I)⁻¹ * (e - 1) - (rMul m hm σ p : ℂ) := rfl
  rw [hQ]
  calc ‖((t : ℂ) * Complex.I)⁻¹ * (e - 1) - (rMul m hm σ p : ℂ)‖
      ≤ ‖((t : ℂ) * Complex.I)⁻¹ * (e - 1)‖ + ‖(rMul m hm σ p : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖(rMul m hm σ p : ℂ)‖ := by linarith

theorem Qm_tendsto (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun t => Qm m hm σ t p) (𝓝[≠] 0) (𝓝 0) := by
  set w := onShellEnergy m hm p
  set g : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((σ * (2 * Real.pi * t * w) : ℝ) : ℂ))
  have hlin : HasDerivAt (fun t : ℝ => (σ * (2 * Real.pi * t * w) : ℝ))
      (σ * (2 * Real.pi * w)) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul (2 * Real.pi)).mul_const w).const_mul σ
    simpa using this
  have hg : HasDerivAt g (Complex.exp (Complex.I * ((σ * (2 * Real.pi * 0 * w) : ℝ) : ℂ)) *
      (Complex.I * ((σ * (2 * Real.pi * w) : ℝ) : ℂ))) 0 :=
    ((hlin.ofReal_comp).const_mul Complex.I).cexp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg
  have hg0 : g 0 = 1 := by simp [g]
  have hlim := hslope.const_mul (-Complex.I)
  have heq : ∀ t : ℝ, (-Complex.I) * slope g 0 t =
      ((t : ℂ) * Complex.I)⁻¹ * (g t - 1) := by
    intro t
    rw [slope_def_module, hg0, sub_zero]
    change -Complex.I * (((t⁻¹ : ℝ) : ℂ) * (g t - 1)) = _
    rw [mul_inv_rev, Complex.inv_I]
    push_cast
    ring
  have hval : (-Complex.I) * (Complex.exp (Complex.I * ((σ * (2 * Real.pi * 0 * w) : ℝ) : ℂ)) *
      (Complex.I * ((σ * (2 * Real.pi * w) : ℝ) : ℂ))) = (rMul m hm σ p : ℂ) := by
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [rMul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hval] at hlim
  have hlim2 := hlim.sub_const (rMul m hm σ p : ℂ)
  rw [sub_self] at hlim2
  refine hlim2.congr (fun t => ?_)
  rw [heq]
  rfl

theorem Qm_sq_bound (σ t : ℝ) (ht : t ≠ 0) (F : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖‖Qm m hm σ t p * F p‖ ^ 2‖ ≤ 4 * ‖(rMul m hm σ p : ℂ) * F p‖ ^ 2 := by
  have hb2 : ‖Qm m hm σ t p‖ ^ 2 ≤ (2 * ‖(rMul m hm σ p : ℂ)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Qm_bound m hm σ t ht p) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖Qm m hm σ t p‖ ^ 2 * ‖F p‖ ^ 2
      ≤ (2 * ‖(rMul m hm σ p : ℂ)‖) ^ 2 * ‖F p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hb2 (by positivity)
    _ = 4 * (‖(rMul m hm σ p : ℂ)‖ ^ 2 * ‖F p‖ ^ 2) := by ring

theorem Qm_sq_tendsto (σ : ℝ) (F : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun t => ‖Qm m hm σ t p * F p‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have := (((Qm_tendsto m hm σ p).mul_const (F p)).norm).pow 2
  rw [zero_mul, norm_zero, zero_pow two_ne_zero] at this
  exact this

theorem integral_Qm_tendsto (σ : ℝ) (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Tendsto (fun t : ℝ => ∫ p, ‖Qm m hm σ t p * G p‖ ^ 2 ∂(massShellMeasure m hm))
      (𝓝[≠] 0) (𝓝 0) := by
  have key : Tendsto (fun t : ℝ => ∫ p, ‖Qm m hm σ t p * G p‖ ^ 2 ∂(massShellMeasure m hm))
      (𝓝[≠] 0) (𝓝 (∫ _p, (0:ℝ) ∂(massShellMeasure m hm))) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun p => 4 * ‖(rMul m hm σ p : ℂ) * G p‖ ^ 2)
      (Eventually.of_forall (fun t =>
        ((Qm_continuous m hm σ t).aestronglyMeasurable.mul
          G.continuous.aestronglyMeasurable).norm.pow 2))
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Eventually.of_forall (fun p => Qm_sq_bound m hm σ t ht _ p))
      ((memLp_two_integrable_sq (memLp_K m hm σ G)).const_mul 4)
      (Eventually.of_forall (fun p => Qm_sq_tendsto m hm σ _ p))
  rw [integral_zero] at key
  exact key

theorem L2_quot_tendsto (σ : ℝ)
    (RS : SchwartzSpace4 → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (hshift : ∀ (t : ℝ) (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)),
      RS (poincareActTestFn (timeShift t) f) p =
        Complex.exp (Complex.I * ((σ * (2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ)) *
          RS f p)
    (f : SchwartzSpace4) :
    Tendsto (fun t : ℝ =>
      ‖((t : ℂ) * Complex.I)⁻¹ •
          (schwartzLp m hm (RS (poincareActTestFn (timeShift t) f)) - schwartzLp m hm (RS f)) -
        (memLp_K m hm σ (RS f)).toLp _‖) (𝓝[≠] 0) (𝓝 0) := by
  set F := RS f
  have hae : ∀ t : ℝ,
      (⇑(((t : ℂ) * Complex.I)⁻¹ •
          (schwartzLp m hm (RS (poincareActTestFn (timeShift t) f)) - schwartzLp m hm F) -
        (memLp_K m hm σ F).toLp _) : EuclideanSpace ℝ (Fin 3) → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => Qm m hm σ t p * F p := by
    intro t
    have e1 := MemLp.coeFn_toLp
      ((RS (poincareActTestFn (timeShift t) f)).memLp 2 (by norm_num) (massShellMeasure m hm))
    have e2 := MemLp.coeFn_toLp (F.memLp 2 (by norm_num) (massShellMeasure m hm))
    have e3 := MemLp.coeFn_toLp (memLp_K m hm σ F)
    filter_upwards [Lp.coeFn_sub (((t : ℂ) * Complex.I)⁻¹ •
          (schwartzLp m hm (RS (poincareActTestFn (timeShift t) f)) - schwartzLp m hm F))
        ((memLp_K m hm σ F).toLp _),
      Lp.coeFn_smul (((t : ℂ) * Complex.I)⁻¹)
          (schwartzLp m hm (RS (poincareActTestFn (timeShift t) f)) - schwartzLp m hm F),
      Lp.coeFn_sub (schwartzLp m hm (RS (poincareActTestFn (timeShift t) f)))
        (schwartzLp m hm F),
      e1, e2, e3] with p h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply]
    unfold schwartzLp at *
    rw [h4, h5, h6, hshift, smul_eq_mul]
    simp only [Qm]
    ring
  have hsq : ∀ t : ℝ, ‖((t : ℂ) * Complex.I)⁻¹ •
          (schwartzLp m hm (RS (poincareActTestFn (timeShift t) f)) - schwartzLp m hm F) -
        (memLp_K m hm σ F).toLp _‖ =
      Real.sqrt (∫ p, ‖Qm m hm σ t p * F p‖ ^ 2 ∂(massShellMeasure m hm)) := by
    intro t
    rw [← L2_norm_sq_eq_integral _ _ (hae t), Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hsq]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (integral_Qm_tendsto m hm σ F)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt

theorem inner_K_ae (σ : ℝ) (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    (fun p => @inner ℂ ℂ _
      (((memLp_K m hm σ G).toLp _ : Lp ℂ 2 (massShellMeasure m hm)) p)
      ((schwartzLp m hm G : Lp ℂ 2 (massShellMeasure m hm)) p)) =ᵐ[massShellMeasure m hm]
      fun p => (((rMul m hm σ p) * ‖G p‖ ^ 2 : ℝ) : ℂ) := by
  have e2 : (⇑(schwartzLp m hm G) : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[massShellMeasure m hm] G := MemLp.coeFn_toLp (G.memLp 2 (by norm_num) (massShellMeasure m hm))
  have e1 := MemLp.coeFn_toLp (memLp_K m hm σ G)
  filter_upwards [e1, e2] with p h1 h2
  rw [h1, h2, RCLike.inner_apply']
  simp only [map_mul, Complex.conj_ofReal]
  rw [mul_assoc, Complex.conj_mul']
  push_cast
  ring

theorem integrable_rMul_sq (σ : ℝ) (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Integrable (fun p => rMul m hm σ p * ‖G p‖ ^ 2) (massShellMeasure m hm) := by
  have := ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ((memLp_K m hm σ G).toLp _)
    (schwartzLp m hm G)).congr (inner_K_ae m hm σ G)).re
  refine this.congr (Eventually.of_forall fun p => ?_)
  exact RCLike.ofReal_re (K := ℂ) _

theorem re_inner_K_eq (σ : ℝ) (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    (@inner ℂ (Lp ℂ 2 (massShellMeasure m hm)) _ ((memLp_K m hm σ G).toLp _)
      (schwartzLp m hm G)).re = ∫ p, rMul m hm σ p * ‖G p‖ ^ 2 ∂(massShellMeasure m hm) := by
  rw [MeasureTheory.L2.inner_def]
  refine (congrArg Complex.re (integral_congr_ae (inner_K_ae m hm σ G))).trans ?_
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem two_pi_m_norm_sq_le (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    2 * Real.pi * m * ‖schwartzLp m hm G‖ ^ 2 ≤
      ∫ p, rMul m hm 1 p * ‖G p‖ ^ 2 ∂(massShellMeasure m hm) := by
  have e2 : (⇑(schwartzLp m hm G) : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[massShellMeasure m hm] G := MemLp.coeFn_toLp (G.memLp 2 (by norm_num) (massShellMeasure m hm))
  rw [L2_norm_sq_eq_integral _ _ e2, ← integral_const_mul]
  refine integral_mono ((memLp_two_integrable_sq (G.memLp 2 (by norm_num) _)).const_mul _)
    (integrable_rMul_sq m hm 1 G) (fun p => ?_)
  have hω := onShellEnergy_ge_mass m hm p
  have : 2 * Real.pi * m ≤ rMul m hm 1 p := by
    unfold rMul; nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem integral_rMul_sq (σ : ℝ) (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    ∫ p, rMul m hm σ p * ‖G p‖ ^ 2 ∂(massShellMeasure m hm) =
      σ * ∫ p, rMul m hm 1 p * ‖G p‖ ^ 2 ∂(massShellMeasure m hm) := by
  rw [← integral_const_mul]
  congr 1 with p
  unfold rMul
  ring

theorem re_inner_K_le_of_nonpos (σ : ℝ) (hσ : σ ≤ 0)
    (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    (@inner ℂ (Lp ℂ 2 (massShellMeasure m hm)) _ ((memLp_K m hm σ G).toLp _)
      (schwartzLp m hm G)).re ≤ σ * (2 * Real.pi * m * ‖schwartzLp m hm G‖ ^ 2) := by
  rw [re_inner_K_eq, integral_rMul_sq]
  exact mul_le_mul_of_nonpos_left (two_pi_m_norm_sq_le m hm G) hσ

theorem re_inner_K_ge_of_nonneg (σ : ℝ) (hσ : 0 ≤ σ)
    (G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    σ * (2 * Real.pi * m * ‖schwartzLp m hm G‖ ^ 2) ≤
      (@inner ℂ (Lp ℂ 2 (massShellMeasure m hm)) _ ((memLp_K m hm σ G).toLp _)
        (schwartzLp m hm G)).re := by
  rw [re_inner_K_eq, integral_rMul_sq]
  exact mul_le_mul_of_nonneg_left (two_pi_m_norm_sq_le m hm G) hσ

section Fock

open BoseFockSpace

variable {h : Type} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

def oneP (a : h) : BoseFockSpace h := creation h a (vacuum h)

theorem vacuum_succ_zero (k : ℕ) : (vacuum h).1 (k + 1) = 0 := by
  simp only [vacuum]
  exact lp.single_apply_ne 2 0 _ (by omega : k + 1 ≠ 0)

theorem oneP_succ_succ (b : h) (k : ℕ) : (oneP b).1 (k + 2) = 0 :=
  creation_vacuum_component h b (k + 2)

theorem inner_oneP (a b : h) :
    @inner ℂ (BoseFockSpace h) _ (oneP a) (oneP b) = @inner ℂ h _ a b := by
  have hΦ : Memℓp (fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h a k ((vacuum h).1 k)) 2 := by
    apply (memℓp_zero ?_).of_exponent_ge (by positivity)
    apply (Set.finite_singleton 1).subset
    intro k hk
    simp only [Set.mem_setOf_eq, Ne] at hk
    rcases k with _ | _ | k
    · exact absurd rfl hk
    · rfl
    · exact absurd (by
        change creationH h a (k + 1) ((vacuum h).1 (k + 1)) = 0
        rw [vacuum_succ_zero]; exact map_zero _) hk
  have hΨ : Memℓp (fun n => annihilationH h a n ((oneP b).1 (n + 1))) 2 := by
    apply (memℓp_zero ?_).of_exponent_ge (by positivity)
    apply (Set.finite_singleton 0).subset
    intro k hk
    simp only [Set.mem_setOf_eq, Ne] at hk
    rcases k with _ | k
    · rfl
    · exact absurd (by rw [oneP_succ_succ]; exact map_zero _) hk
  have hadj := creation_adjoint h a (vacuum h) (oneP b) hΦ hΨ
  have hccr := ccr_vacuum h a b
  rw [vacuum_annihilation, creation_zero, sub_zero] at hccr
  have hvv : @inner ℂ (BoseFockSpace h) _ (vacuum h) (vacuum h) = 1 :=
    vacuum_inner_self (h := h)
  calc @inner ℂ (BoseFockSpace h) _ (oneP a) (oneP b)
      = @inner ℂ (BoseFockSpace h) _ (vacuum h) (annihilation h a (oneP b)) := hadj
    _ = @inner ℂ (BoseFockSpace h) _ (vacuum h) ((@inner ℂ h _ a b) • vacuum h) := by
        rw [← hccr]; rfl
    _ = @inner ℂ h _ a b :=
      (inner_smul_right (𝕜 := ℂ) _ _ _).trans
        ((congrArg (fun z : ℂ => inner ℂ a b * z) hvv).trans (mul_one _))

theorem norm_oneP_quot (c : ℂ) (a b k : h) :
    ‖c • (oneP a - oneP b) - oneP k‖ = ‖c • (a - b) - k‖ := by
  have hX : @inner ℂ (BoseFockSpace h) _ (c • (oneP a - oneP b) - oneP k)
      (c • (oneP a - oneP b) - oneP k) =
      @inner ℂ h _ (c • (a - b) - k) (c • (a - b) - k) := by
    have hexpand {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (x y z : E) :
        inner ℂ (c • (x - y) - z) (c • (x - y) - z) =
          (starRingEnd ℂ) c *
              (c * (inner ℂ x x - inner ℂ x y) - c * (inner ℂ y x - inner ℂ y y)) -
            (starRingEnd ℂ) c * (inner ℂ x z - inner ℂ y z) -
            (c * (inner ℂ z x - inner ℂ z y) - inner ℂ z z) := by
      simp only [inner_sub_left (𝕜 := ℂ), inner_sub_right (𝕜 := ℂ),
        inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ)]
    have hF := hexpand (oneP a) (oneP b) (oneP k)
    simp only [inner_oneP] at hF
    exact hF.trans (hexpand a b k).symm
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).trans
    ((congrArg (fun z : ℂ => Real.sqrt z.re) hX).trans
      (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm)

end Fock

theorem stone_oneParticle (σ : ℝ)
    (RS : SchwartzSpace4 → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (hshift : ∀ (t : ℝ) (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)),
      RS (poincareActTestFn (timeShift t) f) p =
        Complex.exp (Complex.I * ((σ * (2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ)) *
          RS f p)
    (U : PoincareCover → (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
    (P : Fin 4 → UnboundedOperator (ScalarFockSpace m hm))
    (htrans0 : ∃ (G : StronglyContUnitaryGroup (ScalarFockSpace m hm)),
        (∀ t : ℝ, (G.U t).toClm = U ((Pi.single 0 t : MinkowskiSpace), 1)) ∧
        G.generator.IsExtensionOf (P 0) ∧ (P 0).IsExtensionOf G.generator)
    (f : SchwartzSpace4)
    (hU : ∀ t : ℝ, U (timeShift t) (oneP (schwartzL2 m hm (RS f))) =
        oneP (schwartzL2 m hm (RS (poincareActTestFn (timeShift t) f)))) :
    ∃ hψ : oneP (schwartzL2 m hm (RS f)) ∈ (P 0).domain,
      (P 0).toFun ⟨_, hψ⟩ =
        oneP ((memLp_K m hm σ (RS f)).toLp _ : OneParticleSpace m hm) := by
  obtain ⟨G, hGU, _hGext, hPext⟩ := htrans0
  set kL : OneParticleSpace m hm := (memLp_K m hm σ (RS f)).toLp _ with hkL
  set ψ : ScalarFockSpace m hm := oneP (schwartzL2 m hm (RS f)) with hψ
  have hUψ : ∀ t : ℝ, (G.U t).toClm ψ =
      oneP (schwartzL2 m hm (RS (poincareActTestFn (timeShift t) f))) := by
    intro t
    rw [hGU t]
    exact hU t
  have hlim : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm ψ - ψ))
      (𝓝[≠] 0) (𝓝 (oneP kL)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine (L2_quot_tendsto m hm σ RS hshift f).congr (fun t => ?_)
    rw [hUψ t]
    exact (norm_oneP_quot _ _ _ _).symm
  have hψdom : ψ ∈ G.generator.domain := ⟨oneP kL, hlim⟩
  have hgenval : G.generator.toFun ⟨ψ, hψdom⟩ = oneP kL :=
    tendsto_nhds_unique hψdom.choose_spec hlim
  obtain ⟨⟨ψ', hψ'⟩, hpair⟩ := hPext ⟨⟨ψ, hψdom⟩, rfl⟩
  have hx : ψ' = ψ := congrArg Prod.fst hpair
  subst hx
  exact ⟨hψ', (congrArg Prod.snd hpair).trans hgenval⟩

section SpecSide

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem re_offDiag_id_nonneg (E : BorelPVM H)
    (hE : E.proj (Set.Iio 0) measurableSet_Iio = OrthogonalProjection.zero) (x : H) :
    0 ≤ (BorelPVM.offDiagIntegralB E (fun t => (t : ℂ)) x x).re := by
  have hμ : ∀ v : H, E.scalarPVMMeasureB v (Set.Iio 0) = 0 := by
    intro v
    rw [BorelPVM.scalarPVMMeasureB_apply E v _ measurableSet_Iio, hE]
    simp [OrthogonalProjection.zero]
  have hnn : ∀ v : H, 0 ≤ ∫ t, t ∂(E.scalarPVMMeasureB v) := by
    intro v
    apply integral_nonneg_of_ae
    have := measure_eq_zero_iff_ae_notMem.mp (hμ v)
    filter_upwards [this] with t ht
    simpa using ht
  have h0 : E.scalarPVMMeasureB 0 = 0 := by
    refine Measure.ext (fun S hS => ?_)
    rw [BorelPVM.scalarPVMMeasureB_apply E 0 S hS]
    simp
  unfold BorelPVM.offDiagIntegralB
  rw [sub_self, h0, integral_zero_measure, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal]
  have ha := hnn (x + x)
  rw [Complex.div_ofNat_re]
  simp only [sub_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
    Complex.I_re, mul_zero, Complex.sub_im, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
    add_zero]
  positivity

end SpecSide

def fwdShellFn (f : SchwartzSpace4) : EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun p => FourierTransform.fourier (toComplexSchwartz f) (massShellEmbed m hm p)

def fwdShellSchwartz (f : SchwartzSpace4) : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
  SchwartzMap.compCLM ℂ (massShellEmbed_hasTemperateGrowth m hm)
    (massShellEmbed_polynomialBound m hm) (FourierTransform.fourier (toComplexSchwartz f))

theorem fwdShellSchwartz_apply (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)) :
    fwdShellSchwartz m hm f p = fwdShellFn m hm f p := by
  simp [fwdShellSchwartz, fwdShellFn, SchwartzMap.compCLM_apply]

theorem fwdShellFn_memLp (f : SchwartzSpace4) :
    MemLp (fwdShellFn m hm f) 2 (massShellMeasure m hm) := by
  have heq : ⇑(fwdShellSchwartz m hm f) = fwdShellFn m hm f :=
    funext (fwdShellSchwartz_apply m hm f)
  rw [← heq]
  exact (fwdShellSchwartz m hm f).memLp 2 (by norm_num) (massShellMeasure m hm)

def fwdShellL2 (f : SchwartzSpace4) : OneParticleSpace m hm :=
  (fwdShellFn_memLp m hm f).toLp (fwdShellFn m hm f)

def fwdSegalFieldFn (f : SchwartzSpace4) : ScalarFockSpace m hm → ScalarFockSpace m hm :=
  fun Ψ =>
    BoseFockSpace.annihilation (OneParticleSpace m hm) (fwdShellL2 m hm f) Ψ +
    BoseFockSpace.creation (OneParticleSpace m hm) (fwdShellL2 m hm f) Ψ

theorem fwdShellL2_eq_schwartzL2 (f : SchwartzSpace4) :
    fwdShellL2 m hm f = schwartzL2 m hm (fwdShellSchwartz m hm f) :=
  MemLp.toLp_congr (fwdShellFn_memLp m hm f)
    ((fwdShellSchwartz m hm f).memLp 2 (by norm_num) (massShellMeasure m hm))
    (Eventually.of_forall fun p => (fwdShellSchwartz_apply m hm f p).symm)

theorem fwdSegalFieldFn_vacuum (f : SchwartzSpace4) :
    fwdSegalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
      oneP (fwdShellL2 m hm f) := by
  unfold fwdSegalFieldFn oneP
  rw [BoseFockSpace.vacuum_annihilation, zero_add]

theorem fwdShellFn_timeShift (t : ℝ) (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)) :
    fwdShellFn m hm (poincareActTestFn (timeShift t) f) p =
      Complex.exp (Complex.I * ((-(2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ)) *
        fwdShellFn m hm f p := by
  set a' : EuclideanSpace ℝ (Fin 4) := -((WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single 0 t))
  have hfun : (⇑(toComplexSchwartz (poincareActTestFn (timeShift t) f)) :
      EuclideanSpace ℝ (Fin 4) → ℂ) = (⇑(toComplexSchwartz f)) ∘ fun v => v + a' := by
    funext x
    change (Complex.ofRealCLM ∘ ⇑(poincareActTestFn (timeShift t) f)) x =
      (Complex.ofRealCLM ∘ ⇑f) (x + a')
    simp only [Function.comp_apply, poincareActTestFn_timeTranslation_apply]
    rfl
  unfold fwdShellFn
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hfun]
  have hshift := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 4)))
    (innerₗ (EuclideanSpace ℝ (Fin 4))) (⇑(toComplexSchwartz f)) a'
  change VectorFourier.fourierIntegral _ _ _ _ _ = _
  rw [hshift]
  simp only [innerₗ_apply_apply]
  rw [inner_timeTranslation_massShellEmbed, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul]
  congr 2
  push_cast
  ring

theorem fwdShellSchwartz_timeShift (t : ℝ) (f : SchwartzSpace4)
    (p : EuclideanSpace ℝ (Fin 3)) :
    fwdShellSchwartz m hm (poincareActTestFn (timeShift t) f) p =
      Complex.exp (Complex.I * (((-1) * (2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ)) *
        fwdShellSchwartz m hm f p := by
  rw [fwdShellSchwartz_apply, fwdShellSchwartz_apply, fwdShellFn_timeShift, neg_one_mul]

theorem exists_complexSchwartz_ne_zero_at (x₀ : EuclideanSpace ℝ (Fin 4)) :
    ∃ h : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ, h x₀ ≠ 0 := by
  obtain ⟨g, _, hg_compact, hg_smooth, _, hg_one⟩ :=
    exists_contDiff_tsupport_subset (s := Set.univ) (x := x₀) (n := ⊤) (by exact Filter.univ_mem)
  refine ⟨(hg_compact.toSchwartzMap hg_smooth).postcompCLM Complex.ofRealCLM, ?_⟩
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  change ¬(Complex.ofReal (g x₀) = 0); rw [hg_one]
  exact Complex.ofReal_ne_zero.mpr one_ne_zero

theorem fwdShellL2_ne_zero_of_fn_ne_zero (f : SchwartzSpace4) (p₀ : EuclideanSpace ℝ (Fin 3))
    (hp₀ : fwdShellFn m hm f p₀ ≠ 0) : fwdShellL2 m hm f ≠ 0 := by
  intro heq
  apply hp₀
  have hcont : Continuous (fwdShellFn m hm f) :=
    (FourierTransform.fourier (toComplexSchwartz f)).continuous.comp
      (massShellEmbed_continuous m hm)
  have hae : fwdShellFn m hm f =ᵐ[massShellMeasure m hm] 0 := by
    have h1 := MemLp.coeFn_toLp (fwdShellFn_memLp m hm f)
    have h2 : (fwdShellL2 m hm f : Lp ℂ 2 (massShellMeasure m hm)) = 0 := heq
    change (MemLp.toLp _ _) = 0 at h2
    rw [h2] at h1
    exact h1.symm.trans (Lp.coeFn_zero _ _ _)
  exact congr_fun
    ((Continuous.ae_eq_iff_eq (massShellMeasure m hm) hcont continuous_const).mp hae) p₀

theorem fwdShellL2_nonzero : ∃ f : SchwartzSpace4, fwdShellL2 m hm f ≠ 0 := by
  obtain ⟨h, hh⟩ := exists_complexSchwartz_ne_zero_at (massShellEmbed m hm 0)
  set g := FourierTransform.fourierInv h
  set g_re : SchwartzSpace4 := SchwartzMap.postcompCLM Complex.reCLM g
  set g_im : SchwartzSpace4 := SchwartzMap.postcompCLM Complex.imCLM g
  set a := toComplexSchwartz g_re
  set b := toComplexSchwartz g_im
  have hdecomp : g = a + Complex.I • b := by
    change g = g_re.postcompCLM Complex.ofRealCLM + Complex.I • g_im.postcompCLM Complex.ofRealCLM
    ext x
    simp only [SchwartzMap.add_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      SchwartzMap.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im (g x)).symm
  have hFg : FourierTransform.fourier a + Complex.I • FourierTransform.fourier b = h := by
    have h1 : FourierTransform.fourier g = h := FourierTransform.fourier_fourierInv_eq h
    have h2 : FourierTransform.fourier g =
        FourierTransform.fourier a + Complex.I • FourierTransform.fourier b := by
      conv_lhs => rw [hdecomp]
      rw [FourierTransform.fourier_add, FourierTransform.fourier_smul]
    rw [← h1, h2]
  have heval : (FourierTransform.fourier a) (massShellEmbed m hm 0) +
      Complex.I * (FourierTransform.fourier b) (massShellEmbed m hm 0) =
      h (massShellEmbed m hm 0) := by
    have := congr_fun (congr_arg SchwartzMap.toFun hFg) (massShellEmbed m hm 0)
    change (FourierTransform.fourier a) (massShellEmbed m hm 0) +
      Complex.I • (FourierTransform.fourier b) (massShellEmbed m hm 0) =
      h (massShellEmbed m hm 0) at this
    simpa only [smul_eq_mul] using this
  by_cases hre : (FourierTransform.fourier a) (massShellEmbed m hm 0) = 0
  · have him : (FourierTransform.fourier b) (massShellEmbed m hm 0) ≠ 0 := fun h0 =>
      hh (by rw [← heval, hre, h0, mul_zero, zero_add])
    exact ⟨g_im, fwdShellL2_ne_zero_of_fn_ne_zero m hm g_im 0 him⟩
  · exact ⟨g_re, fwdShellL2_ne_zero_of_fn_ne_zero m hm g_re 0 hre⟩

theorem pre_s919_free_scalar_axioms_inconsistent
    (U : PoincareCover → (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
    (P : Fin 4 → UnboundedOperator (ScalarFockSpace m hm))
    (hsa : ∀ μ, (P μ).IsSelfAdjoint)
    (JS : JointSpectralMeasureB P hsa)
    (hvac : ∀ g : PoincareCover,
      U g (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
        BoseFockSpace.vacuum (OneParticleSpace m hm))
    (hcov : ∀ (g : PoincareCover) (_α : Unit) (f : SchwartzSpace4) (x : ScalarFockSpace m hm),
      x ∈ scalarFPDomain m hm →
      U g (fwdSegalFieldFn m hm f x) =
        ∑ _β : Unit, (1 : ℂ) • fwdSegalFieldFn m hm (poincareActTestFn g f) (U g x))
    (htrans : ∀ (μ : Fin 4), ∃ (G : StronglyContUnitaryGroup (ScalarFockSpace m hm)),
        (∀ t : ℝ, (G.U t).toClm = U ((Pi.single μ t : MinkowskiSpace), 1)) ∧
        G.generator.IsExtensionOf (P μ) ∧ (P μ).IsExtensionOf G.generator)
    (hspec : ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      JS.pvm.proj S hS = OrthogonalProjection.zero) : False := by
  obtain ⟨f, hf⟩ := fwdShellL2_nonzero m hm
  have hU : ∀ t : ℝ, U (timeShift t) (oneP (schwartzL2 m hm (fwdShellSchwartz m hm f))) =
      oneP (schwartzL2 m hm (fwdShellSchwartz m hm (poincareActTestFn (timeShift t) f))) := by
    intro t
    have hc := hcov (timeShift t) () f (BoseFockSpace.vacuum (OneParticleSpace m hm))
      (BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm))
    rw [hvac] at hc
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hc
    rw [fwdSegalFieldFn_vacuum, fwdSegalFieldFn_vacuum] at hc
    rw [← fwdShellL2_eq_schwartzL2, ← fwdShellL2_eq_schwartzL2]
    exact hc
  obtain ⟨hψ, hv⟩ := stone_oneParticle m hm (-1) (fwdShellSchwartz m hm)
    (fwdShellSchwartz_timeShift m hm) U P (htrans 0) f hU
  set ψ := oneP (schwartzL2 m hm (fwdShellSchwartz m hm f))
  have htie := (JS.represents 0).2 ⟨ψ, hψ⟩ ⟨ψ, hψ⟩
  have hSC : (JS.pvm.marginalPVMB 0).proj (Set.Iio 0) measurableSet_Iio =
      OrthogonalProjection.zero := by
    refine hspec ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Set.Iio 0)
      (measurableSet_Iio.preimage (measurable_pi_apply 0)) ?_
    intro p hp hV
    exact absurd hV.1 (not_le.mpr hp)
  have hnn := re_offDiag_id_nonneg _ hSC ψ
  rw [← htie, hv] at hnn
  have hin : @inner ℂ (ScalarFockSpace m hm) _
      (oneP ((memLp_K m hm (-1) (fwdShellSchwartz m hm f)).toLp _ : OneParticleSpace m hm)) ψ =
      @inner ℂ (OneParticleSpace m hm) _
        ((memLp_K m hm (-1) (fwdShellSchwartz m hm f)).toLp _ : OneParticleSpace m hm)
        (schwartzL2 m hm (fwdShellSchwartz m hm f)) :=
    inner_oneP _ _
  have hle := re_inner_K_le_of_nonpos m hm (-1) (by norm_num) (fwdShellSchwartz m hm f)
  have hne : schwartzLp m hm (fwdShellSchwartz m hm f) ≠ 0 := by
    intro h0
    apply hf
    rw [fwdShellL2_eq_schwartzL2]
    exact h0
  have hpos : 0 < 2 * Real.pi * m * ‖schwartzLp m hm (fwdShellSchwartz m hm f)‖ ^ 2 := by
    have := norm_pos_iff.mpr hne
    positivity
  have hnn' : 0 ≤ (@inner ℂ (Lp ℂ 2 (massShellMeasure m hm)) _
      ((memLp_K m hm (-1) (fwdShellSchwartz m hm f)).toLp _)
      (schwartzLp m hm (fwdShellSchwartz m hm f))).re := by
    have h2 : 0 ≤ (@inner ℂ (ScalarFockSpace m hm) _
        (oneP ((memLp_K m hm (-1) (fwdShellSchwartz m hm f)).toLp _ : OneParticleSpace m hm))
        ψ).re := hnn
    rw [hin] at h2
    exact h2
  linarith

theorem massShellRestriction_eq_schwartzL2 (f : SchwartzSpace4) :
    massShellRestriction m hm f = schwartzL2 m hm (massShellRestrictionSchwartz m hm f) :=
  MemLp.toLp_congr (massShellRestrictionFn_memLp m hm f)
    ((massShellRestrictionSchwartz m hm f).memLp 2 (by norm_num) (massShellMeasure m hm))
    (Eventually.of_forall fun p => (massShellRestrictionSchwartz_eq m hm f p).symm)

theorem massShellRestrictionSchwartz_timeShift (t : ℝ) (f : SchwartzSpace4)
    (p : EuclideanSpace ℝ (Fin 3)) :
    massShellRestrictionSchwartz m hm (poincareActTestFn (timeShift t) f) p =
      Complex.exp (Complex.I * ((1 * (2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ)) *
        massShellRestrictionSchwartz m hm f p := by
  rw [massShellRestrictionSchwartz_eq, massShellRestrictionSchwartz_eq,
    massShellRestrictionFn_timeTranslation, one_mul]

theorem massShellRestrictionFn_not_forwardPhase :
    ¬ ∀ (t : ℝ) (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)),
      massShellRestrictionFn m hm (poincareActTestFn (timeShift t) f) p =
        Complex.exp (Complex.I * ((-(2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ)) *
          massShellRestrictionFn m hm f p := by
  intro hfwd
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  obtain ⟨p, hp⟩ : ∃ p, massShellRestrictionFn m hm f p ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    refine (Lp.eq_zero_iff_ae_eq_zero
      (f := (massShellRestriction m hm f : Lp ℂ 2 (massShellMeasure m hm)))).mpr ?_
    filter_upwards [MemLp.coeFn_toLp (massShellRestrictionFn_memLp m hm f)] with q hq
    exact hq.trans (hall q)
  set w := onShellEnergy m hm p
  have hw : 0 < w := onShellEnergy_pos m hm p
  set t : ℝ := 1 / (4 * w)
  have hx : 2 * Real.pi * t * w = Real.pi / 2 := by
    simp only [t]
    field_simp
    ring
  have h := (massShellRestrictionFn_timeTranslation m hm t f p).symm.trans (hfwd t f p)
  rw [hx] at h
  have e1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have e2 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring]
    exact Complex.exp_neg_pi_div_two_mul_I
  rw [e1, e2] at h
  have h2 : (2 * Complex.I) * massShellRestrictionFn m hm f p = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · exact hp h3

theorem fwdShellFn_eq_conj (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)) :
    fwdShellFn m hm f p = (starRingEnd ℂ) (massShellRestrictionFn m hm f p) := by
  unfold fwdShellFn massShellRestrictionFn
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq',
    Real.fourierInv_eq']
  refine Eq.trans ?_ (integral_conj (𝕜 := ℂ))
  congr 1 with v
  have hv : (toComplexSchwartz f) v = ((f v : ℝ) : ℂ) := rfl
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, hv, Complex.conj_ofReal]
  congr 2
  simp only [Complex.conj_I]
  push_cast
  ring

theorem repaired_oneParticle_energy_ge
    (U : PoincareCover → (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
    (P : Fin 4 → UnboundedOperator (ScalarFockSpace m hm))
    (hvac : ∀ g : PoincareCover,
      U g (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
        BoseFockSpace.vacuum (OneParticleSpace m hm))
    (hcov : ∀ (g : PoincareCover) (_α : Unit) (f : SchwartzSpace4) (x : ScalarFockSpace m hm),
      x ∈ scalarFPDomain m hm →
      U g (segalFieldFn m hm f x) =
        ∑ _β : Unit, (1 : ℂ) • segalFieldFn m hm (poincareActTestFn g f) (U g x))
    (htrans0 : ∃ (G : StronglyContUnitaryGroup (ScalarFockSpace m hm)),
        (∀ t : ℝ, (G.U t).toClm = U ((Pi.single 0 t : MinkowskiSpace), 1)) ∧
        G.generator.IsExtensionOf (P 0) ∧ (P 0).IsExtensionOf G.generator)
    (f : SchwartzSpace4) :
    ∃ hψ : oneP (massShellRestriction m hm f) ∈ (P 0).domain,
      2 * Real.pi * m * ‖massShellRestriction m hm f‖ ^ 2 ≤
        (@inner ℂ (ScalarFockSpace m hm) _ ((P 0).toFun ⟨_, hψ⟩)
          (oneP (massShellRestriction m hm f))).re := by
  have hU : ∀ t : ℝ,
      U (timeShift t) (oneP (schwartzL2 m hm (massShellRestrictionSchwartz m hm f))) =
      oneP (schwartzL2 m hm
        (massShellRestrictionSchwartz m hm (poincareActTestFn (timeShift t) f))) := by
    intro t
    have hc := hcov (timeShift t) () f (BoseFockSpace.vacuum (OneParticleSpace m hm))
      (BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm))
    rw [hvac] at hc
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hc
    rw [segalFieldFn_vacuum, segalFieldFn_vacuum] at hc
    rw [← massShellRestriction_eq_schwartzL2, ← massShellRestriction_eq_schwartzL2]
    exact hc
  obtain ⟨hψ, hv⟩ := stone_oneParticle m hm 1 (massShellRestrictionSchwartz m hm)
    (massShellRestrictionSchwartz_timeShift m hm) U P htrans0 f hU
  have hge := re_inner_K_ge_of_nonneg m hm 1 zero_le_one (massShellRestrictionSchwartz m hm f)
  rw [one_mul] at hge
  rw [massShellRestriction_eq_schwartzL2]
  refine ⟨hψ, ?_⟩
  have hin : @inner ℂ (ScalarFockSpace m hm) _
      (oneP ((memLp_K m hm 1 (massShellRestrictionSchwartz m hm f)).toLp _ :
        OneParticleSpace m hm)) (oneP (schwartzL2 m hm (massShellRestrictionSchwartz m hm f))) =
      @inner ℂ (OneParticleSpace m hm) _
        ((memLp_K m hm 1 (massShellRestrictionSchwartz m hm f)).toLp _ : OneParticleSpace m hm)
        (schwartzL2 m hm (massShellRestrictionSchwartz m hm f)) :=
    inner_oneP _ _
  rw [hv]
  exact hge.trans_eq (congrArg Complex.re hin).symm

theorem repaired_oneParticle_energy_pos
    (U : PoincareCover → (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
    (P : Fin 4 → UnboundedOperator (ScalarFockSpace m hm))
    (hvac : ∀ g : PoincareCover,
      U g (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
        BoseFockSpace.vacuum (OneParticleSpace m hm))
    (hcov : ∀ (g : PoincareCover) (_α : Unit) (f : SchwartzSpace4) (x : ScalarFockSpace m hm),
      x ∈ scalarFPDomain m hm →
      U g (segalFieldFn m hm f x) =
        ∑ _β : Unit, (1 : ℂ) • segalFieldFn m hm (poincareActTestFn g f) (U g x))
    (htrans0 : ∃ (G : StronglyContUnitaryGroup (ScalarFockSpace m hm)),
        (∀ t : ℝ, (G.U t).toClm = U ((Pi.single 0 t : MinkowskiSpace), 1)) ∧
        G.generator.IsExtensionOf (P 0) ∧ (P 0).IsExtensionOf G.generator)
    (f : SchwartzSpace4) (hf : massShellRestriction m hm f ≠ 0) :
    ∃ hψ : oneP (massShellRestriction m hm f) ∈ (P 0).domain,
      0 < (@inner ℂ (ScalarFockSpace m hm) _ ((P 0).toFun ⟨_, hψ⟩)
          (oneP (massShellRestriction m hm f))).re := by
  obtain ⟨hψ, hge⟩ := repaired_oneParticle_energy_ge m hm U P hvac hcov htrans0 f
  refine ⟨hψ, lt_of_lt_of_le ?_ hge⟩
  have := norm_pos_iff.mpr hf
  have := Real.pi_pos
  positivity

end PhysProof.FreeScalarSignDefect

end

namespace PhysProof.FreeScalarSignDefect
assert_pure_kernel L2_norm_sq_eq_integral
assert_pure_kernel memLp_K
assert_pure_kernel Qm_bound
assert_pure_kernel Qm_tendsto
assert_pure_kernel integral_Qm_tendsto
assert_pure_kernel L2_quot_tendsto
assert_pure_kernel re_inner_K_eq
assert_pure_kernel re_inner_K_le_of_nonpos
assert_pure_kernel re_inner_K_ge_of_nonneg
assert_pure_kernel re_offDiag_id_nonneg
assert_pure_kernel fwdShellFn_timeShift
assert_pure_kernel fwdShellL2_nonzero
assert_pure_kernel massShellRestrictionFn_not_forwardPhase
assert_pure_kernel fwdShellFn_eq_conj
assert_no_sorry inner_oneP
assert_no_sorry norm_oneP_quot
assert_no_sorry stone_oneParticle
assert_no_sorry pre_s919_free_scalar_axioms_inconsistent
assert_no_sorry repaired_oneParticle_energy_ge
assert_no_sorry repaired_oneParticle_energy_pos
assert_pure_kernel inner_oneP
assert_pure_kernel norm_oneP_quot
assert_pure_kernel stone_oneParticle
assert_pure_kernel pre_s919_free_scalar_axioms_inconsistent
assert_pure_kernel repaired_oneParticle_energy_ge
assert_pure_kernel repaired_oneParticle_energy_pos
end PhysProof.FreeScalarSignDefect
