import PhysProof.Physics.Gravity.ChainObservationalEquivalence

/-! Variable-Λ Energy Leak in Flat FLRW — On smooth flat FLRW (a>0, G,ħ>0, smooth ρ,p,φ), if ρ'+3H(ρ+p)=-ξρ, Clausius (η=1/(4Għ)) and 8πG∇T=ε∂φ hold, ΔΛ=8πG∫ξρ dt with t₁≤t₂ bounds (ρ≥0); 2 dust witnesses & zero-leak control. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.ClausiusHorizon
open PhysProof.EinsteinFromClausius
open PhysProof.ChainObservationalEquivalence
open scoped ContDiff

namespace PhysProof.VariableLambdaEnergyLeak

def timeSlab (t_min t_max : ℝ) : Set Coordinates :=
  {x : Coordinates | x 0 ∈ Ioo t_min t_max}

def flrwMetric (a : ℝ → ℝ) : MetricField :=
  fun x => Matrix.diagonal ![-1, a (x 0) ^ 2, a (x 0) ^ 2, a (x 0) ^ 2]

def flrwPerfectFluid (a ρ p : ℝ → ℝ) : StressField :=
  fun x => Matrix.diagonal
    ![ρ (x 0), p (x 0) * a (x 0) ^ 2, p (x 0) * a (x 0) ^ 2, p (x 0) * a (x 0) ^ 2]

def hubbleRate (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv a t / a t

def posLeakScale (t : ℝ) : ℝ :=
  Real.exp (2 * t - (1 / 10) * Real.exp (-(10 * t)))

def posLeakDensity (G t : ℝ) : ℝ :=
  5 / (2 * Real.pi * G) * Real.exp (-(10 * t))

def posLeakRate (t : ℝ) : ℝ :=
  4 - 3 * Real.exp (-(10 * t))

def posLeakLambda (t : ℝ) : ℝ :=
  12 - 8 * Real.exp (-(10 * t)) + 3 * Real.exp (-(20 * t))

def negLeakScale (t : ℝ) : ℝ :=
  Real.exp (t - Real.exp (-t))

def negLeakDensity (G t : ℝ) : ℝ :=
  1 / (4 * Real.pi * G) * Real.exp (-t)

def negLeakRate (t : ℝ) : ℝ :=
  -2 - 3 * Real.exp (-t)

def negLeakLambda (t : ℝ) : ℝ :=
  3 + 4 * Real.exp (-t) + 3 * Real.exp (-(2 * t))

def zeroLeakScale (t : ℝ) : ℝ :=
  t ^ ((2 : ℝ) / 3)

def zeroLeakDensity (G t : ℝ) : ℝ :=
  1 / (6 * Real.pi * G * t ^ 2)

private theorem isOpen_timeSlab (t_min t_max : ℝ) : IsOpen (timeSlab t_min t_max) :=
  isOpen_Ioo.preimage (continuous_apply 0)

private theorem isPreconnected_timeSlab (t_min t_max : ℝ) :
    IsPreconnected (timeSlab t_min t_max) := by
  refine Convex.isPreconnected fun x hx y hy c d hc hd hcd => ?_
  change c * x 0 + d * y 0 ∈ Ioo t_min t_max
  exact convex_Ioo t_min t_max hx hy hc hd hcd

private theorem contDiffOn_comp_time {t_min t_max : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo t_min t_max)) :
    ContDiffOn ℝ ∞ (fun x : Coordinates => f (x 0)) (timeSlab t_min t_max) :=
  hf.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffOn
    fun _ hx => hx

private theorem pd_comp_time {f : ℝ → ℝ} {f' : ℝ} {x : Coordinates}
    (h : HasDerivAt f f' (x 0)) (d : Fin 4) :
    pd d (fun y : Coordinates => f (y 0)) x = if d = 0 then f' else 0 := by
  have h1 : HasFDerivAt (fun y : Coordinates => f (y 0)) _ x :=
    h.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  rw [pd, h1.fderiv]
  by_cases hd : d = 0
  · subst hd
    simp
  · simp [hd]

private theorem hasDerivAt_of_smoothOn_Ioo {t_min t_max : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo t_min t_max)) {t : ℝ} (ht : t ∈ Ioo t_min t_max) :
    HasDerivAt f (deriv f t) t :=
  ((hf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt

private theorem flrwMetric_entry_eq (a : ℝ → ℝ) (x : Coordinates) (b c : Fin 4) :
    flrwMetric a x b c =
      if b = c then (if b = 0 then -1 else a (x 0) ^ 2) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [flrwMetric]

private theorem flrwPerfectFluid_entry_eq (a ρ p : ℝ → ℝ) (x : Coordinates) (b c : Fin 4) :
    flrwPerfectFluid a ρ p x b c =
      if b = c then (if b = 0 then ρ (x 0) else p (x 0) * a (x 0) ^ 2) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [flrwPerfectFluid]

private theorem flrwMetric_isMetricOn {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t) :
    IsMetricOn (flrwMetric a) (timeSlab t_min t_max) where
  isOpen := isOpen_timeSlab t_min t_max
  smooth b c := by
    have ha2 : ContDiffOn ℝ ∞ (fun x : Coordinates => a (x 0) ^ 2) (timeSlab t_min t_max) :=
      (contDiffOn_comp_time ha).pow 2
    have hent : (fun x : Coordinates => flrwMetric a x b c) =
        fun x => if b = c then (if b = 0 then -1 else a (x 0) ^ 2) else 0 :=
      funext fun x => flrwMetric_entry_eq a x b c
    rw [hent]
    split_ifs
    · exact contDiffOn_const
    · exact ha2
    · exact contDiffOn_const
  symm x _ := by
    simp [flrwMetric]
  det_ne_zero x hx := by
    have h0 : a (x 0) ≠ 0 := (ha_pos (x 0) hx).ne'
    simp [flrwMetric, Matrix.det_diagonal, Fin.prod_univ_four, h0]

private theorem flrwMetric_inv {a : ℝ → ℝ} {x : Coordinates} (ha : 0 < a (x 0)) :
    (flrwMetric a x)⁻¹ =
      Matrix.diagonal ![-1, (a (x 0))⁻¹ ^ 2, (a (x 0))⁻¹ ^ 2, (a (x 0))⁻¹ ^ 2] := by
  have h0 : a (x 0) ≠ 0 := ha.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [flrwMetric, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp
  all_goals field_simp [h0]

private theorem flrwMetric_isLorentzianAt {a : ℝ → ℝ} {x : Coordinates} (ha : 0 < a (x 0)) :
    IsLorentzianAt (flrwMetric a) x := by
  have h0 : a (x 0) ≠ 0 := ha.ne'
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal ![1, (a (x 0))⁻¹, (a (x 0))⁻¹, (a (x 0))⁻¹]
  refine ⟨P, ?_, ?_⟩
  · simp [P, Matrix.det_diagonal, Fin.prod_univ_four, h0]
  · simp only [P, Matrix.diagonal_transpose, flrwMetric, Matrix.diagonal_mul_diagonal, eta]
    congr 1
    funext i
    fin_cases i <;> simp
    all_goals field_simp [h0]

private theorem flrwPerfectFluid_smooth {t_min t_max : ℝ} {a ρ p : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo t_min t_max))
    (hp : ContDiffOn ℝ ∞ p (Ioo t_min t_max)) :
    Smooth (timeSlab t_min t_max) (flrwPerfectFluid a ρ p) := by
  have hρc : ContDiffOn ℝ ∞ (fun x : Coordinates => ρ (x 0)) (timeSlab t_min t_max) :=
    contDiffOn_comp_time hρ
  have hpa : ContDiffOn ℝ ∞ (fun x : Coordinates => p (x 0) * a (x 0) ^ 2)
      (timeSlab t_min t_max) :=
    (contDiffOn_comp_time hp).mul ((contDiffOn_comp_time ha).pow 2)
  intro b c
  have hent : (fun x : Coordinates => flrwPerfectFluid a ρ p x b c) =
      fun x => if b = c then (if b = 0 then ρ (x 0) else p (x 0) * a (x 0) ^ 2) else 0 :=
    funext fun x => flrwPerfectFluid_entry_eq a ρ p x b c
  rw [hent]
  split_ifs
  · exact hρc
  · exact hpa
  · exact contDiffOn_const

private theorem flrw_admissible {t_min t_max : ℝ} {a ρ p : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo t_min t_max))
    (hp : ContDiffOn ℝ ∞ p (Ioo t_min t_max)) :
    AdmissibleSpacetime (timeSlab t_min t_max) (flrwMetric a) (flrwPerfectFluid a ρ p) :=
  ⟨flrwMetric_isMetricOn ha ha_pos,
    fun x hx => flrwMetric_isLorentzianAt (ha_pos (x 0) hx),
    flrwPerfectFluid_smooth ha hρ hp,
    fun x _ => by simp [flrwPerfectFluid]⟩

private theorem pd_flrwMetric {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max) (d b c : Fin 4) :
    pd d (fun y => flrwMetric a y b c) x =
      if d = 0 ∧ b = c ∧ b ≠ 0 then 2 * a (x 0) ^ 2 * hubbleRate a (x 0) else 0 := by
  have hfun : (fun y => flrwMetric a y b c) =
      fun y => if b = c then (if b = 0 then -1 else a (y 0) ^ 2) else 0 :=
    funext fun y => flrwMetric_entry_eq a y b c
  rw [hfun]
  by_cases hbc : b = c
  · subst hbc
    by_cases hb0 : b = 0
    · subst hb0
      simp [pd_const]
    · have hcond : (d = 0 ∧ b = b ∧ b ≠ 0) ↔ d = 0 := by simp [hb0]
      rw [if_congr hcond rfl rfl]
      simp only [↓reduceIte, hb0]
      have hda1 : HasDerivAt (fun t => a t ^ 2) (2 * a (x 0) * deriv a (x 0)) (x 0) := by
        have h := (hasDerivAt_of_smoothOn_Ioo ha hx).mul (hasDerivAt_of_smoothOn_Ioo ha hx)
        convert h using 1
        · ext t; simp [Pi.mul_apply, sq]
        · ring
      have heq : 2 * a (x 0) * deriv a (x 0) = 2 * a (x 0) ^ 2 * hubbleRate a (x 0) := by
        have ha0 : a (x 0) ≠ 0 := (ha_pos (x 0) hx).ne'
        unfold hubbleRate
        field_simp [ha0]
      have hda : HasDerivAt (fun t => a t ^ 2) (2 * a (x 0) ^ 2 * hubbleRate a (x 0)) (x 0) := by
        rwa [heq] at hda1
      exact pd_comp_time hda d
  · simp [hbc, pd_const]

private theorem flrw_christoffel {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max) (α β γ : Fin 4) :
    christoffel (flrwMetric a) α β γ x =
      if α = 0 then
        (if β = γ ∧ β ≠ 0 then a (x 0) ^ 2 * hubbleRate a (x 0) else 0)
      else
        (if (β = 0 ∧ γ = α) ∨ (γ = 0 ∧ β = α) then hubbleRate a (x 0) else 0) := by
  have ha0 : a (x 0) ≠ 0 := (ha_pos (x 0) hx).ne'
  unfold christoffel
  rw [flrwMetric_inv (ha_pos (x 0) hx)]
  simp_rw [pd_flrwMetric ha ha_pos hx]
  by_cases hα : α = 0
  · subst hα
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [↓reduceIte, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      have h1 : ¬ (β = 0 ∧ γ = 0 ∧ γ ≠ 0) := fun h => h.2.2 h.2.1
      have h2 : ¬ (γ = 0 ∧ β = 0 ∧ β ≠ 0) := fun h => h.2.2 h.2.1
      simp only [h1, h2, ↓reduceIte, true_and]
      split_ifs <;> ring
    · intro δ _ hδ
      simp [Matrix.diagonal_apply_ne _ hδ.symm]
    · simp
  · rw [Finset.sum_eq_single α]
    · have hinv : Matrix.diagonal ![-1, (a (x 0))⁻¹ ^ 2, (a (x 0))⁻¹ ^ 2, (a (x 0))⁻¹ ^ 2] α α =
          (a (x 0))⁻¹ ^ 2 := by
        fin_cases α
        · exact (hα rfl).elim
        all_goals simp
      rw [hinv]
      simp only [hα, ↓reduceIte, false_and]
      have hc1 : (β = 0 ∧ γ = α ∧ γ ≠ 0) ↔ (β = 0 ∧ γ = α) :=
        ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2.symm ▸ hα⟩⟩
      have hc2 : (γ = 0 ∧ β = α ∧ β ≠ 0) ↔ (γ = 0 ∧ β = α) :=
        ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2.symm ▸ hα⟩⟩
      simp only [hc1, hc2, sub_zero]
      by_cases h1 : β = 0 ∧ γ = α
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hα, Ne.symm hα]
        field_simp [ha0]
      · by_cases h2 : γ = 0 ∧ β = α
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hα, Ne.symm hα]
          field_simp [ha0]
        · simp [h1, h2]
    · intro δ _ hδ
      simp [Matrix.diagonal_apply_ne _ hδ.symm]
    · simp

private theorem flrw_raise_perfectFluid {a ρ p : ℝ → ℝ} {x : Coordinates} (ha : 0 < a (x 0)) :
    raise (flrwMetric a) (flrwPerfectFluid a ρ p) x =
      Matrix.diagonal ![-ρ (x 0), p (x 0), p (x 0), p (x 0)] := by
  have ha0 : a (x 0) ≠ 0 := ha.ne'
  rw [raise, flrwMetric_inv ha, flrwPerfectFluid, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp
  all_goals field_simp [ha0]

private theorem flrw_divergence {t_min t_max : ℝ} {a ρ p : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo t_min t_max))
    (hp : ContDiffOn ℝ ∞ p (Ioo t_min t_max))
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max) (e : Fin 4) :
    divergence (flrwMetric a) (flrwPerfectFluid a ρ p) e x =
      if e = 0 then -(deriv ρ (x 0) + 3 * hubbleRate a (x 0) * (ρ (x 0) + p (x 0))) else 0 := by
  have hpd_raise : ∀ d : Fin 4,
      pd d (fun y => raise (flrwMetric a) (flrwPerfectFluid a ρ p) y d e) x =
        if d = 0 ∧ e = 0 then -deriv ρ (x 0) else 0 := fun d => by
    rw [pd_congr (isOpen_timeSlab t_min t_max)
      (fun y hy => by rw [flrw_raise_perfectFluid (ha_pos (y 0) hy)]) hx d]
    by_cases hde : d = e
    · subst hde
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, and_self, ↓reduceIte]
        have h := pd_comp_time (hasDerivAt_of_smoothOn_Ioo hρ hx).neg 0
        simpa using h
      · have hent : (fun y : Coordinates =>
            Matrix.diagonal ![-ρ (y 0), p (y 0), p (y 0), p (y 0)] d d) =
            fun y => p (y 0) := funext fun y => by
          fin_cases d
          · exact (hd0 rfl).elim
          all_goals simp
        rw [hent, pd_comp_time (hasDerivAt_of_smoothOn_Ioo hp hx) d]
        simp [hd0]
    · have hent : (fun y : Coordinates =>
          Matrix.diagonal ![-ρ (y 0), p (y 0), p (y 0), p (y 0)] d e) = fun _ => 0 :=
        funext fun y => Matrix.diagonal_apply_ne _ hde
      rw [hent, pd_const]
      split_ifs with h0
      · exact (hde (h0.1.trans h0.2.symm)).elim
      · rfl
  unfold divergence
  simp_rw [hpd_raise, flrw_christoffel ha ha_pos hx, flrw_raise_perfectFluid (ha_pos (x 0) hx)]
  simp only [Fin.sum_univ_four]
  fin_cases e
  · simp
    ring
  all_goals simp

private theorem hubbleRate_smooth {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t) :
    ContDiffOn ℝ ∞ (hubbleRate a) (Ioo t_min t_max) :=
  (ha.deriv_of_isOpen isOpen_Ioo (by simp)).div ha fun t ht => (ha_pos t ht).ne'

private theorem flrw_pd_christoffel {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max) (d α β γ : Fin 4) :
    pd d (christoffel (flrwMetric a) α β γ) x =
      if d = 0 then
        (if α = 0 then
          (if β = γ ∧ β ≠ 0 then
            a (x 0) ^ 2 * (deriv (hubbleRate a) (x 0) + 2 * hubbleRate a (x 0) ^ 2)
          else 0)
        else
          (if (β = 0 ∧ γ = α) ∨ (γ = 0 ∧ β = α) then
            deriv (hubbleRate a) (x 0)
          else 0))
      else 0 := by
  rw [pd_congr (isOpen_timeSlab t_min t_max)
    (fun y hy => flrw_christoffel ha ha_pos hy α β γ) hx d]
  have hHsm := hubbleRate_smooth ha ha_pos
  have hdH := hasDerivAt_of_smoothOn_Ioo hHsm hx
  by_cases hα : α = 0
  · subst hα
    simp only [↓reduceIte]
    by_cases hβγ : β = γ ∧ β ≠ 0
    · simp only [ite_eq_left hβγ]
      have hda2 : HasDerivAt (fun t => a t ^ 2) (2 * a (x 0) * deriv a (x 0)) (x 0) := by
        have h := (hasDerivAt_of_smoothOn_Ioo ha hx).mul (hasDerivAt_of_smoothOn_Ioo ha hx)
        convert h using 1
        · ext t; simp [Pi.mul_apply, sq]
        · ring
      have hprod := hda2.mul hdH
      have hval : 2 * a (x 0) * deriv a (x 0) * hubbleRate a (x 0) +
          a (x 0) ^ 2 * deriv (hubbleRate a) (x 0) =
          a (x 0) ^ 2 * (deriv (hubbleRate a) (x 0) + 2 * hubbleRate a (x 0) ^ 2) := by
        have ha0 : a (x 0) ≠ 0 := (ha_pos (x 0) hx).ne'
        have hda_eq : deriv a (x 0) = a (x 0) * hubbleRate a (x 0) := by
          unfold hubbleRate
          field_simp [ha0]
        rw [hda_eq]
        ring
      have hprod' : HasDerivAt (fun t => a t ^ 2 * hubbleRate a t)
          (a (x 0) ^ 2 * (deriv (hubbleRate a) (x 0) + 2 * hubbleRate a (x 0) ^ 2)) (x 0) := by
        rwa [hval] at hprod
      exact pd_comp_time hprod' d
    · simp [hβγ, pd_const]
  · simp only [hα, ↓reduceIte]
    by_cases hcond : (β = 0 ∧ γ = α) ∨ (γ = 0 ∧ β = α)
    · simp only [hcond, ↓reduceIte]
      exact pd_comp_time hdH d
    · simp [hcond, pd_const]

private theorem flrw_ricci {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max) (b d : Fin 4) :
    ricci (flrwMetric a) b d x =
      if b = d then
        (if b = 0 then -(3 * (deriv (hubbleRate a) (x 0) + hubbleRate a (x 0) ^ 2))
        else a (x 0) ^ 2 * (deriv (hubbleRate a) (x 0) + 3 * hubbleRate a (x 0) ^ 2))
      else 0 := by
  unfold ricci riemann
  simp_rw [flrw_christoffel ha ha_pos hx, flrw_pd_christoffel ha ha_pos hx]
  simp only [Fin.sum_univ_four]
  fin_cases b <;> fin_cases d <;> simp <;> ring

private theorem flrw_scalarCurvature {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max) :
    scalarCurvature (flrwMetric a) x =
      6 * (deriv (hubbleRate a) (x 0) + 2 * hubbleRate a (x 0) ^ 2) := by
  have ha0 : a (x 0) ≠ 0 := (ha_pos (x 0) hx).ne'
  unfold scalarCurvature
  rw [flrwMetric_inv (ha_pos (x 0) hx)]
  simp_rw [flrw_ricci ha ha_pos hx]
  simp only [Fin.sum_univ_four]
  simp
  field_simp [ha0]
  ring

private theorem flrw_einstein_eq_dust {t_min t_max G : ℝ} {a ρ Λ : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max)
    (hF1 : 3 * hubbleRate a (x 0) ^ 2 - Λ (x 0) = 8 * Real.pi * G * ρ (x 0))
    (hF2 : 2 * deriv (hubbleRate a) (x 0) + 3 * hubbleRate a (x 0) ^ 2 = Λ (x 0)) :
    ricciMatrix (flrwMetric a) x -
      (scalarCurvature (flrwMetric a) x / 2) • flrwMetric a x +
      Λ (x 0) • flrwMetric a x =
      (8 * Real.pi * G) • flrwPerfectFluid a ρ (fun _ => 0) x := by
  ext b d
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    ricciMatrix, Matrix.of_apply, flrw_ricci ha ha_pos hx, flrw_scalarCurvature ha ha_pos hx,
    flrwMetric, flrwPerfectFluid]
  fin_cases b <;> fin_cases d <;> simp
  · linear_combination hF1
  · linear_combination -(a (x 0) ^ 2) * hF2
  · linear_combination -(a (x 0) ^ 2) * hF2
  · linear_combination -(a (x 0) ^ 2) * hF2

private theorem flrw_ricci_ne_zero_of_pos {t_min t_max : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    {x : Coordinates} (hx : x ∈ timeSlab t_min t_max)
    (hpos : 0 < deriv (hubbleRate a) (x 0) + 3 * hubbleRate a (x 0) ^ 2) :
    ricciMatrix (flrwMetric a) x ≠ 0 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp only [ricciMatrix, Matrix.of_apply, Matrix.zero_apply, flrw_ricci ha ha_pos hx] at h11
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h11
  have ha2 : 0 < a (x 0) ^ 2 := sq_pos_of_pos (ha_pos (x 0) hx)
  nlinarith

private theorem flrw_dust_not_gr_of_lambda_ne {G : ℝ} {a ρ Λ : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Ioo (0 : ℝ) 3, 0 < a t)
    (hE : ∀ x ∈ timeSlab 0 3,
      ricciMatrix (flrwMetric a) x -
        (scalarCurvature (flrwMetric a) x / 2) • flrwMetric a x +
        Λ (x 0) • flrwMetric a x =
        (8 * Real.pi * G) • flrwPerfectFluid a ρ (fun _ => 0) x)
    (hne : Λ 1 ≠ Λ 2) :
    ∀ G' : ℝ,
      (flrwMetric a, flrwPerfectFluid a ρ (fun _ => 0)) ∉
        NonlinearGRSolutions (timeSlab 0 3) G' := by
  intro G' hmem
  rcases hmem with ⟨_, _, Λ', hE'⟩
  have hEqAt : ∀ t ∈ Ioo (0 : ℝ) 3, Λ t = Λ' := fun t ht => by
    let x : Coordinates := fun _ => t
    have hx : x ∈ timeSlab 0 3 := ht
    have h1 := congrFun (congrFun (hE x hx) 1) 1
    have h2 := congrFun (congrFun (hE' x hx) 1) 1
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      flrwMetric, flrwPerfectFluid, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero, zero_mul, mul_zero] at h1 h2
    have hdiff : (Λ t - Λ') * a t ^ 2 = 0 := by linarith
    have ha2 : a t ^ 2 ≠ 0 := pow_ne_zero 2 (ha_pos t ht).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ha2)
  exact hne ((hEqAt 1 (by norm_num)).trans (hEqAt 2 (by norm_num)).symm)

theorem flrw_variable_lambda_integral_and_bounds
    {t_min t_max ħ G ε : ℝ} {a ρ p ξ φ : ℝ → ℝ}
    (hħ : 0 < ħ) (hG : 0 < G)
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo t_min t_max))
    (hp : ContDiffOn ℝ ∞ p (Ioo t_min t_max))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo t_min t_max))
    (hleak : ∀ t ∈ Ioo t_min t_max,
      deriv ρ t + 3 * hubbleRate a t * (ρ t + p t) = -(ξ t * ρ t)) :
    AdmissibleSpacetime (timeSlab t_min t_max) (flrwMetric a) (flrwPerfectFluid a ρ p) ∧
    (∀ x ∈ timeSlab t_min t_max,
      divergence (flrwMetric a) (flrwPerfectFluid a ρ p) 0 x = ξ (x 0) * ρ (x 0) ∧
      ∀ e : Fin 4, e ≠ 0 →
        divergence (flrwMetric a) (flrwPerfectFluid a ρ p) e x = 0) ∧
    ((∃ Λ₀ : ℝ, ∀ x ∈ timeSlab t_min t_max,
        ricciMatrix (flrwMetric a) x -
          (scalarCurvature (flrwMetric a) x / 2) • flrwMetric a x +
          (Λ₀ + ε * φ (x 0)) • flrwMetric a x =
          (8 * Real.pi * G) • flrwPerfectFluid a ρ p x) ↔
      (flrwMetric a, flrwPerfectFluid a ρ p) ∈
        VariableLambdaSolutions (timeSlab t_min t_max) ħ G ε (fun y => φ (y 0))) ∧
    ((flrwMetric a, flrwPerfectFluid a ρ p) ∈
        VariableLambdaSolutions (timeSlab t_min t_max) ħ G ε (fun y => φ (y 0)) ↔
      ClausiusOnEveryLocalHorizon (flrwMetric a) (flrwPerfectFluid a ρ p)
          (timeSlab t_min t_max) ħ (1 / (4 * G * ħ)) ∧
        ∀ t ∈ Ioo t_min t_max, ε * deriv φ t = 8 * Real.pi * G * (ξ t * ρ t)) ∧
    (∀ Λ₀ : ℝ,
      (∀ x ∈ timeSlab t_min t_max,
        ricciMatrix (flrwMetric a) x -
          (scalarCurvature (flrwMetric a) x / 2) • flrwMetric a x +
          (Λ₀ + ε * φ (x 0)) • flrwMetric a x =
          (8 * Real.pi * G) • flrwPerfectFluid a ρ p x) →
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max →
        (Λ₀ + ε * φ t₂) - (Λ₀ + ε * φ t₁) =
          8 * Real.pi * G * ∫ t in t₁..t₂, ξ t * ρ t) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ ≤ t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ 0 ≤ ξ t) →
        Λ₀ + ε * φ t₁ ≤ Λ₀ + ε * φ t₂) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ < t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 < ρ t ∧ 0 < ξ t) →
        Λ₀ + ε * φ t₁ < Λ₀ + ε * φ t₂) ∧
      (∀ t₁ t₂ ξ_max : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ ≤ t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ ξ t ≤ ξ_max) →
        (Λ₀ + ε * φ t₂) - (Λ₀ + ε * φ t₁) ≤
          8 * Real.pi * G * ξ_max * ∫ t in t₁..t₂, ρ t) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ ≤ t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ ξ t ≤ 0) →
        Λ₀ + ε * φ t₂ ≤ Λ₀ + ε * φ t₁) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ < t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 < ρ t ∧ ξ t < 0) →
        Λ₀ + ε * φ t₂ < Λ₀ + ε * φ t₁)) := by
  have hadm := flrw_admissible ha ha_pos hρ hp
  have hdiv : ∀ x ∈ timeSlab t_min t_max,
      divergence (flrwMetric a) (flrwPerfectFluid a ρ p) 0 x = ξ (x 0) * ρ (x 0) ∧
      ∀ e : Fin 4, e ≠ 0 →
        divergence (flrwMetric a) (flrwPerfectFluid a ρ p) e x = 0 := fun x hx => by
    refine ⟨?_, fun e he => ?_⟩
    · rw [flrw_divergence ha ha_pos hρ hp hx 0]
      simp only [↓reduceIte, hleak (x 0) hx, neg_neg]
    · rw [flrw_divergence ha ha_pos hρ hp hx e]
      simp [he]
  have hφ_comp : ContDiffOn ℝ ∞ (fun y : Coordinates => φ (y 0)) (timeSlab t_min t_max) :=
    contDiffOn_comp_time hφ
  have hiff1 : (∃ Λ₀ : ℝ, ∀ x ∈ timeSlab t_min t_max,
        ricciMatrix (flrwMetric a) x -
          (scalarCurvature (flrwMetric a) x / 2) • flrwMetric a x +
          (Λ₀ + ε * φ (x 0)) • flrwMetric a x =
          (8 * Real.pi * G) • flrwPerfectFluid a ρ p x) ↔
      (flrwMetric a, flrwPerfectFluid a ρ p) ∈
        VariableLambdaSolutions (timeSlab t_min t_max) ħ G ε (fun y => φ (y 0)) := by
    rw [variable_lambda_iff_clausius_and_flux hadm.1 (isPreconnected_timeSlab t_min t_max)
      hadm.2.1 hadm.2.2.1 hadm.2.2.2 hφ_comp hħ hG]
    simp only [VariableLambdaSolutions, Set.mem_ofPred_eq, ExtraHyp_VariableLambdaShift]
    exact ⟨fun h => ⟨hħ, hG, hadm, h.1, h.2⟩, fun h => ⟨h.2.2.2.1, h.2.2.2.2⟩⟩
  have hiff2 : (flrwMetric a, flrwPerfectFluid a ρ p) ∈
        VariableLambdaSolutions (timeSlab t_min t_max) ħ G ε (fun y => φ (y 0)) ↔
      ClausiusOnEveryLocalHorizon (flrwMetric a) (flrwPerfectFluid a ρ p)
          (timeSlab t_min t_max) ħ (1 / (4 * G * ħ)) ∧
        ∀ t ∈ Ioo t_min t_max, ε * deriv φ t = 8 * Real.pi * G * (ξ t * ρ t) := by
    simp only [VariableLambdaSolutions, Set.mem_ofPred_eq, ExtraHyp_VariableLambdaShift]
    constructor
    · rintro ⟨_, _, _, hC, hflux⟩
      refine ⟨hC, fun t ht => ?_⟩
      let x : Coordinates := fun _ => t
      have hx : x ∈ timeSlab t_min t_max := ht
      have h0 := hflux x hx 0
      rw [(hdiv x hx).1, pd_comp_time (hasDerivAt_of_smoothOn_Ioo hφ hx) 0] at h0
      simp only [↓reduceIte] at h0
      exact h0.symm
    · rintro ⟨hC, hflux⟩
      refine ⟨hħ, hG, hadm, hC, fun x hx e => ?_⟩
      rw [pd_comp_time (hasDerivAt_of_smoothOn_Ioo hφ hx) e]
      by_cases he : e = 0
      · subst he
        simp only [↓reduceIte, (hdiv x hx).1]
        exact (hflux (x 0) hx).symm
      · simp only [he, ↓reduceIte, (hdiv x hx).2 e he, mul_zero]
  have h8pos : 0 < 8 * Real.pi * G := by have := Real.pi_pos; positivity
  refine ⟨hadm, hdiv, hiff1, hiff2, fun Λ₀ hE => ?_⟩
  have hflux : ∀ t ∈ Ioo t_min t_max, ε * deriv φ t = 8 * Real.pi * G * (ξ t * ρ t) :=
    (hiff2.mp (hiff1.mp ⟨Λ₀, hE⟩)).2
  have hξρ_cont : ContinuousOn (fun t => ξ t * ρ t) (Ioo t_min t_max) := by
    have hφ' : ContDiffOn ℝ ∞ (deriv φ) (Ioo t_min t_max) :=
      hφ.deriv_of_isOpen isOpen_Ioo (by simp)
    have hcont_rhs : ContinuousOn (fun t => (ε / (8 * Real.pi * G)) * deriv φ t)
        (Ioo t_min t_max) :=
      continuousOn_const.mul hφ'.continuousOn
    refine hcont_rhs.congr fun t ht => ?_
    have h := hflux t ht
    field_simp [h8pos.ne']
    linarith
  have hsub : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max →
      uIcc t₁ t₂ ⊆ Ioo t_min t_max := fun ht₁ ht₂ =>
    ordConnected_Ioo.uIcc_subset ht₁ ht₂
  have hint_eq : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max →
      (Λ₀ + ε * φ t₂) - (Λ₀ + ε * φ t₁) =
        8 * Real.pi * G * ∫ t in t₁..t₂, ξ t * ρ t := fun t₁ t₂ ht₁ ht₂ => by
    have hsub12 := hsub ht₁ ht₂
    have hderiv : ∀ t ∈ uIcc t₁ t₂,
        HasDerivAt (fun s => ε * φ s) (8 * Real.pi * G * (ξ t * ρ t)) t := fun t ht => by
      have ht' : t ∈ Ioo t_min t_max := hsub12 ht
      have hd := (hasDerivAt_of_smoothOn_Ioo hφ ht').const_mul ε
      rwa [hflux t ht'] at hd
    have hint : IntervalIntegrable (fun t => 8 * Real.pi * G * (ξ t * ρ t)) volume t₁ t₂ :=
      (continuousOn_const.mul (hξρ_cont.mono hsub12)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    linarith
  have hupper : ∀ t₁ t₂ ξ_max : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ ≤ t₂ →
      (∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ ξ t ≤ ξ_max) →
      (Λ₀ + ε * φ t₂) - (Λ₀ + ε * φ t₁) ≤
        8 * Real.pi * G * ξ_max * ∫ t in t₁..t₂, ρ t := fun t₁ t₂ ξ_max ht₁ ht₂ hle hbound => by
    rw [hint_eq t₁ t₂ ht₁ ht₂]
    have hsub12 := hsub ht₁ ht₂
    have hint1 : IntervalIntegrable (fun t => ξ t * ρ t) volume t₁ t₂ :=
      (hξρ_cont.mono hsub12).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => ξ_max * ρ t) volume t₁ t₂ :=
      (continuousOn_const.mul (hρ.continuousOn.mono hsub12)).intervalIntegrable
    have hmono : (∫ t in t₁..t₂, ξ t * ρ t) ≤ ∫ t in t₁..t₂, ξ_max * ρ t :=
      intervalIntegral.integral_mono_on hle hint1 hint2 fun t ht =>
        mul_le_mul_of_nonneg_right (hbound t ht).2 (hbound t ht).1
    rw [intervalIntegral.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono h8pos.le
    linarith
  refine ⟨hint_eq, ?_, ?_, hupper, ?_, ?_⟩
  · intro t₁ t₂ ht₁ ht₂ hle hpos
    have heq := hint_eq t₁ t₂ ht₁ ht₂
    have hnn : 0 ≤ ∫ t in t₁..t₂, ξ t * ρ t :=
      intervalIntegral.integral_nonneg hle fun t ht =>
        mul_nonneg (hpos t ht).2 (hpos t ht).1
    have hmul := mul_nonneg h8pos.le hnn
    linarith
  · intro t₁ t₂ ht₁ ht₂ hlt hpos
    have heq := hint_eq t₁ t₂ ht₁ ht₂
    have hint : IntervalIntegrable (fun t => ξ t * ρ t) volume t₁ t₂ :=
      (hξρ_cont.mono (hsub ht₁ ht₂)).intervalIntegrable
    have hIpos : 0 < ∫ t in t₁..t₂, ξ t * ρ t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint
        (fun t ht => mul_pos (hpos t (Ioo_subset_Icc_self ht)).2
          (hpos t (Ioo_subset_Icc_self ht)).1) hlt
    have hmul := mul_pos h8pos hIpos
    linarith
  · intro t₁ t₂ ht₁ ht₂ hle hnonpos
    have h := hupper t₁ t₂ 0 ht₁ ht₂ hle hnonpos
    linarith
  · intro t₁ t₂ ht₁ ht₂ hlt hneg
    have heq := hint_eq t₁ t₂ ht₁ ht₂
    have hint : IntervalIntegrable (fun t => -(ξ t * ρ t)) volume t₁ t₂ :=
      ((hξρ_cont.mono (hsub ht₁ ht₂)).neg).intervalIntegrable
    have hIpos : 0 < ∫ t in t₁..t₂, -(ξ t * ρ t) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun t ht => by
        have h := hneg t (Ioo_subset_Icc_self ht)
        have hmul : ξ t * ρ t < 0 := mul_neg_of_neg_of_pos h.2 h.1
        linarith) hlt
    rw [intervalIntegral.integral_neg] at hIpos
    have hmul : 8 * Real.pi * G * ∫ t in t₁..t₂, ξ t * ρ t < 0 :=
      mul_neg_of_pos_of_neg h8pos (by linarith)
    linarith

private theorem posLeakScale_contDiff : ContDiff ℝ ∞ posLeakScale := by
  unfold posLeakScale
  fun_prop

private theorem posLeakDensity_contDiff (G : ℝ) : ContDiff ℝ ∞ (posLeakDensity G) := by
  unfold posLeakDensity
  fun_prop

private theorem posLeakLambda_contDiff : ContDiff ℝ ∞ posLeakLambda := by
  unfold posLeakLambda
  fun_prop

private theorem hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(c * s)) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).fun_neg
  simpa [mul_comm] using h1.exp

private theorem posLeak_hubbleRate (t : ℝ) :
    hubbleRate posLeakScale t = 2 + Real.exp (-(10 * t)) := by
  have hexp : HasDerivAt (fun s : ℝ => 2 * s - (1 / 10 : ℝ) * Real.exp (-(10 * s)))
      (2 + Real.exp (-(10 * t))) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => (1 / 10 : ℝ) * Real.exp (-(10 * s)))
        (-Real.exp (-(10 * t))) t := by
      refine ((hasDerivAt_exp_neg_mul 10 t).const_mul (1 / 10 : ℝ)).congr_deriv ?_
      ring
    simpa [sub_neg_eq_add] using h1.fun_sub h2
  have hd : HasDerivAt posLeakScale (posLeakScale t * (2 + Real.exp (-(10 * t)))) t :=
    hexp.exp
  have hpos : 0 < posLeakScale t := Real.exp_pos _
  rw [hubbleRate, hd.deriv, mul_div_cancel_left₀ _ hpos.ne']

private theorem posLeak_deriv_hubbleRate (t : ℝ) :
    deriv (hubbleRate posLeakScale) t = -10 * Real.exp (-(10 * t)) := by
  have hfun : hubbleRate posLeakScale = fun s => 2 + Real.exp (-(10 * s)) :=
    funext posLeak_hubbleRate
  rw [hfun]
  have h := (hasDerivAt_exp_neg_mul 10 t).const_add (2 : ℝ)
  simpa using h.deriv

private theorem posLeak_deriv_density (G t : ℝ) :
    deriv (posLeakDensity G) t = -10 * posLeakDensity G t := by
  have h : HasDerivAt (posLeakDensity G) (-10 * posLeakDensity G t) t := by
    refine ((hasDerivAt_exp_neg_mul 10 t).const_mul (5 / (2 * Real.pi * G))).congr_deriv ?_
    unfold posLeakDensity
    ring
  exact h.deriv

private theorem negLeakScale_contDiff : ContDiff ℝ ∞ negLeakScale := by
  unfold negLeakScale
  fun_prop

private theorem negLeakDensity_contDiff (G : ℝ) : ContDiff ℝ ∞ (negLeakDensity G) := by
  unfold negLeakDensity
  fun_prop

private theorem negLeakLambda_contDiff : ContDiff ℝ ∞ negLeakLambda := by
  unfold negLeakLambda
  fun_prop

private theorem hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).fun_neg
  simpa using h1.exp

private theorem negLeak_hubbleRate (t : ℝ) :
    hubbleRate negLeakScale t = 1 + Real.exp (-t) := by
  have hexp : HasDerivAt (fun s : ℝ => s - Real.exp (-s)) (1 + Real.exp (-t)) t := by
    simpa [sub_neg_eq_add] using (hasDerivAt_id t).fun_sub (hasDerivAt_exp_neg t)
  have hd : HasDerivAt negLeakScale (negLeakScale t * (1 + Real.exp (-t))) t :=
    hexp.exp
  have hpos : 0 < negLeakScale t := Real.exp_pos _
  rw [hubbleRate, hd.deriv, mul_div_cancel_left₀ _ hpos.ne']

private theorem negLeak_deriv_hubbleRate (t : ℝ) :
    deriv (hubbleRate negLeakScale) t = -Real.exp (-t) := by
  have hfun : hubbleRate negLeakScale = fun s => 1 + Real.exp (-s) :=
    funext negLeak_hubbleRate
  rw [hfun]
  simpa using ((hasDerivAt_exp_neg t).const_add (1 : ℝ)).deriv

private theorem negLeak_deriv_density (G t : ℝ) :
    deriv (negLeakDensity G) t = -negLeakDensity G t := by
  have h : HasDerivAt (negLeakDensity G) (-negLeakDensity G t) t := by
    refine ((hasDerivAt_exp_neg t).const_mul (1 / (4 * Real.pi * G))).congr_deriv ?_
    unfold negLeakDensity
    ring
  exact h.deriv

private theorem zeroLeakScale_contDiffOn :
    ContDiffOn ℝ ∞ zeroLeakScale (Ioo (0 : ℝ) 3) := fun t ht =>
  (Real.contDiffAt_rpow_const_of_ne (by linarith [ht.1] : t ≠ 0)).contDiffWithinAt

private theorem zeroLeakDensity_contDiffOn {G : ℝ} (hG : 0 < G) :
    ContDiffOn ℝ ∞ (zeroLeakDensity G) (Ioo (0 : ℝ) 3) := by
  unfold zeroLeakDensity
  refine contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2)) fun t ht => ?_
  have := Real.pi_pos
  have := ht.1
  positivity

private theorem zeroLeak_hubbleRate {t : ℝ} (ht : 0 < t) :
    hubbleRate zeroLeakScale t = (2 / 3) * t⁻¹ := by
  have hd : HasDerivAt zeroLeakScale (((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hpow : t ^ ((2 : ℝ) / 3 - 1) = t ^ ((2 : ℝ) / 3) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have hpos : (0 : ℝ) < t ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ht _
  rw [hubbleRate, hd.deriv, zeroLeakScale, hpow]
  field_simp [hpos.ne', ht.ne']

private theorem zeroLeak_deriv_hubbleRate {t : ℝ} (ht : 0 < t) :
    deriv (hubbleRate zeroLeakScale) t = -(2 / 3) * t⁻¹ ^ 2 := by
  have hev : hubbleRate zeroLeakScale =ᶠ[𝓝 t] fun s => (2 / 3 : ℝ) * s⁻¹ :=
    Filter.eventually_of_mem ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht) fun s hs =>
      zeroLeak_hubbleRate hs
  rw [hev.deriv_eq]
  have hd := (hasDerivAt_inv ht.ne').const_mul (2 / 3 : ℝ)
  rw [hd.deriv]
  field_simp [ht.ne']

private theorem zeroLeak_deriv_density {G t : ℝ} (hG : 0 < G) (ht : 0 < t) :
    deriv (zeroLeakDensity G) t = -(2 * t⁻¹) * zeroLeakDensity G t := by
  have hfun : zeroLeakDensity G = fun s : ℝ => (1 / (6 * Real.pi * G)) * (s ^ 2)⁻¹ :=
    funext fun s => by
      unfold zeroLeakDensity
      by_cases hs : s = 0
      · subst hs; simp
      · have := Real.pi_pos
        field_simp [hG.ne', this.ne', hs]
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t := by
    simpa using (hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 ht.ne')
  rw [(hd.const_mul (1 / (6 * Real.pi * G))).deriv]
  dsimp only
  have := Real.pi_pos
  field_simp [hG.ne', this.ne', ht.ne']

private theorem posLeak_witness {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    AdmissibleSpacetime (timeSlab 0 3) (flrwMetric posLeakScale)
        (flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < posLeakScale t ∧ 0 < hubbleRate posLeakScale t ∧
        0 < posLeakDensity G t ∧ 0 < posLeakRate t ∧
        deriv (posLeakDensity G) t +
          3 * hubbleRate posLeakScale t * posLeakDensity G t =
          -(posLeakRate t * posLeakDensity G t)) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric posLeakScale) x ≠ 0) ∧
      (flrwMetric posLeakScale, flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 1 (fun x => posLeakLambda (x 0)) ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric posLeakScale) x -
          (scalarCurvature (flrwMetric posLeakScale) x / 2) • flrwMetric posLeakScale x +
          posLeakLambda (x 0) • flrwMetric posLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0) x) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
        posLeakLambda t₂ - posLeakLambda t₁ =
          8 * Real.pi * G * ∫ t in t₁..t₂, posLeakRate t * posLeakDensity G t ∧
        0 < posLeakLambda t₂ - posLeakLambda t₁) ∧
      (∀ G' : ℝ,
        (flrwMetric posLeakScale, flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∉
          NonlinearGRSolutions (timeSlab 0 3) G') := by
  have hπ := Real.pi_pos
  have ha := posLeakScale_contDiff.contDiffOn (s := Ioo (0 : ℝ) 3)
  have ha_pos : ∀ t ∈ Ioo (0 : ℝ) 3, 0 < posLeakScale t := fun t _ => Real.exp_pos _
  have hρ := (posLeakDensity_contDiff G).contDiffOn (s := Ioo (0 : ℝ) 3)
  have hφ := posLeakLambda_contDiff.contDiffOn (s := Ioo (0 : ℝ) 3)
  have hkin : ∀ t ∈ Ioo (0 : ℝ) 3,
      0 < posLeakScale t ∧ 0 < hubbleRate posLeakScale t ∧
      0 < posLeakDensity G t ∧ 0 < posLeakRate t ∧
      deriv (posLeakDensity G) t +
        3 * hubbleRate posLeakScale t * posLeakDensity G t =
        -(posLeakRate t * posLeakDensity G t) := fun t ht => by
    have hu_pos : 0 < Real.exp (-(10 * t)) := Real.exp_pos _
    have hu_lt : Real.exp (-(10 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
    refine ⟨Real.exp_pos _, by rw [posLeak_hubbleRate]; linarith,
      by unfold posLeakDensity; positivity, by unfold posLeakRate; linarith, ?_⟩
    rw [posLeak_deriv_density, posLeak_hubbleRate]
    unfold posLeakRate
    ring
  have hleak : ∀ t ∈ Ioo (0 : ℝ) 3,
      deriv (posLeakDensity G) t +
        3 * hubbleRate posLeakScale t * (posLeakDensity G t + (fun _ => 0) t) =
        -(posLeakRate t * posLeakDensity G t) := fun t ht => by
    simpa [add_zero] using (hkin t ht).2.2.2.2
  have hmain := flrw_variable_lambda_integral_and_bounds (ε := 1) hħ hG ha ha_pos hρ
    contDiffOn_const hφ hleak
  have hEin : ∀ x ∈ timeSlab 0 3,
      ricciMatrix (flrwMetric posLeakScale) x -
        (scalarCurvature (flrwMetric posLeakScale) x / 2) • flrwMetric posLeakScale x +
        posLeakLambda (x 0) • flrwMetric posLeakScale x =
        (8 * Real.pi * G) •
          flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0) x := fun x hx => by
    have hexp2 : Real.exp (-(20 * x 0)) = Real.exp (-(10 * x 0)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    refine flrw_einstein_eq_dust ha ha_pos hx ?_ ?_
    · rw [posLeak_hubbleRate]
      unfold posLeakLambda posLeakDensity
      rw [hexp2]
      field_simp [hπ.ne', hG.ne']
      ring
    · rw [posLeak_deriv_hubbleRate, posLeak_hubbleRate]
      unfold posLeakLambda
      rw [hexp2]
      ring
  have hEin0 : ∀ x ∈ timeSlab 0 3,
      ricciMatrix (flrwMetric posLeakScale) x -
        (scalarCurvature (flrwMetric posLeakScale) x / 2) • flrwMetric posLeakScale x +
        ((0 : ℝ) + (1 : ℝ) * posLeakLambda (x 0)) • flrwMetric posLeakScale x =
        (8 * Real.pi * G) •
          flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0) x := fun x hx => by
    simpa only [zero_add, one_mul] using hEin x hx
  have hVL := hmain.2.2.1.mp ⟨0, hEin0⟩
  have hbounds := hmain.2.2.2.2 0 hEin0
  have hint : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
      posLeakLambda t₂ - posLeakLambda t₁ =
        8 * Real.pi * G * ∫ t in t₁..t₂, posLeakRate t * posLeakDensity G t ∧
      0 < posLeakLambda t₂ - posLeakLambda t₁ := fun t₁ t₂ ht₁ ht₂ hlt => by
    have h1 := hbounds.1 t₁ t₂ ht₁ ht₂
    have h2 := hbounds.2.2.1 t₁ t₂ ht₁ ht₂ hlt fun t ht => by
      have ht' : t ∈ Ioo (0 : ℝ) 3 := ⟨lt_of_lt_of_le ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩
      exact ⟨(hkin t ht').2.2.1, (hkin t ht').2.2.2.1⟩
    simp only [zero_add, one_mul] at h1 h2
    exact ⟨h1, sub_pos.mpr h2⟩
  have hric : ∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric posLeakScale) x ≠ 0 := fun x hx => by
    refine flrw_ricci_ne_zero_of_pos ha ha_pos hx ?_
    rw [posLeak_deriv_hubbleRate, posLeak_hubbleRate]
    have hu := Real.exp_pos (-(10 * x 0))
    nlinarith [sq_nonneg (Real.exp (-(10 * x 0)))]
  have hne : posLeakLambda 1 ≠ posLeakLambda 2 := by
    have hlt := (hint 1 2 (by norm_num) (by norm_num) (by norm_num)).2
    linarith
  exact ⟨hmain.1, hkin, hric, hVL, hEin, hint,
    flrw_dust_not_gr_of_lambda_ne ha_pos hEin hne⟩

private theorem negLeak_witness {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    AdmissibleSpacetime (timeSlab 0 3) (flrwMetric negLeakScale)
        (flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < negLeakScale t ∧ 0 < hubbleRate negLeakScale t ∧
        0 < negLeakDensity G t ∧ negLeakRate t < 0 ∧
        deriv (negLeakDensity G) t +
          3 * hubbleRate negLeakScale t * negLeakDensity G t =
          -(negLeakRate t * negLeakDensity G t)) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric negLeakScale) x ≠ 0) ∧
      (flrwMetric negLeakScale, flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 1 (fun x => negLeakLambda (x 0)) ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric negLeakScale) x -
          (scalarCurvature (flrwMetric negLeakScale) x / 2) • flrwMetric negLeakScale x +
          negLeakLambda (x 0) • flrwMetric negLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0) x) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
        negLeakLambda t₂ - negLeakLambda t₁ =
          8 * Real.pi * G * ∫ t in t₁..t₂, negLeakRate t * negLeakDensity G t ∧
        negLeakLambda t₂ < negLeakLambda t₁) ∧
      (∀ G' : ℝ,
        (flrwMetric negLeakScale, flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∉
          NonlinearGRSolutions (timeSlab 0 3) G') := by
  have hπ := Real.pi_pos
  have ha := negLeakScale_contDiff.contDiffOn (s := Ioo (0 : ℝ) 3)
  have ha_pos : ∀ t ∈ Ioo (0 : ℝ) 3, 0 < negLeakScale t := fun t _ => Real.exp_pos _
  have hρ := (negLeakDensity_contDiff G).contDiffOn (s := Ioo (0 : ℝ) 3)
  have hφ := negLeakLambda_contDiff.contDiffOn (s := Ioo (0 : ℝ) 3)
  have hkin : ∀ t ∈ Ioo (0 : ℝ) 3,
      0 < negLeakScale t ∧ 0 < hubbleRate negLeakScale t ∧
      0 < negLeakDensity G t ∧ negLeakRate t < 0 ∧
      deriv (negLeakDensity G) t +
        3 * hubbleRate negLeakScale t * negLeakDensity G t =
        -(negLeakRate t * negLeakDensity G t) := fun t _ => by
    have hu_pos : 0 < Real.exp (-t) := Real.exp_pos _
    refine ⟨Real.exp_pos _, by rw [negLeak_hubbleRate]; linarith,
      by unfold negLeakDensity; positivity, by unfold negLeakRate; linarith, ?_⟩
    rw [negLeak_deriv_density, negLeak_hubbleRate]
    unfold negLeakRate
    ring
  have hleak : ∀ t ∈ Ioo (0 : ℝ) 3,
      deriv (negLeakDensity G) t +
        3 * hubbleRate negLeakScale t * (negLeakDensity G t + (fun _ => 0) t) =
        -(negLeakRate t * negLeakDensity G t) := fun t ht => by
    simpa [add_zero] using (hkin t ht).2.2.2.2
  have hmain := flrw_variable_lambda_integral_and_bounds (ε := 1) hħ hG ha ha_pos hρ
    contDiffOn_const hφ hleak
  have hEin : ∀ x ∈ timeSlab 0 3,
      ricciMatrix (flrwMetric negLeakScale) x -
        (scalarCurvature (flrwMetric negLeakScale) x / 2) • flrwMetric negLeakScale x +
        negLeakLambda (x 0) • flrwMetric negLeakScale x =
        (8 * Real.pi * G) •
          flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0) x := fun x hx => by
    have hexp2 : Real.exp (-(2 * x 0)) = Real.exp (-x 0) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    refine flrw_einstein_eq_dust ha ha_pos hx ?_ ?_
    · rw [negLeak_hubbleRate]
      unfold negLeakLambda negLeakDensity
      rw [hexp2]
      field_simp [hπ.ne', hG.ne']
      ring
    · rw [negLeak_deriv_hubbleRate, negLeak_hubbleRate]
      unfold negLeakLambda
      rw [hexp2]
      ring
  have hEin0 : ∀ x ∈ timeSlab 0 3,
      ricciMatrix (flrwMetric negLeakScale) x -
        (scalarCurvature (flrwMetric negLeakScale) x / 2) • flrwMetric negLeakScale x +
        ((0 : ℝ) + (1 : ℝ) * negLeakLambda (x 0)) • flrwMetric negLeakScale x =
        (8 * Real.pi * G) •
          flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0) x := fun x hx => by
    simpa only [zero_add, one_mul] using hEin x hx
  have hVL := hmain.2.2.1.mp ⟨0, hEin0⟩
  have hbounds := hmain.2.2.2.2 0 hEin0
  have hint : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
      negLeakLambda t₂ - negLeakLambda t₁ =
        8 * Real.pi * G * ∫ t in t₁..t₂, negLeakRate t * negLeakDensity G t ∧
      negLeakLambda t₂ < negLeakLambda t₁ := fun t₁ t₂ ht₁ ht₂ hlt => by
    have h1 := hbounds.1 t₁ t₂ ht₁ ht₂
    have h2 := hbounds.2.2.2.2.2 t₁ t₂ ht₁ ht₂ hlt fun t ht => by
      have ht' : t ∈ Ioo (0 : ℝ) 3 := ⟨lt_of_lt_of_le ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩
      exact ⟨(hkin t ht').2.2.1, (hkin t ht').2.2.2.1⟩
    simp only [zero_add, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  have hric : ∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric negLeakScale) x ≠ 0 := fun x hx => by
    refine flrw_ricci_ne_zero_of_pos ha ha_pos hx ?_
    rw [negLeak_deriv_hubbleRate, negLeak_hubbleRate]
    have hu := Real.exp_pos (-x 0)
    nlinarith [sq_nonneg (Real.exp (-x 0))]
  have hne : negLeakLambda 1 ≠ negLeakLambda 2 := by
    have hlt := (hint 1 2 (by norm_num) (by norm_num) (by norm_num)).2
    linarith
  exact ⟨hmain.1, hkin, hric, hVL, hEin, hint,
    flrw_dust_not_gr_of_lambda_ne ha_pos hEin hne⟩

private theorem zeroLeak_witness {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    AdmissibleSpacetime (timeSlab 0 3) (flrwMetric zeroLeakScale)
        (flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < zeroLeakScale t ∧ 0 < hubbleRate zeroLeakScale t ∧
        0 < zeroLeakDensity G t ∧
        deriv (zeroLeakDensity G) t +
          3 * hubbleRate zeroLeakScale t * zeroLeakDensity G t = 0) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric zeroLeakScale) x ≠ 0) ∧
      (flrwMetric zeroLeakScale, flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 0 (fun _ => 0) ∧
      (flrwMetric zeroLeakScale, flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
        NonlinearGRSolutions (timeSlab 0 3) G ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric zeroLeakScale) x -
          (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x) ∧
      (∀ Λ : ℝ → ℝ,
        (∀ x ∈ timeSlab 0 3,
          ricciMatrix (flrwMetric zeroLeakScale) x -
            (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x +
            Λ (x 0) • flrwMetric zeroLeakScale x =
            (8 * Real.pi * G) •
              flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x) →
        ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 →
          Λ t₂ = Λ t₁ ∧ Λ t₁ = 0) := by
  have hπ := Real.pi_pos
  have ha := zeroLeakScale_contDiffOn
  have ha_pos : ∀ t ∈ Ioo (0 : ℝ) 3, 0 < zeroLeakScale t :=
    fun t ht => Real.rpow_pos_of_pos ht.1 _
  have hρ := zeroLeakDensity_contDiffOn hG
  have hkin : ∀ t ∈ Ioo (0 : ℝ) 3,
      0 < zeroLeakScale t ∧ 0 < hubbleRate zeroLeakScale t ∧
      0 < zeroLeakDensity G t ∧
      deriv (zeroLeakDensity G) t +
        3 * hubbleRate zeroLeakScale t * zeroLeakDensity G t = 0 := fun t ht => by
    have ht0 : 0 < t := ht.1
    refine ⟨Real.rpow_pos_of_pos ht0 _,
      by rw [zeroLeak_hubbleRate ht0]; positivity,
      by unfold zeroLeakDensity; positivity, ?_⟩
    rw [zeroLeak_deriv_density hG ht0, zeroLeak_hubbleRate ht0]
    ring
  have hleak : ∀ t ∈ Ioo (0 : ℝ) 3,
      deriv (zeroLeakDensity G) t +
        3 * hubbleRate zeroLeakScale t * (zeroLeakDensity G t + (fun _ => 0) t) =
        -((fun _ => 0) t * zeroLeakDensity G t) := fun t ht => by
    simpa [add_zero, zero_mul] using (hkin t ht).2.2.2
  have hmain := flrw_variable_lambda_integral_and_bounds (ε := 0) (φ := fun _ => 0)
    hħ hG ha ha_pos hρ contDiffOn_const contDiffOn_const hleak
  have hEin0 : ∀ x ∈ timeSlab 0 3,
      ricciMatrix (flrwMetric zeroLeakScale) x -
        (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x +
        (0 : ℝ) • flrwMetric zeroLeakScale x =
        (8 * Real.pi * G) •
          flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x := fun x hx => by
    have ht0 : 0 < x 0 := hx.1
    refine flrw_einstein_eq_dust (Λ := fun _ => 0) ha ha_pos hx ?_ ?_
    · rw [zeroLeak_hubbleRate ht0]
      unfold zeroLeakDensity
      field_simp [hπ.ne', hG.ne', ht0.ne']
      ring
    · rw [zeroLeak_deriv_hubbleRate ht0, zeroLeak_hubbleRate ht0]
      ring
  have hEin : ∀ x ∈ timeSlab 0 3,
      ricciMatrix (flrwMetric zeroLeakScale) x -
        (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x =
        (8 * Real.pi * G) •
          flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x := fun x hx => by
    simpa only [zero_smul, add_zero] using hEin0 x hx
  have hVL : (flrwMetric zeroLeakScale,
      flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
      VariableLambdaSolutions (timeSlab 0 3) ħ G 0 (fun _ => 0) :=
    hmain.2.2.1.mp ⟨0, fun x hx => by simpa only [zero_mul, add_zero] using hEin0 x hx⟩
  have hGR : (flrwMetric zeroLeakScale,
      flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
      NonlinearGRSolutions (timeSlab 0 3) G :=
    ⟨hG, hmain.1, 0, fun x hx => hEin0 x hx⟩
  have hric : ∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric zeroLeakScale) x ≠ 0 := fun x hx => by
    refine flrw_ricci_ne_zero_of_pos ha ha_pos hx ?_
    have ht0 : 0 < x 0 := hx.1
    rw [zeroLeak_deriv_hubbleRate ht0, zeroLeak_hubbleRate ht0]
    have hval : -(2 / 3) * (x 0)⁻¹ ^ 2 + 3 * ((2 / 3) * (x 0)⁻¹) ^ 2 =
        (2 / 3) * (x 0)⁻¹ ^ 2 := by ring
    rw [hval]
    positivity
  have huniq : ∀ Λ : ℝ → ℝ,
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric zeroLeakScale) x -
          (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x +
          Λ (x 0) • flrwMetric zeroLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x) →
      ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 →
        Λ t₂ = Λ t₁ ∧ Λ t₁ = 0 := fun Λ hEΛ t₁ t₂ ht₁ ht₂ => by
    have hzero_at : ∀ t ∈ Ioo (0 : ℝ) 3, Λ t = 0 := fun t ht => by
      let x : Coordinates := fun _ => t
      have h1 := congrFun (congrFun (hEΛ x ht) 0) 0
      have h2 := congrFun (congrFun (hEin x ht) 0) 0
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        flrwMetric, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h1 h2
      linarith
    have h1 := hzero_at t₁ ht₁
    have h2 := hzero_at t₂ ht₂
    exact ⟨h2.trans h1.symm, h1⟩
  exact ⟨hmain.1, hkin, hric, hVL, hGR, hEin, huniq⟩

theorem flrw_variable_lambda_witnesses_and_controls
    {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    (AdmissibleSpacetime (timeSlab 0 3) (flrwMetric posLeakScale)
        (flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < posLeakScale t ∧ 0 < hubbleRate posLeakScale t ∧
        0 < posLeakDensity G t ∧ 0 < posLeakRate t ∧
        deriv (posLeakDensity G) t +
          3 * hubbleRate posLeakScale t * posLeakDensity G t =
          -(posLeakRate t * posLeakDensity G t)) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric posLeakScale) x ≠ 0) ∧
      (flrwMetric posLeakScale, flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 1 (fun x => posLeakLambda (x 0)) ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric posLeakScale) x -
          (scalarCurvature (flrwMetric posLeakScale) x / 2) • flrwMetric posLeakScale x +
          posLeakLambda (x 0) • flrwMetric posLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0) x) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
        posLeakLambda t₂ - posLeakLambda t₁ =
          8 * Real.pi * G * ∫ t in t₁..t₂, posLeakRate t * posLeakDensity G t ∧
        0 < posLeakLambda t₂ - posLeakLambda t₁) ∧
      (∀ G' : ℝ,
        (flrwMetric posLeakScale, flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∉
          NonlinearGRSolutions (timeSlab 0 3) G')) ∧
    (AdmissibleSpacetime (timeSlab 0 3) (flrwMetric negLeakScale)
        (flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < negLeakScale t ∧ 0 < hubbleRate negLeakScale t ∧
        0 < negLeakDensity G t ∧ negLeakRate t < 0 ∧
        deriv (negLeakDensity G) t +
          3 * hubbleRate negLeakScale t * negLeakDensity G t =
          -(negLeakRate t * negLeakDensity G t)) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric negLeakScale) x ≠ 0) ∧
      (flrwMetric negLeakScale, flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 1 (fun x => negLeakLambda (x 0)) ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric negLeakScale) x -
          (scalarCurvature (flrwMetric negLeakScale) x / 2) • flrwMetric negLeakScale x +
          negLeakLambda (x 0) • flrwMetric negLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0) x) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
        negLeakLambda t₂ - negLeakLambda t₁ =
          8 * Real.pi * G * ∫ t in t₁..t₂, negLeakRate t * negLeakDensity G t ∧
        negLeakLambda t₂ < negLeakLambda t₁) ∧
      (∀ G' : ℝ,
        (flrwMetric negLeakScale, flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∉
          NonlinearGRSolutions (timeSlab 0 3) G')) ∧
    (AdmissibleSpacetime (timeSlab 0 3) (flrwMetric zeroLeakScale)
        (flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < zeroLeakScale t ∧ 0 < hubbleRate zeroLeakScale t ∧
        0 < zeroLeakDensity G t ∧
        deriv (zeroLeakDensity G) t +
          3 * hubbleRate zeroLeakScale t * zeroLeakDensity G t = 0) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric zeroLeakScale) x ≠ 0) ∧
      (flrwMetric zeroLeakScale, flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 0 (fun _ => 0) ∧
      (flrwMetric zeroLeakScale, flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
        NonlinearGRSolutions (timeSlab 0 3) G ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric zeroLeakScale) x -
          (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x) ∧
      (∀ Λ : ℝ → ℝ,
        (∀ x ∈ timeSlab 0 3,
          ricciMatrix (flrwMetric zeroLeakScale) x -
            (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x +
            Λ (x 0) • flrwMetric zeroLeakScale x =
            (8 * Real.pi * G) •
              flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x) →
        ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 →
          Λ t₂ = Λ t₁ ∧ Λ t₁ = 0)) := by
  exact ⟨posLeak_witness hħ hG, negLeak_witness hħ hG, zeroLeak_witness hħ hG⟩

assert_no_sorry flrw_variable_lambda_integral_and_bounds
assert_pure_kernel flrw_variable_lambda_integral_and_bounds
assert_statement_coupled flrw_variable_lambda_integral_and_bounds
  [timeSlab, flrwMetric, flrwPerfectFluid, hubbleRate, AdmissibleSpacetime, divergence,
    ricciMatrix, scalarCurvature, VariableLambdaSolutions, ClausiusOnEveryLocalHorizon]

assert_no_sorry flrw_variable_lambda_witnesses_and_controls
assert_pure_kernel flrw_variable_lambda_witnesses_and_controls
assert_statement_coupled flrw_variable_lambda_witnesses_and_controls
  [timeSlab, flrwMetric, flrwPerfectFluid, hubbleRate, posLeakScale, posLeakDensity, posLeakRate,
    posLeakLambda, negLeakScale, negLeakDensity, negLeakRate, negLeakLambda, zeroLeakScale,
    zeroLeakDensity, AdmissibleSpacetime, ricciMatrix, scalarCurvature, VariableLambdaSolutions,
    NonlinearGRSolutions]

end PhysProof.VariableLambdaEnergyLeak
