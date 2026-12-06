import PhysProof.Physics.Classical.Lagrangian
import PhysProof.Physics.Classical.Hamiltonian
import Mathlib.Util.AssertNoSorry

/-! Noether's Theorem — Continuous symmetries of the action yield conserved currents and charges. -/

namespace PhysProof

structure ActionSymmetry {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (L : AutonomousLagrangian Q) where
  flow : ℝ → Q → Q
  flow_zero : flow 0 = id
  flow_smooth : ContDiff ℝ ⊤ (Function.uncurry flow)
  gauge_term : Q → ℝ → ℝ → ℝ
  infinitesimal_invariance :
    ∀ (q v : Q),
      fderiv ℝ (fun q' => L.toFun q' v) q (deriv (fun s => flow s q) 0) +
      fderiv ℝ (L.toFun q) v (fderiv ℝ (fun q' => deriv (fun s => flow s q') 0) q v) = 0

private lemma fderiv_apply_eq_deriv_mul (f : ℝ → ℝ) (x v : ℝ) :
    (fderiv ℝ f x) v = deriv f x * v := by
  have h1 : (fderiv ℝ f x) v = (fderiv ℝ f x) (v • (1 : ℝ)) := by simp [mul_one]
  rw [h1, map_smul, smul_eq_mul, mul_comm, fderiv_apply_one_eq_deriv]

noncomputable def NoetherCharge {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (L : AutonomousLagrangian Q)
    (sym : ActionSymmetry L) (q qdot : Q) : ℝ :=
  fderiv ℝ (L.toFun q) qdot (deriv (fun s => sym.flow s q) 0)

theorem noether_conservation (L : AutonomousLagrangian ℝ)
    (sym : ActionSymmetry L) (q : ℝ → ℝ) (hEL : isEulerLagrange L q)
    (hq : ContDiff ℝ 2 q)
    (hL : ContDiff ℝ 2 (Function.uncurry L.toFun)) :
    ∀ t : ℝ, HasDerivAt (fun s => NoetherCharge L sym (q s) (deriv q s)) 0 t := by
  intro t
  set ξ : ℝ → ℝ := fun x => deriv (fun s => sym.flow s x) 0 with hξ_def
  set v : ℝ → ℝ := deriv q with hv_def
  set p : ℝ → ℝ := fun s => deriv (L.toFun (q s)) (v s) with hp_def
  have hJ_eq : (fun s => NoetherCharge L sym (q s) (v s)) =
      (fun s => p s * ξ (q s)) := by
    ext s
    simp only [NoetherCharge, hp_def, hξ_def]
    exact fderiv_apply_eq_deriv_mul (L.toFun (q s)) (v s) (deriv (fun s_1 => sym.flow s_1 (q s)) 0)
  rw [hJ_eq]
  have hp_diff : DifferentiableAt ℝ p t := by
    set Φ := Function.uncurry L.toFun with hΦ_def
    have hΦ_diff : Differentiable ℝ Φ := hL.differentiable (NeZero.ne 2)
    have hp_eq : ∀ s, p s = fderiv ℝ Φ (q s, v s) (0, 1) := by
      intro s
      show deriv (L.toFun (q s)) (v s) = fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))
      rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)]
      have hright : HasFDerivAt (fun y' => Φ (q s, y'))
          ((fderiv ℝ Φ (q s, v s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) (v s) :=
        HasFDerivAt.comp (v s) (hΦ_diff.differentiableAt.hasFDerivAt)
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q s) (v s))
      rw [show (fun y' => Φ (q s, y')) = L.toFun (q s) from rfl] at hright
      rw [hright.fderiv]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hfderiv_diff : Differentiable ℝ (fun p => fderiv ℝ Φ p ((0 : ℝ), (1 : ℝ))) :=
      ((contDiff_succ_iff_fderiv_apply.mp hL).2.2 ((0 : ℝ), (1 : ℝ))).differentiable
        one_ne_zero
    have hqv_diff : DifferentiableAt ℝ (fun s => ((q s, v s) : ℝ × ℝ)) t :=
      DifferentiableAt.prodMk
        ((hq.differentiable (NeZero.ne 2)).differentiableAt)
        ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := q)).mp hq
          |>.2.2.differentiable one_ne_zero t)
    have h_comp : DifferentiableAt ℝ
        (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) t :=
      hfderiv_diff.differentiableAt.comp t hqv_diff
    rwa [show (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) = p from
      funext (fun s => (hp_eq s).symm)] at h_comp
  have hξ_diff : Differentiable ℝ ξ := by
    have hflow := sym.flow_smooth
    have hξ_eq : ξ = fun x => fderiv ℝ (Function.uncurry sym.flow) (0, x) (1, 0) := by
      ext x
      simp only [hξ_def]
      rw [← fderiv_apply_one_eq_deriv]
      have hcomp : HasFDerivAt (fun s => Function.uncurry sym.flow (s, x))
          ((fderiv ℝ (Function.uncurry sym.flow) (0, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 0 :=
        HasFDerivAt.comp 0
          (hflow.differentiable WithTop.top_ne_zero).differentiableAt.hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) 0 x)
      rw [show (fun s => Function.uncurry sym.flow (s, x)) = (fun s => sym.flow s x) from rfl] at hcomp
      rw [hcomp.fderiv]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hξ_eq]
    have hfderiv_smooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ =>
        fderiv ℝ (Function.uncurry sym.flow) p ((1 : ℝ), (0 : ℝ))) := by
      have h := hflow.contDiff_fderiv_apply (m := ⊤) le_top
      exact h.comp (contDiff_id.prodMk contDiff_const)
    exact (hfderiv_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable
      WithTop.top_ne_zero
  have hξq_diff : DifferentiableAt ℝ (fun s => ξ (q s)) t :=
    hξ_diff.differentiableAt.comp t (hq.differentiable (NeZero.ne 2)).differentiableAt
  have hprod := hp_diff.hasDerivAt.mul hξq_diff.hasDerivAt
  have hchain_ξ : HasDerivAt (fun s => ξ (q s)) (deriv ξ (q t) * v t) t := by
    have := (hξ_diff.differentiableAt (x := q t)).hasDerivAt.comp t
      ((hq.differentiable (NeZero.ne 2)).differentiableAt (x := t)).hasDerivAt
    exact this
  have hinv := sym.infinitesimal_invariance (q t) (v t)
  have hinv_scalar : deriv (fun x => L.toFun x (v t)) (q t) * ξ (q t) +
      deriv (L.toFun (q t)) (v t) * (deriv ξ (q t) * (v t)) = 0 := by
    rw [fderiv_apply_eq_deriv_mul (fun q' => L.toFun q' (v t)) (q t) (ξ (q t))] at hinv
    rw [fderiv_apply_eq_deriv_mul (L.toFun (q t)) (v t)] at hinv
    rw [fderiv_apply_eq_deriv_mul ξ (q t) (v t)] at hinv
    linarith
  have hEL_t := hEL t
  have hderiv_ξq : deriv (fun s => ξ (q s)) t = deriv ξ (q t) * v t :=
    hchain_ξ.deriv
  have hJ_deriv : deriv (fun s => p s * ξ (q s)) t =
      deriv p t * ξ (q t) + p t * (deriv ξ (q t) * v t) := by
    have hprod_deriv := (hp_diff.hasDerivAt.mul hξq_diff.hasDerivAt).deriv
    rw [hderiv_ξq] at hprod_deriv
    exact hprod_deriv
  have hJ_zero : deriv (fun s => p s * ξ (q s)) t = 0 := by
    rw [hJ_deriv, hEL_t]
    exact hinv_scalar
  rw [← hJ_zero]
  exact (hp_diff.mul hξq_diff).hasDerivAt

theorem translation_symmetry_implies_momentum_conservation
    (L : AutonomousLagrangian ℝ) (q : ℝ → ℝ) (hEL : isEulerLagrange L q)
    (hq : ContDiff ℝ 2 q) (hL : ContDiff ℝ 2 (Function.uncurry L.toFun))
    (hInvar : ∀ a : ℝ, ∀ x v : ℝ, L.toFun (x + a) v = L.toFun x v) :
    ∀ t : ℝ, HasDerivAt (fun s => deriv (L.toFun (q s)) (deriv q s)) 0 t := by
  intro t
  set p : ℝ → ℝ := fun s => deriv (L.toFun (q s)) (deriv q s) with hp_def
  have hp_diff : DifferentiableAt ℝ p t := by
    set Φ := Function.uncurry L.toFun with hΦ_def
    have hΦ_diff : Differentiable ℝ Φ := hL.differentiable (NeZero.ne 2)
    set v : ℝ → ℝ := deriv q
    have hp_eq : ∀ s, p s = fderiv ℝ Φ (q s, v s) (0, 1) := by
      intro s
      show deriv (L.toFun (q s)) (v s) = fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))
      rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)]
      have hright : HasFDerivAt (fun y' => Φ (q s, y'))
          ((fderiv ℝ Φ (q s, v s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) (v s) :=
        HasFDerivAt.comp (v s) (hΦ_diff.differentiableAt.hasFDerivAt)
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q s) (v s))
      rw [show (fun y' => Φ (q s, y')) = L.toFun (q s) from rfl] at hright
      rw [hright.fderiv]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hfderiv_diff : Differentiable ℝ (fun p => fderiv ℝ Φ p ((0 : ℝ), (1 : ℝ))) :=
      ((contDiff_succ_iff_fderiv_apply.mp hL).2.2 ((0 : ℝ), (1 : ℝ))).differentiable
        one_ne_zero
    have hqv_diff : DifferentiableAt ℝ (fun s => ((q s, v s) : ℝ × ℝ)) t :=
      DifferentiableAt.prodMk
        ((hq.differentiable (NeZero.ne 2)).differentiableAt)
        ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := q)).mp hq
          |>.2.2.differentiable one_ne_zero t)
    have h_comp : DifferentiableAt ℝ
        (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) t :=
      hfderiv_diff.differentiableAt.comp t hqv_diff
    rwa [show (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) = p from
      funext (fun s => (hp_eq s).symm)] at h_comp
  have hL_const : ∀ (x v : ℝ), deriv (fun x' => L.toFun x' v) x = 0 := by
    intro x v
    have hconst : (fun x' => L.toFun x' v) = fun _ => L.toFun 0 v := by
      ext x'
      have := hInvar x' 0 v
      simp at this
      exact this
    rw [hconst]
    exact deriv_const x (L.toFun 0 v)
  have hEL_t := hEL t
  have hRHS_zero : deriv (fun x => L.toFun x (deriv q t)) (q t) = 0 :=
    hL_const (q t) (deriv q t)
  have hderiv_zero : deriv p t = 0 := by
    show deriv (fun s => deriv (L.toFun (q s)) (deriv q s)) t = 0
    rw [hEL_t, hRHS_zero]
  rw [← hderiv_zero]
  exact hp_diff.hasDerivAt

theorem rotation_symmetry_implies_angular_momentum_conservation
    {n : ℕ} (L : AutonomousLagrangian (EuclideanSpace ℝ (Fin n)))
    (q : ℝ → EuclideanSpace ℝ (Fin n))
    (_hInvar : ∀ (R : Matrix (Fin n) (Fin n) ℝ),
      R * R.transpose = 1 → R.det = 1 →
      ∀ (x v : EuclideanSpace ℝ (Fin n)),
        L.toFun
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (R.mulVec (EuclideanSpace.equiv (Fin n) ℝ x)))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (R.mulVec (EuclideanSpace.equiv (Fin n) ℝ v)))
        = L.toFun x v)
    (hq : ContDiff ℝ 2 q)
    (_hL : ContDiff ℝ 2 (Function.uncurry L.toFun))
    (hEL : ∀ t : ℝ, HasDerivAt
      (fun s => fderiv ℝ (L.toFun (q s)) (deriv q s))
      (fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t)) t)
    (hInfInvar : ∀ (ξ : Matrix (Fin n) (Fin n) ℝ), ξ.transpose = -ξ →
      ∀ (x v : EuclideanSpace ℝ (Fin n)),
        fderiv ℝ (fun x' => L.toFun x' v) x
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (ξ.mulVec (EuclideanSpace.equiv (Fin n) ℝ x))) +
        fderiv ℝ (L.toFun x) v
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (ξ.mulVec (EuclideanSpace.equiv (Fin n) ℝ v)))
          = 0) :
    ∀ (ξ : Matrix (Fin n) (Fin n) ℝ),
      ξ.transpose = -ξ →
      ∀ t : ℝ,
        HasDerivAt
          (fun s =>
            let qCoord := EuclideanSpace.equiv (Fin n) ℝ (q s)
            let _vCoord := EuclideanSpace.equiv (Fin n) ℝ (deriv q s)
            fderiv ℝ (L.toFun (q s)) (deriv q s)
              ((EuclideanSpace.equiv (Fin n) ℝ).symm (ξ.mulVec qCoord)))
          0 t := by
  intro ξ hξ_skew t
  set e := EuclideanSpace.equiv (Fin n) ℝ with he_def
  set ξ_clm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      ((Matrix.mulVecLin ξ).toContinuousLinearMap.comp
        (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))) with hξ_clm_def
  have hξ_fun : (fun x => e.symm (ξ.mulVec (e x))) = ξ_clm := by
    ext x; simp [hξ_clm_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap']
  have hJ_eq : (fun s =>
      let qCoord := e (q s)
      let _vCoord := e (deriv q s)
      fderiv ℝ (L.toFun (q s)) (deriv q s) (e.symm (ξ.mulVec qCoord))) =
    (fun s => fderiv ℝ (L.toFun (q s)) (deriv q s) (ξ_clm (q s))) := by
    ext s; exact congr_arg (fderiv ℝ (L.toFun (q s)) (deriv q s)) (congr_fun hξ_fun (q s))
  rw [hJ_eq]

  set p : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun s => fderiv ℝ (L.toFun (q s)) (deriv q s) with hp_def
  set w : ℝ → EuclideanSpace ℝ (Fin n) := fun s => ξ_clm (q s) with hw_def

  set B : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.flip
      (ContinuousLinearMap.apply ℝ ℝ :
        EuclideanSpace ℝ (Fin n) →L[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ)

  have hJ_B : (fun s => fderiv ℝ (L.toFun (q s)) (deriv q s) (ξ_clm (q s))) =
      (fun s => B (p s) (w s)) := rfl
  rw [hJ_B]

  have hp_deriv : HasDerivAt p (fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t)) t := hEL t

  have hw_deriv : HasDerivAt w (ξ_clm (deriv q t)) t :=
    ξ_clm.hasFDerivAt.comp_hasDerivAt t
      ((hq.differentiable (NeZero.ne 2)).differentiableAt.hasDerivAt)

  have hbilinear : HasDerivAt (fun s => B (p s) (w s))
      (B (p t) (ξ_clm (deriv q t)) +
       B (fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t)) (w t)) t := by
    have hp_within : HasDerivWithinAt p
        (fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t)) Set.univ t :=
      hp_deriv.hasDerivWithinAt
    have hw_within : HasDerivWithinAt w (ξ_clm (deriv q t)) Set.univ t :=
      hw_deriv.hasDerivWithinAt
    have h := ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := B)
      hp_within hw_within
    rwa [hasDerivWithinAt_univ] at h

  have hsimp_deriv :
      B (p t) (ξ_clm (deriv q t)) +
      B (fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t)) (w t) =
      fderiv ℝ (L.toFun (q t)) (deriv q t) (ξ_clm (deriv q t)) +
      fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t) (ξ_clm (q t)) := rfl
  rw [hsimp_deriv] at hbilinear

  have hinv := hInfInvar ξ hξ_skew (q t) (deriv q t)
  have hξ_clm_eq : ∀ (x : EuclideanSpace ℝ (Fin n)),
      ξ_clm x = e.symm (ξ.mulVec (e x)) := fun x => by
    simp [hξ_clm_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap']
  have hzero :
      fderiv ℝ (L.toFun (q t)) (deriv q t) (ξ_clm (deriv q t)) +
      fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t) (ξ_clm (q t)) = 0 := by
    rw [hξ_clm_eq (q t), hξ_clm_eq (deriv q t), add_comm]
    exact hinv
  rw [hzero] at hbilinear
  exact hbilinear

private lemma fderiv_pair_apply {F : ℝ × ℝ → ℝ} {x y h k : ℝ}
    (hF : DifferentiableAt ℝ F (x, y)) :
    fderiv ℝ F (x, y) (h, k) =
      deriv (fun x' => F (x', y)) x * h + deriv (fun y' => F (x, y')) y * k := by
  have hsplit : (h, k) = (h, (0 : ℝ)) + ((0 : ℝ), k) := by simp
  rw [hsplit, map_add]
  have hFd := hF.hasFDerivAt
  have hleft : HasFDerivAt (fun x' => F (x', y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x :=
    HasFDerivAt.comp x hFd (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  have hright : HasFDerivAt (fun y' => F (x, y'))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) y :=
    HasFDerivAt.comp y hFd (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  congr 1
  ·
    have : fderiv ℝ F (x, y) (h, (0 : ℝ)) =
        ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) h := by
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [this, ← hleft.fderiv, fderiv_apply_eq_deriv_mul]
  ·
    have : fderiv ℝ F (x, y) ((0 : ℝ), k) =
        ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) k := by
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [this, ← hright.fderiv, fderiv_apply_eq_deriv_mul]

private lemma hasDerivAt_pair_comp {F : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} {f' g' : ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (f t, g t))
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => F (f s, g s))
      (deriv (fun x => F (x, g t)) (f t) * f' + deriv (fun y => F (f t, y)) (g t) * g') t := by
  let fg : ℝ → ℝ × ℝ := fun s => (f s, g s)
  have hpair : HasDerivAt fg (f', g') t := hf.prodMk hg
  have hFat : HasFDerivAt F (fderiv ℝ F (fg t)) (fg t) := hF.hasFDerivAt
  have hchain := HasFDerivAt.comp_hasDerivAt (f := fg) (x := t) hFat hpair
  simp only [fg] at hchain
  rw [fderiv_pair_apply hF] at hchain
  exact hchain

private lemma energy_eq_deriv_form (L : AutonomousLagrangian ℝ) (q : ℝ → ℝ) (s : ℝ) :
    (fderiv ℝ (fun v => L.toFun (q s) v) (deriv q s)) (deriv q s)
    - L.toFun (q s) (deriv q s) =
    deriv (L.toFun (q s)) (deriv q s) * deriv q s
    - L.toFun (q s) (deriv q s) := by
  congr 1; exact fderiv_apply_eq_deriv_mul (L.toFun (q s)) (deriv q s) (deriv q s)

private lemma energy_deriv_zero_of_components
    (p v : ℝ → ℝ) (q : ℝ → ℝ)
    (L : AutonomousLagrangian ℝ) (t dp a : ℝ)
    (hp_d : HasDerivAt p dp t)
    (hv_d : HasDerivAt v a t)
    (hL_d : HasDerivAt (fun s => L.toFun (q s) (v s))
        (deriv (fun x => L.toFun x (v t)) (q t) * v t + p t * a) t)
    (hEL : dp = deriv (fun x => L.toFun x (v t)) (q t)) :
    HasDerivAt (fun s => p s * v s - L.toFun (q s) (v s)) 0 t := by
  have hpv := hp_d.mul hv_d
  have hsub := hpv.sub hL_d
  have hzero : dp * v t + p t * a -
      (deriv (fun x => L.toFun x (v t)) (q t) * v t + p t * a) = 0 := by
    rw [← hEL]; ring
  rw [hzero] at hsub
  exact hsub

theorem time_translation_implies_energy_conservation
    (L : AutonomousLagrangian ℝ) (q : ℝ → ℝ) (hEL : isEulerLagrange L q)
    (hq : ContDiff ℝ 2 q)
    (hL : ContDiff ℝ 2 (Function.uncurry L.toFun)) :
    ∀ t : ℝ,
      HasDerivAt (fun s =>
        (fderiv ℝ (fun v => L.toFun (q s) v) (deriv q s)) (deriv q s)
        - L.toFun (q s) (deriv q s)) 0 t := by
  intro t
  have hE_eq : (fun s =>
        (fderiv ℝ (fun v => L.toFun (q s) v) (deriv q s)) (deriv q s)
        - L.toFun (q s) (deriv q s)) =
      (fun s => deriv (L.toFun (q s)) (deriv q s) * deriv q s
        - L.toFun (q s) (deriv q s)) := by
    ext s; exact energy_eq_deriv_form L q s
  rw [hE_eq]
  set p : ℝ → ℝ := fun s => deriv (L.toFun (q s)) (deriv q s)
  set v : ℝ → ℝ := deriv q
  set dp : ℝ := deriv p t
  set a : ℝ := deriv v t
  exact energy_deriv_zero_of_components p v q L t dp a
    (by
      suffices h : DifferentiableAt ℝ p t from h.hasDerivAt
      set Φ := Function.uncurry L.toFun with hΦ_def
      have hΦ_diff : Differentiable ℝ Φ := hL.differentiable (NeZero.ne 2)
      have hp_eq : ∀ s, p s = fderiv ℝ Φ (q s, v s) (0, 1) := by
        intro s
        change deriv (L.toFun (q s)) (v s) = fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))
        rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)]
        have hright : HasFDerivAt (fun y' => Φ (q s, y'))
            ((fderiv ℝ Φ (q s, v s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) (v s) :=
          HasFDerivAt.comp (v s) (hΦ_diff.differentiableAt.hasFDerivAt)
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q s) (v s))
        rw [show (fun y' => Φ (q s, y')) = L.toFun (q s) from rfl] at hright
        rw [hright.fderiv]
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      have hfderiv_diff : Differentiable ℝ (fun p => fderiv ℝ Φ p ((0 : ℝ), (1 : ℝ))) :=
        ((contDiff_succ_iff_fderiv_apply.mp hL).2.2 ((0 : ℝ), (1 : ℝ))).differentiable
          one_ne_zero
      have hqv_diff : DifferentiableAt ℝ (fun s => ((q s, v s) : ℝ × ℝ)) t :=
        DifferentiableAt.prodMk
          ((hq.differentiable (NeZero.ne 2)).differentiableAt)
          ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := q)).mp hq
            |>.2.2.differentiable one_ne_zero t)
      have h_comp : DifferentiableAt ℝ
          (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) t :=
        hfderiv_diff.differentiableAt.comp t hqv_diff
      rwa [show (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) = p from
        funext (fun s => (hp_eq s).symm)] at h_comp
    )
    (by
      change HasDerivAt (deriv q) (deriv (deriv q) t) t
      have : Differentiable ℝ (deriv q) := by
        have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := q)).mp
        exact (h hq).2.2.differentiable one_ne_zero
      exact (this t).hasDerivAt
    )
    (by
      have hΦ : DifferentiableAt ℝ (Function.uncurry L.toFun) (q t, v t) :=
        (hL.differentiable (NeZero.ne 2)).differentiableAt
      have hq_d : HasDerivAt q (v t) t :=
        ((hq.differentiable (NeZero.ne 2)).differentiableAt).hasDerivAt
      have hv_d' : HasDerivAt v a t := by
        change HasDerivAt (deriv q) (deriv (deriv q) t) t
        exact ((contDiff_succ_iff_deriv.mp hq).2.2.differentiable one_ne_zero t).hasDerivAt
      exact hasDerivAt_pair_comp hΦ hq_d hv_d'
    )
    (hEL t)

end PhysProof

namespace PhysProof
assert_no_sorry NoetherCharge
assert_no_sorry noether_conservation
assert_no_sorry time_translation_implies_energy_conservation
assert_no_sorry translation_symmetry_implies_momentum_conservation
assert_no_sorry rotation_symmetry_implies_angular_momentum_conservation
end PhysProof
