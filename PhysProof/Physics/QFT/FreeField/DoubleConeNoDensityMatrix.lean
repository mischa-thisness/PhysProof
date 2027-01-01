import PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Double Cone Has No Density Matrix — Flat 4D massive free scalar double cone: no B(K) isomorphism and DensityOperatorOn K reproduce the vacuum; this does not define or prove infinite entropy. -/

namespace PhysProof.Physics.QFT.FreeField.DoubleConeNoDensityMatrix

open Filter Topology
open PhysProof.BoseFockSpace
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
open PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
open PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix

noncomputable section

universe u

private theorem regionVN_eq_regionVN_interior (m : ℝ) (hm : 0 < m) (O : Set MinkowskiSpace) :
    regionVN m hm O = regionVN m hm (interior O) := by
  apply congrArg PhysProof.Analysis.ModularTheory.BorelSpectralBridge.bicommutantVN
  apply le_antisymm
  · apply PhysProof.BoseFockSpace.segalLocalAlgebra_mono
    rintro v ⟨f, hf, rfl⟩
    refine ⟨f, ?_, rfl⟩
    have hopen : IsOpen (Function.support (f : PhysProof.PauliJordan.Position → ℝ)) :=
      isOpen_ne_fun f.continuous continuous_const
    have hsub : Function.support (f : PhysProof.PauliJordan.Position → ℝ) ⊆
        interior (WithLp.ofLp ⁻¹' O : Set PhysProof.PauliJordan.Position) :=
      interior_maximal hf hopen
    let hhomeo : PhysProof.PauliJordan.Position ≃ₜ MinkowskiSpace :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toHomeomorph
    have hint : interior (WithLp.ofLp ⁻¹' O : Set PhysProof.PauliJordan.Position) =
        WithLp.ofLp ⁻¹' interior O :=
      (hhomeo.preimage_interior O).symm
    exact hint ▸ hsub
  · exact PhysProof.FreeScalarLocalAlgebras.isotony m hm (Set.preimage_mono interior_subset)

private theorem commutator_bound_of_halfGraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : PhysProof.ModularTheory.BoundedRecovery.StandardModularData H)
    {x y : H →L[ℂ] H} (hx : x ∈ S.M) (hy : y ∈ S.M)
    {d : H} (hd : (x S.xi, d) ∈ S.D.halfGraph) :
    ‖inner ℂ S.xi ((x * y - y * x) S.xi)‖ ≤ 2 * ‖d - x S.xi‖ * ‖y‖ := by
  have hd_eq : d = S.J ((star x) S.xi) :=
    S.D.halfGraph_unique hd (S.core_halfGraph x hx)
  have hJ_norm : ‖(star x) S.xi - S.J (x S.xi)‖ = ‖d - x S.xi‖ := by
    have hsub : S.J (d - x S.xi) = (star x) S.xi - S.J (x S.xi) := by
      rw [map_sub, hd_eq, S.conjugation]
    rw [← hsub, S.J.norm_map]
  have hmid : inner ℂ (S.J (x S.xi)) (y S.xi) = inner ℂ ((star y) S.xi) d := by
    have hxstar : ((star x) S.xi, S.J (x S.xi)) ∈ S.D.halfGraph := by
      simpa only [star_star] using S.core_halfGraph (star x) (star_mem hx)
    have hsym := S.D.halfGraph_symmetric hxstar (S.core_halfGraph y hy)
    rw [hsym, hd_eq]
    have hflip := S.J_inner_flip (S.J ((star x) S.xi)) (S.J ((star y) S.xi))
    rw [S.conjugation, S.conjugation] at hflip
    exact hflip
  have hxy : inner ℂ S.xi ((x * y) S.xi) = inner ℂ ((star x) S.xi) (y S.xi) := by
    change inner ℂ S.xi (x (y S.xi)) = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hyx : inner ℂ S.xi ((y * x) S.xi) = inner ℂ ((star y) S.xi) (x S.xi) := by
    change inner ℂ S.xi (y (x S.xi)) = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hdecomp : inner ℂ S.xi ((x * y - y * x) S.xi) =
      inner ℂ ((star x) S.xi - S.J (x S.xi)) (y S.xi) +
        inner ℂ ((star y) S.xi) (d - x S.xi) := by
    change inner ℂ S.xi ((x * y) S.xi - (y * x) S.xi) = _
    rw [inner_sub_right, hxy, hyx, inner_sub_left, inner_sub_right, hmid]
    ring
  rw [hdecomp]
  have h1 : ‖inner ℂ ((star x) S.xi - S.J (x S.xi)) (y S.xi)‖ ≤ ‖d - x S.xi‖ * ‖y‖ := by
    calc ‖inner ℂ ((star x) S.xi - S.J (x S.xi)) (y S.xi)‖
        ≤ ‖(star x) S.xi - S.J (x S.xi)‖ * ‖y S.xi‖ := norm_inner_le_norm _ _
      _ = ‖d - x S.xi‖ * ‖y S.xi‖ := by rw [hJ_norm]
      _ ≤ ‖d - x S.xi‖ * (‖y‖ * ‖S.xi‖) :=
          mul_le_mul_of_nonneg_left (y.le_opNorm S.xi) (norm_nonneg _)
      _ = ‖d - x S.xi‖ * ‖y‖ := by rw [S.norm_xi, mul_one]
  have h2 : ‖inner ℂ ((star y) S.xi) (d - x S.xi)‖ ≤ ‖d - x S.xi‖ * ‖y‖ := by
    have hsy : ‖(star y) S.xi‖ ≤ ‖y‖ := by
      calc ‖(star y) S.xi‖ ≤ ‖star y‖ * ‖S.xi‖ := (star y).le_opNorm S.xi
        _ = ‖y‖ := by rw [norm_star, S.norm_xi, mul_one]
    calc ‖inner ℂ ((star y) S.xi) (d - x S.xi)‖
        ≤ ‖(star y) S.xi‖ * ‖d - x S.xi‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * ‖d - x S.xi‖ := mul_le_mul_of_nonneg_right hsy (norm_nonneg _)
      _ = ‖d - x S.xi‖ * ‖y‖ := mul_comm _ _
  exact (norm_add_le _ _).trans (by linarith)

theorem doubleCone_no_density_matrix_of_wedge_almost_fixed_unitaries
    (m : ℝ) (hm : 0 < m) (g : PoincareCover) (O : Set MinkowskiSpace)
    (hOW : interior O ⊆ poincareActOnRegion g rightRindlerWedge)
    (c : ℂ) (hc : ‖c‖ < 1)
    (x : ℕ → ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hx_mem : ∀ n, x n ∈ regionVN m hm O)
    (hx_iso : ∀ n, star (x n) * x n = 1)
    (d : ℕ → ScalarFockSpace m hm)
    (hd : ∀ n, (x n (vacuum (OneParticleSpace m hm)), d n) ∈
      (poincareWedgeStandardModularData m hm g).D.halfGraph)
    (hd_lim : Tendsto (fun n => ‖d n - x n (vacuum (OneParticleSpace m hm))‖) atTop (𝓝 0))
    (hweak : ∀ y : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      y ∈ regionVN m hm O →
      Tendsto (fun n => inner ℂ (vacuum (OneParticleSpace m hm))
          ((x n * y) (vacuum (OneParticleSpace m hm))))
        atTop (𝓝 (c * inner ℂ (vacuum (OneParticleSpace m hm))
          (y (vacuum (OneParticleSpace m hm)))))) :
    (∀ (n : ℕ) (y : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      y ∈ regionVN m hm O →
      ‖inner ℂ (vacuum (OneParticleSpace m hm))
        ((x n * y - y * x n) (vacuum (OneParticleSpace m hm)))‖ ≤
        2 * ‖d n - x n (vacuum (OneParticleSpace m hm))‖ * ‖y‖) ∧
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (regionVN m hm O).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ a : (regionVN m hm O).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π a) := by
  have hle : regionVN m hm O ≤ (poincareWedgeStandardModularData m hm g).M := by
    rw [regionVN_eq_regionVN_interior m hm O]
    exact PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity.bicommutantVN_regionAlgebra_mono
      m hm hOW
  have hcomm : ∀ (n : ℕ) (y : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      y ∈ regionVN m hm O →
      ‖inner ℂ (vacuum (OneParticleSpace m hm))
        ((x n * y - y * x n) (vacuum (OneParticleSpace m hm)))‖ ≤
        2 * ‖d n - x n (vacuum (OneParticleSpace m hm))‖ * ‖y‖ :=
    fun n y hy => commutator_bound_of_halfGraph (poincareWedgeStandardModularData m hm g)
      (hle (hx_mem n)) (hle hy) (hd n)
  refine ⟨hcomm, ?_⟩
  have hε : Tendsto (fun n => 2 * ‖d n - x n (vacuum (OneParticleSpace m hm))‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd_lim.const_mul (2 : ℝ)
  exact no_density_operator_of_almost_central_unitaries
    (regionVN m hm O).toStarSubalgebra (vacuum (OneParticleSpace m hm)) c hc
    x hx_mem hx_iso (fun n => 2 * ‖d n - x n (vacuum (OneParticleSpace m hm))‖) hε hcomm hweak

private theorem lorentzAction_sl2c_eq_fromHermitian2 (A : SL2C) (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz A) x = fromHermitian2 (sl2cAct A (toHermitian2 x)) := by
  have hto_add : ∀ y z : MinkowskiSpace,
      toHermitian2 (y + z) = toHermitian2 y + toHermitian2 z := fun y z => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [toHermitian2, Complex.ofReal_add, add_mul] <;> ring
  have hto_smul : ∀ (r : ℝ) (y : MinkowskiSpace),
      toHermitian2 (r • y) = (r : ℂ) • toHermitian2 y := fun r y => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [toHermitian2, Complex.ofReal_mul] <;> ring
  have hfrom_add : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      fromHermitian2 (X + Y) = fromHermitian2 X + fromHermitian2 Y := fun X Y => by
    ext i; fin_cases i <;>
      simp [fromHermitian2, Complex.add_re, Complex.add_im] <;> ring
  have hfrom_smul : ∀ (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      fromHermitian2 ((r : ℂ) • X) = r • fromHermitian2 X := fun r X => by
    ext i; fin_cases i <;>
      simp [fromHermitian2, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hact_add : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      sl2cAct A (X + Y) = sl2cAct A X + sl2cAct A Y := fun X Y => by
    simp [sl2cAct, mul_add, add_mul]
  have hact_smul : ∀ (r : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      sl2cAct A (r • X) = r • sl2cAct A X := fun r X => by
    simp only [sl2cAct, Matrix.mul_smul, smul_mul_assoc]
  let e : Fin 4 → MinkowskiSpace := fun ν j => if j = ν then 1 else 0
  have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := by
    ext j; fin_cases j <;> simp [e]
  ext μ
  change (sl2cToLorentzMatrix A).mulVec x μ = fromHermitian2 (sl2cAct A (toHermitian2 x)) μ
  conv_rhs => rw [hx]
  rw [hto_add, hto_add, hto_add, hto_smul, hto_smul, hto_smul, hto_smul,
    hact_add, hact_add, hact_add, hact_smul, hact_smul, hact_smul, hact_smul,
    hfrom_add, hfrom_add, hfrom_add, hfrom_smul, hfrom_smul, hfrom_smul, hfrom_smul]
  simp only [Matrix.mulVec, dotProduct, sl2cToLorentzMatrix, Matrix.of_apply, Fin.sum_univ_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  ring

private theorem lorentzInner_lorentzAction (Λ : RestrictedLorentzGroup) (x : MinkowskiSpace) :
    lorentzInner (lorentzAction Λ x) (lorentzAction Λ x) = lorentzInner x x := by
  unfold lorentzInner lorentzAction
  let M : Matrix (Fin 4) (Fin 4) ℝ := Λ.val
  have hM : M.transpose * minkowskiMetric * M = minkowskiMetric := Λ.prop.1
  calc minkowskiMetric.mulVec (M.mulVec x) ⬝ᵥ M.mulVec x
      = Matrix.vecMul (minkowskiMetric.mulVec (M.mulVec x)) M ⬝ᵥ x :=
        Matrix.dotProduct_mulVec (minkowskiMetric.mulVec (M.mulVec x)) M x
    _ = M.transpose.mulVec (minkowskiMetric.mulVec (M.mulVec x)) ⬝ᵥ x := by
        rw [Matrix.mulVec_transpose]
    _ = (M.transpose * minkowskiMetric * M).mulVec x ⬝ᵥ x := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = minkowskiMetric.mulVec x ⬝ᵥ x := by rw [hM]

private theorem hermitian_quadForm_nonneg (w : MinkowskiSpace) (hw0 : 0 ≤ w 0)
    (hwl : lorentzInner w w ≤ 0) (z₀ z₁ : ℂ) :
    0 ≤ ((z₀ * toHermitian2 w 0 0 + z₁ * toHermitian2 w 1 0) * star z₀ +
      (z₀ * toHermitian2 w 0 1 + z₁ * toHermitian2 w 1 1) * star z₁).re := by
  rw [lorentzInner_self_eq] at hwl
  let S : ℝ := z₀.re ^ 2 + z₀.im ^ 2 + (z₁.re ^ 2 + z₁.im ^ 2)
  let X : ℝ := z₀.re ^ 2 + z₀.im ^ 2 - (z₁.re ^ 2 + z₁.im ^ 2)
  let Y : ℝ := 2 * (z₀.re * z₁.re + z₀.im * z₁.im)
  let Z : ℝ := 2 * (z₀.im * z₁.re - z₀.re * z₁.im)
  have hbloch : X ^ 2 + Y ^ 2 + Z ^ 2 = S ^ 2 := by
    dsimp only [S, X, Y, Z]; ring
  have hcs : (w 3 * X + w 1 * Y + w 2 * Z) ^ 2 ≤
      (w 3 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) := by
    nlinarith [sq_nonneg (w 3 * Y - w 1 * X), sq_nonneg (w 3 * Z - w 2 * X),
      sq_nonneg (w 1 * Z - w 2 * Y)]
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hsq : (w 3 * X + w 1 * Y + w 2 * Z) ^ 2 ≤ (w 0 * S) ^ 2 := by
    rw [hbloch] at hcs
    have hsp : w 3 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ w 0 ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hsp (sq_nonneg S)
    linarith [mul_pow (w 0) S 2]
  have hbound : -(w 0 * S) ≤ w 3 * X + w 1 * Y + w 2 * Z := by
    nlinarith [mul_nonneg hw0 hS_nn, sq_nonneg (w 3 * X + w 1 * Y + w 2 * Z + w 0 * S)]
  have hexpr : ((z₀ * toHermitian2 w 0 0 + z₁ * toHermitian2 w 1 0) * star z₀ +
      (z₀ * toHermitian2 w 0 1 + z₁ * toHermitian2 w 1 1) * star z₁).re =
      w 0 * S + (w 3 * X + w 1 * Y + w 2 * Z) := by
    simp only [toHermitian2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    dsimp only [S, X, Y, Z]
    ring
  rw [hexpr]
  linarith

private theorem lorentzAction_preserves_future_causal (B : SL2C) (w : MinkowskiSpace)
    (hw0 : 0 ≤ w 0) (hwl : lorentzInner w w ≤ 0) :
    0 ≤ lorentzAction (sl2c_to_lorentz B) w 0 := by
  rw [lorentzAction_sl2c_eq_fromHermitian2]
  change 0 ≤ (sl2cAct B (toHermitian2 w) 0 0).re / 2 + (sl2cAct B (toHermitian2 w) 1 1).re / 2
  have hrow (i : Fin 2) : 0 ≤ (sl2cAct B (toHermitian2 w) i i).re := by
    have heq : sl2cAct B (toHermitian2 w) i i =
        (B.val i 0 * toHermitian2 w 0 0 + B.val i 1 * toHermitian2 w 1 0) * star (B.val i 0) +
          (B.val i 0 * toHermitian2 w 0 1 + B.val i 1 * toHermitian2 w 1 1) * star (B.val i 1) := by
      simp only [sl2cAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [heq]
    exact hermitian_quadForm_nonneg w hw0 hwl (B.val i 0) (B.val i 1)
  linarith [hrow 0, hrow 1]

private def futureBoostSL2C (u : MinkowskiSpace) (hu0 : 0 < u 0)
    (hul : lorentzInner u u = -1) : SL2C :=
  let s : ℝ := Real.sqrt (2 * (u 0 + 1))
  ⟨((s⁻¹ : ℝ) : ℂ) • (toHermitian2 u + 1), by
    have hu0_ge : 1 ≤ u 0 := by
      rw [lorentzInner_self_eq] at hul
      have hsq : 1 ≤ u 0 ^ 2 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
      nlinarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 2 * (u 0 + 1) := Real.sq_sqrt (by linarith)
    have hlu : u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 - u 3 ^ 2 = 1 := by
      rw [lorentzInner_self_eq] at hul; linarith
    rw [Matrix.det_fin_two]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, toHermitian2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, ite_true, Fin.reduceEq, ite_false, smul_eq_mul, add_zero]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.sub_im, Complex.mul_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, mul_one,
        zero_sub]
      have hne : s ≠ 0 := hs_pos.ne'
      field_simp [hne]
      nlinarith [hs_sq, hlu]
    · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.sub_re, Complex.mul_re,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, mul_one,
        zero_sub]
      ring⟩

private theorem lorentzAction_futureBoostSL2C_e0 (u : MinkowskiSpace) (hu0 : 0 < u 0)
    (hul : lorentzInner u u = -1) :
    lorentzAction (sl2c_to_lorentz (futureBoostSL2C u hu0 hul)) ![1, 0, 0, 0] = u := by
  rw [lorentzAction_sl2c_eq_fromHermitian2]
  have h1 : toHermitian2 (![1, 0, 0, 0] : MinkowskiSpace) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toHermitian2]
  rw [h1]
  have hact : sl2cAct (futureBoostSL2C u hu0 hul) 1 = toHermitian2 u := by
    let H : Matrix (Fin 2) (Fin 2) ℂ := toHermitian2 u
    let s : ℝ := Real.sqrt (2 * (u 0 + 1))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 2 * (u 0 + 1) := Real.sq_sqrt (by linarith)
    have hlu : u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 - u 3 ^ 2 = 1 := by
      rw [lorentzInner_self_eq] at hul; linarith
    have hH_herm : H.conjTranspose = H := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        ( simp only [H, toHermitian2, Matrix.conjTranspose_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            RCLike.star_def]
          apply Complex.ext <;>
            simp [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im] )
    have hH_sq : H * H = (2 * (u 0 : ℂ)) • H - 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        ( simp only [H, toHermitian2, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, Fin.reduceEq,
            ite_false, smul_eq_mul]
          apply Complex.ext <;>
            simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
            nlinarith [hlu] )
    have hA_herm : (futureBoostSL2C u hu0 hul).val.conjTranspose =
        (futureBoostSL2C u hu0 hul).val := by
      change (((s⁻¹ : ℝ) : ℂ) • (H + 1)).conjTranspose = ((s⁻¹ : ℝ) : ℂ) • (H + 1)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hH_herm, Matrix.conjTranspose_one]
      simp
    have hsq_add : (H + 1) * (H + 1) = (((2 * (u 0 + 1) : ℝ) : ℂ)) • H := by
      rw [mul_add, add_mul, add_mul, mul_one, one_mul, hH_sq]
      ext i j
      simp [Matrix.one_apply]
      ring
    have hcoef : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * ((2 * (u 0 + 1) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      have hne : s ≠ 0 := hs_pos.ne'
      field_simp [hne]
      linarith [hs_sq]
    change (futureBoostSL2C u hu0 hul).val * 1 * (futureBoostSL2C u hu0 hul).val.conjTranspose = H
    rw [Matrix.mul_one, hA_herm]
    change (((s⁻¹ : ℝ) : ℂ) • (H + 1)) * (((s⁻¹ : ℝ) : ℂ) • (H + 1)) = H
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq_add, smul_smul, smul_smul, hcoef, one_smul]
  rw [hact, fromHermitian2_toHermitian2]

private theorem lorentzAction_sub (Λ : RestrictedLorentzGroup) (x y : MinkowskiSpace) :
    lorentzAction Λ (x - y) = lorentzAction Λ x - lorentzAction Λ y :=
  Matrix.mulVec_sub Λ.val x y

private theorem lorentzAction_mul_inv (A : SL2C) (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz A) (lorentzAction (sl2c_to_lorentz A⁻¹) x) = x := by
  change (sl2c_to_lorentz A).val.mulVec ((sl2c_to_lorentz A⁻¹).val.mulVec x) = x
  rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, ← map_mul, mul_inv_cancel,
    map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

private theorem lorentzAction_inv_mul (A : SL2C) (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz A⁻¹) (lorentzAction (sl2c_to_lorentz A) x) = x := by
  change (sl2c_to_lorentz A⁻¹).val.mulVec ((sl2c_to_lorentz A).val.mulVec x) = x
  rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, ← map_mul, inv_mul_cancel,
    map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

private theorem doubleCone_eq_poincareActOnRegion_std (a b : MinkowskiSpace)
    (ht : a 0 < b 0) (htl : lorentzInner (b - a) (b - a) < 0) :
    ∃ (R : ℝ) (g : PoincareCover), 0 < R ∧
      poincareActOnRegion g (DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0]) = DoubleCone a b := by
  let τ : ℝ := Real.sqrt (-lorentzInner (b - a) (b - a))
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by linarith)
  have hτ_sq : τ ^ 2 = -lorentzInner (b - a) (b - a) := Real.sq_sqrt (by linarith)
  let R : ℝ := τ / 2
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let u : MinkowskiSpace := τ⁻¹ • (b - a)
  have hu0 : 0 < u 0 := mul_pos (inv_pos.mpr hτ_pos) (sub_pos.mpr ht)
  have hul : lorentzInner u u = -1 := by
    rw [lorentzInner_self_eq]
    have hba := lorentzInner_self_eq (b - a)
    simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow]
    have hne : τ ≠ 0 := hτ_pos.ne'
    have h1 : -(τ⁻¹ ^ 2 * (b - a) 0 ^ 2) + τ⁻¹ ^ 2 * (b - a) 1 ^ 2 +
        τ⁻¹ ^ 2 * (b - a) 2 ^ 2 + τ⁻¹ ^ 2 * (b - a) 3 ^ 2 =
        (τ ^ 2)⁻¹ * lorentzInner (b - a) (b - a) := by
      rw [hba]; ring
    rw [h1, hτ_sq]
    have hneL : lorentzInner (b - a) (b - a) ≠ 0 := htl.ne
    field_simp [hneL]
  obtain ⟨A, hΛe0⟩ : ∃ A : SL2C, lorentzAction (sl2c_to_lorentz A) ![1, 0, 0, 0] = u :=
    ⟨futureBoostSL2C u hu0 hul, lorentzAction_futureBoostSL2C_e0 u hu0 hul⟩
  let Λ : RestrictedLorentzGroup := sl2c_to_lorentz A
  let c : MinkowskiSpace := (1 / 2 : ℝ) • (a + b)
  let shift : MinkowskiSpace := c - lorentzAction Λ ![0, R, 0, 0]
  let g : PoincareCover := (shift, A)
  have hact_lin (v w : MinkowskiSpace) :
      lorentzAction Λ (v - w) = lorentzAction Λ v - lorentzAction Λ w :=
    Matrix.mulVec_sub Λ.val v w
  have hact_smul (r : ℝ) (v : MinkowskiSpace) :
      lorentzAction Λ (r • v) = r • lorentzAction Λ v :=
    Matrix.mulVec_smul Λ.val r v
  have hga : lorentzAction Λ ![-R, R, 0, 0] + shift = a := by
    have hvec : (![-R, R, 0, 0] : MinkowskiSpace) - ![0, R, 0, 0] = (-R) • ![1, 0, 0, 0] := by
      ext i; fin_cases i <;> simp
    have heq : lorentzAction Λ ![-R, R, 0, 0] + shift =
        c + lorentzAction Λ (![-R, R, 0, 0] - ![0, R, 0, 0]) := by
      dsimp only [shift]; rw [hact_lin]; abel
    rw [heq, hvec, hact_smul, hΛe0]
    ext i
    simp only [c, u, R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hne : τ ≠ 0 := hτ_pos.ne'
    field_simp [hne]
    ring
  have hgb : lorentzAction Λ ![R, R, 0, 0] + shift = b := by
    have hvec : (![R, R, 0, 0] : MinkowskiSpace) - ![0, R, 0, 0] = R • ![1, 0, 0, 0] := by
      ext i; fin_cases i <;> simp
    have heq : lorentzAction Λ ![R, R, 0, 0] + shift =
        c + lorentzAction Λ (![R, R, 0, 0] - ![0, R, 0, 0]) := by
      dsimp only [shift]; rw [hact_lin]; abel
    rw [heq, hvec, hact_smul, hΛe0]
    ext i
    simp only [c, u, R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hne : τ ≠ 0 := hτ_pos.ne'
    field_simp [hne]
    ring
  refine ⟨R, g, hR_pos, ?_⟩
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩
    change (a 0 ≤ (lorentzAction Λ w + shift) 0 ∧
        lorentzInner ((lorentzAction Λ w + shift) - a) ((lorentzAction Λ w + shift) - a) ≤ 0 ∧
        (lorentzAction Λ w + shift) 0 ≤ b 0 ∧
        lorentzInner (b - (lorentzAction Λ w + shift)) (b - (lorentzAction Λ w + shift)) ≤ 0)
    have hsubA : (lorentzAction Λ w + shift) - a = lorentzAction Λ (w - ![-R, R, 0, 0]) := by
      rw [← hga, hact_lin]; abel
    have hsubB : b - (lorentzAction Λ w + shift) = lorentzAction Λ (![R, R, 0, 0] - w) := by
      rw [← hgb, hact_lin]; abel
    have h0A : 0 ≤ (w - ![-R, R, 0, 0]) 0 := by
      simp only [Matrix.cons_val_zero] at hw1
      simp only [Pi.sub_apply, Matrix.cons_val_zero, sub_neg_eq_add]
      linarith
    have h0B : 0 ≤ (![R, R, 0, 0] - w) 0 := by
      simp only [Matrix.cons_val_zero] at hw3
      simp only [Pi.sub_apply, Matrix.cons_val_zero]
      linarith
    have hfA := lorentzAction_preserves_future_causal A (w - ![-R, R, 0, 0]) h0A hw2
    have hfB := lorentzAction_preserves_future_causal A (![R, R, 0, 0] - w) h0B hw4
    rw [← hsubA] at hfA
    rw [← hsubB] at hfB
    refine ⟨by simpa only [Pi.sub_apply, sub_nonneg] using hfA, ?_,
      by simpa only [Pi.sub_apply, sub_nonneg] using hfB, ?_⟩
    · rw [hsubA, lorentzInner_lorentzAction]; exact hw2
    · rw [hsubB, lorentzInner_lorentzAction]; exact hw4
  · rintro ⟨hz1, hz2, hz3, hz4⟩
    let w : MinkowskiSpace := lorentzAction (sl2c_to_lorentz A⁻¹) (z - shift)
    have hΛw : lorentzAction Λ w + shift = z := by
      dsimp only [w, Λ]
      rw [lorentzAction_mul_inv, sub_add_cancel]
    refine ⟨w, ?_, hΛw⟩
    have hsubA : w - ![-R, R, 0, 0] = lorentzAction (sl2c_to_lorentz A⁻¹) (z - a) := by
      have ha' : lorentzAction (sl2c_to_lorentz A⁻¹) (a - shift) = ![-R, R, 0, 0] := by
        rw [← hga, add_sub_cancel_right]
        exact lorentzAction_inv_mul A ![-R, R, 0, 0]
      rw [← ha', ← lorentzAction_sub]
      congr 1
      abel
    have hsubB : ![R, R, 0, 0] - w = lorentzAction (sl2c_to_lorentz A⁻¹) (b - z) := by
      have hb' : lorentzAction (sl2c_to_lorentz A⁻¹) (b - shift) = ![R, R, 0, 0] := by
        rw [← hgb, add_sub_cancel_right]
        exact lorentzAction_inv_mul A ![R, R, 0, 0]
      rw [← hb', ← lorentzAction_sub]
      congr 1
      abel
    have hfA := lorentzAction_preserves_future_causal A⁻¹ (z - a) (sub_nonneg.mpr hz1) hz2
    have hfB := lorentzAction_preserves_future_causal A⁻¹ (b - z) (sub_nonneg.mpr hz3) hz4
    rw [← hsubA] at hfA
    rw [← hsubB] at hfB
    refine ⟨by simpa only [Pi.sub_apply, sub_nonneg] using hfA, ?_,
      by simpa only [Pi.sub_apply, sub_nonneg] using hfB, ?_⟩
    · rw [hsubA, lorentzInner_lorentzAction]; exact hz2
    · rw [hsubB, lorentzInner_lorentzAction]; exact hz4

private theorem interior_stdDoubleCone_subset_rightRindlerWedge (R : ℝ) :
    interior (DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0]) ⊆ rightRindlerWedge := by
  have hle_wedge : ∀ z ∈ DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0], |z 0| ≤ z 1 := by
    rintro z ⟨h1, h2, h3, h4⟩
    rw [lorentzInner_self_eq] at h2 h4
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_neg_eq_add, sub_zero,
      zero_sub, neg_sq] at h1 h2 h3 h4
    have hsq1 : (z 1 - R) ^ 2 ≤ (z 0 + R) ^ 2 := by
      nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    have hsq2 : (R - z 1) ^ 2 ≤ (R - z 0) ^ 2 := by
      nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    have ha : -z 0 ≤ z 1 := by nlinarith [sq_nonneg (z 1 + z 0)]
    have hb : z 0 ≤ z 1 := by nlinarith [sq_nonneg (z 1 - z 0)]
    exact abs_le.mpr ⟨by linarith, hb⟩
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let z' : MinkowskiSpace := z - ![0, ε / 2, 0, 0]
  have hz' : z' ∈ DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0] := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z' - z = -![0, ε / 2, 0, 0] := by dsimp only [z']; abel
    rw [hdiff, norm_neg, pi_norm_lt_iff hε]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos hε, hε]
  have hle := hle_wedge z' hz'
  change |z 0| < z 1
  simp only [z', Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hle
  linarith

private theorem regionVN_poincare_conj (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (S : Set MinkowskiSpace) :
    regionVN m hm (poincareActOnRegion g S) =
      PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy.conjVonNeumannAlgebra
        (PhysProof.FreeScalarLocalAlgebras.poincareFockEquiv m hm g) (regionVN m hm S) := by
  let V := PhysProof.FreeScalarLocalAlgebras.poincareFockEquiv m hm g
  have hreg : (PhysProof.FreeScalarVacuumAlgebraNet.regionAlgebra m hm
        (poincareActOnRegion g S) :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      V.conjStarAlgEquiv '' (PhysProof.FreeScalarVacuumAlgebraNet.regionAlgebra m hm S :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    have hcov := PhysProof.FreeScalarLocalAlgebras.covariance m hm g (WithLp.ofLp ⁻¹' S)
    rw [PhysProof.FreeScalarVacuumAlgebraNet.poincareRegion_preimage] at hcov
    exact (congrArg (fun A : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) =>
      (A : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))) hcov).symm
  have hcent (K : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :
      V.conjStarAlgEquiv '' Set.centralizer K = Set.centralizer (V.conjStarAlgEquiv '' K) := by
    ext T
    constructor
    · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, ha b hb]
    · intro hT
      refine ⟨V.conjStarAlgEquiv.symm T, ?_, V.conjStarAlgEquiv.apply_symm_apply T⟩
      intro b hb
      have h1 := hT (V.conjStarAlgEquiv b) ⟨b, hb, rfl⟩
      have h2 := congrArg V.conjStarAlgEquiv.symm h1
      simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using h2
  ext A
  change A ∈ Set.centralizer (Set.centralizer
      (PhysProof.FreeScalarVacuumAlgebraNet.regionAlgebra m hm (poincareActOnRegion g S) :
        Set _)) ↔
    A ∈ V.conjStarAlgEquiv '' Set.centralizer (Set.centralizer
      (PhysProof.FreeScalarVacuumAlgebraNet.regionAlgebra m hm S : Set _))
  rw [hreg, ← hcent, ← hcent]

private theorem no_density_matrix_of_poincare_equiv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (S : Set MinkowskiSpace)
    (hno : ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (regionVN m hm S).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ x : (regionVN m hm S).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π x)) :
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (regionVN m hm (poincareActOnRegion g S)).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ x : (regionVN m hm (poincareActOnRegion g S)).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π x) := by
  rintro ⟨K, h1, h2, h3, ρ, π, hπ⟩
  let V := PhysProof.FreeScalarLocalAlgebras.poincareFockEquiv m hm g
  have hVN := regionVN_poincare_conj m hm g S
  let φ : (regionVN m hm S).toStarSubalgebra ≃⋆ₐ[ℂ]
      (regionVN m hm (poincareActOnRegion g S)).toStarSubalgebra :=
    { toFun := fun a => ⟨V.conjStarAlgEquiv a.val, by
        rw [hVN]
        exact (PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy.mem_conjVonNeumannAlgebra_iff
          V (regionVN m hm S) _).mpr
          (by
            rw [StarAlgEquiv.symm_apply_apply]
            exact a.property)⟩
      invFun := fun b => ⟨V.conjStarAlgEquiv.symm b.val, by
        have hb : b.val ∈
            PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy.conjVonNeumannAlgebra V
              (regionVN m hm S) := hVN ▸ b.property
        exact (PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy.mem_conjVonNeumannAlgebra_iff
          V (regionVN m hm S) _).mp hb⟩
      left_inv := fun a => Subtype.ext (V.conjStarAlgEquiv.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (V.conjStarAlgEquiv.apply_symm_apply b.val)
      map_mul' := fun a b => Subtype.ext (map_mul V.conjStarAlgEquiv a.val b.val)
      map_add' := fun a b => Subtype.ext (map_add V.conjStarAlgEquiv a.val b.val)
      map_smul' := fun c a => Subtype.ext (map_smul V.conjStarAlgEquiv c a.val)
      map_star' := fun a => Subtype.ext (map_star V.conjStarAlgEquiv a.val) }
  refine hno ⟨K, h1, h2, h3, ρ, φ.trans π, fun a => ?_⟩
  change _ = operatorTrace (ρ.op * π (φ a))
  rw [← hπ (φ a)]
  change inner ℂ (vacuum (OneParticleSpace m hm))
      ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) (vacuum (OneParticleSpace m hm))) =
    inner ℂ (vacuum (OneParticleSpace m hm))
      (V ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
        (V.symm (vacuum (OneParticleSpace m hm)))))
  have hvac1 : V.symm (vacuum (OneParticleSpace m hm)) = vacuum (OneParticleSpace m hm) :=
    secondQuantization_vacuum (h := OneParticleSpace m hm) _
  have hvac2 : V (vacuum (OneParticleSpace m hm)) = vacuum (OneParticleSpace m hm) :=
    secondQuantization_vacuum (h := OneParticleSpace m hm) _
  rw [hvac1]
  have hinner := (V.inner_map_map (vacuum (OneParticleSpace m hm))
    ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (vacuum (OneParticleSpace m hm)))).symm
  rwa [hvac2] at hinner

private theorem integral_two_one_sub_cos_Icc {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    0 ≤ (∫ t : ℝ, 2 * (1 - Real.cos (t * u)) ∂(MeasureTheory.volume.restrict (Set.Icc 0 (2 / δ)))) ∧
    (δ < |u| → 2 / δ ≤ ∫ t : ℝ, 2 * (1 - Real.cos (t * u))
      ∂(MeasureTheory.volume.restrict (Set.Icc 0 (2 / δ)))) := by
  let T : ℝ := 2 / δ
  have hT_pos : 0 < T := div_pos two_pos hδ
  have hnn : 0 ≤ ∫ t : ℝ, 2 * (1 - Real.cos (t * u))
      ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
    MeasureTheory.integral_nonneg fun t => by
      change 0 ≤ 2 * (1 - Real.cos (t * u))
      have := (abs_le.mp (Real.abs_cos_le_one (t * u))).2
      linarith
  refine ⟨hnn, fun hu => ?_⟩
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, abs_zero] at hu; linarith
  have heq_ii : ∫ t : ℝ, 2 * (1 - Real.cos (t * u))
        ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)) =
      ∫ t in (0 : ℝ)..T, 2 * (1 - Real.cos (t * u)) := by
    rw [intervalIntegral.integral_of_le hT_pos.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq_ii]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ => 2 * (s - Real.sin (s * u) / u))
        (2 * (1 - Real.cos (t * u))) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => s * u) u t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const u
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * u) / u) (Real.cos (t * u)) t := by
      have hs := (Real.hasDerivAt_sin (t * u)).comp t h1
      have hd := hs.div_const u
      exact hd.congr_deriv (mul_div_cancel_right₀ _ hu_ne)
    exact ((hasDerivAt_id' t).sub h2).const_mul 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun s : ℝ => 2 * (1 - Real.cos (s * u)))).intervalIntegrable _ _)
  rw [hftc]
  simp only [zero_mul, Real.sin_zero, zero_div, sub_zero, mul_zero]
  have hsin : |Real.sin (T * u) / u| ≤ T / 2 := by
    rw [abs_div]
    calc |Real.sin (T * u)| / |u| ≤ 1 / |u| :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg u)
      _ ≤ 1 / δ := one_div_le_one_div_of_le hδ hu.le
      _ = T / 2 := by dsimp only [T]; ring
  linarith [(abs_le.mp hsin).2]

private theorem halfGraph_norm_sub_le_of_unitary_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : PhysProof.BorelPVM H)
    {ψ d : H}
    (hd : (ψ, d) ∈
      (PhysProof.Analysis.ModularTheory.BorelSpectralBridge.borelRealSpectralCalculus E).halfGraph)
    (hnorm : ‖d‖ = ‖ψ‖) {δ M : ℝ} (hδ : 0 < δ)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) (2 / δ),
      ‖(PhysProof.Analysis.ModularTheory.BorelSpectralBridge.borelRealSpectralCalculus E).unitary
        t ψ - ψ‖ ≤ M) :
    ‖d - ψ‖ ^ 2 ≤ δ * ‖ψ‖ ^ 2 + 2 * M ^ 2 := by
  let D := PhysProof.Analysis.ModularTheory.BorelSpectralBridge.borelRealSpectralCalculus E
  let μ : MeasureTheory.Measure ℝ := PhysProof.BorelPVM.scalarPVMMeasureB E ψ
  let T : ℝ := 2 / δ
  have hT_pos : 0 < T := div_pos two_pos hδ
  have hnorm_U (t : ℝ) :
      ‖D.unitary t ψ - ψ‖ ^ 2 = ∫ u : ℝ, 2 * (1 - Real.cos (t * u)) ∂μ := by
    let g : ℝ → ℂ := fun u =>
      PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t u - 1
    have hmg : Measurable g :=
      ((PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t).continuous.sub
        continuous_const).measurable
    have hbg : ∀ u : ℝ, ‖g u‖ ≤ 2 := fun u => by
      calc ‖PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t u - 1‖
          ≤ ‖PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t u‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := by
            have h1 : ‖PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t u‖ = 1 := by
              change ‖Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)‖ = 1
              simp [Complex.norm_exp]
            rw [h1, norm_one]
        _ = 2 := by norm_num
    have hop : D.unitary t ψ - ψ = PhysProof.BorelPVM.offDiagOpB E g hmg hbg ψ := by
      have h1 : (1 : H →L[ℂ] H) =
          PhysProof.BorelPVM.offDiagOpB E (fun _ => (1 : ℂ)) measurable_const
            (C := 1) (fun _ => by simp) :=
        (PhysProof.BorelPVM.offDiagOpB_one E measurable_const (C := 1) (fun _ => by simp)).symm
      have hsub := PhysProof.BorelPVM.offDiagOpB_sub E
        (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t)
        (fun _ => (1 : ℂ))
        (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t).continuous.measurable
        (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t).norm_coe_le_norm
        measurable_const (show ∀ _u : ℝ, ‖(1 : ℂ)‖ ≤ (1 : ℝ) from fun _ => by simp) hmg hbg
      have := congrArg (fun L : H →L[ℂ] H => L ψ) hsub
      rw [← h1] at this
      exact this.symm
    rw [hop, PhysProof.BorelPVM.norm_offDiagOpB_apply_sq E g hmg hbg ψ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change ‖Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos (t * u))
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.one_im, mul_zero, sub_zero, add_zero,
      mul_one]
    nlinarith [Real.cos_sq_add_sin_sq (t * u)]
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc 0 T)
  have hν_fin : MeasureTheory.IsFiniteMeasure ν :=
    ⟨by
      dsimp only [ν]
      rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
  have hF_int : MeasureTheory.Integrable
      (Function.uncurry fun t u : ℝ => 2 * (1 - Real.cos (t * u))) (ν.prod μ) := by
    refine (MeasureTheory.integrable_const (4 : ℝ)).mono'
      (by fun_prop : Continuous
        (Function.uncurry fun t u : ℝ => 2 * (1 - Real.cos (t * u)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hc := Real.abs_cos_le_one (p.1 * p.2)
    have h1 := abs_le.mp hc
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hLHS_le : ∫ t : ℝ, (∫ u : ℝ, 2 * (1 - Real.cos (t * u)) ∂μ) ∂ν ≤ T * M ^ 2 := by
    have hle_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ u : ℝ, 2 * (1 - Real.cos (t * u)) ∂μ ≤ M ^ 2 := fun t ht => by
      rw [← hnorm_U t]
      exact pow_le_pow_left₀ (norm_nonneg _) (hU t ht) 2
    have h1 : ∫ t : ℝ, (∫ u : ℝ, 2 * (1 - Real.cos (t * u)) ∂μ) ∂ν ≤
        ∫ _t : ℝ, M ^ 2 ∂ν := by
      refine MeasureTheory.integral_mono_ae ?_ (MeasureTheory.integrable_const (M ^ 2)) ?_
      · exact hF_int.integral_prod_left
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
        exact hle_pt t ht
    have h2 : ∫ _t : ℝ, M ^ 2 ∂ν = T * M ^ 2 := by
      rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def]
      dsimp only [ν]
      rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hT_pos.le]
    linarith
  have hinner_eval (u : ℝ) :
      0 ≤ (∫ t : ℝ, 2 * (1 - Real.cos (t * u)) ∂ν) ∧
      (δ < |u| → T ≤ ∫ t : ℝ, 2 * (1 - Real.cos (t * u)) ∂ν) :=
    integral_two_one_sub_cos_Icc hδ u
  have hSmeas : MeasurableSet {u : ℝ | δ < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail : T * μ.real {u : ℝ | δ < |u|} ≤ T * M ^ 2 := by
    have h1 : ∫ u : ℝ, {u : ℝ | δ < |u|}.indicator (fun _ => T) u ∂μ ≤
        ∫ u : ℝ, (∫ t : ℝ, 2 * (1 - Real.cos (t * u)) ∂ν) ∂μ := by
      refine MeasureTheory.integral_mono
        ((MeasureTheory.integrable_const T).indicator hSmeas)
        hF_int.integral_prod_right fun u => ?_
      by_cases hu : δ < |u|
      · rw [Set.indicator_of_mem hu]; exact (hinner_eval u).2 hu
      · rw [Set.indicator_of_notMem hu]; exact (hinner_eval u).1
    have h2 : ∫ u : ℝ, {u : ℝ | δ < |u|}.indicator (fun _ => T) u ∂μ =
        T * μ.real {u : ℝ | δ < |u|} := by
      rw [MeasureTheory.integral_indicator_const _ hSmeas, smul_eq_mul, mul_comm]
    linarith [hswap]
  have hμ_tail : μ.real {u : ℝ | δ < |u|} ≤ M ^ 2 :=
    le_of_mul_le_mul_left htail hT_pos
  have hcompl : ({u : ℝ | δ < |u|} : Set ℝ)ᶜ = Set.Icc (-δ) δ := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_Icc, abs_le]
  have hμ_mid : ‖ψ‖ ^ 2 - M ^ 2 ≤ μ.real (Set.Icc (-δ) δ) := by
    have huniv : μ.real Set.univ = ‖ψ‖ ^ 2 :=
      PhysProof.BorelPVM.scalarPVMMeasureB_real_univ E ψ
    have hadd : μ.real {u : ℝ | δ < |u|} + μ.real ({u : ℝ | δ < |u|}ᶜ) = μ.real Set.univ := by
      rw [← MeasureTheory.measureReal_union disjoint_compl_right hSmeas.compl,
        Set.union_compl_self]
    rw [hcompl, huniv] at hadd
    linarith
  have hstep (n : ℕ) (hn : δ ≤ (n : ℝ)) :
      ‖D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ - ψ‖ ^ 2 ≤
        ‖D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ‖ ^ 2 +
          ‖ψ‖ ^ 2 - 2 * Real.exp (-δ / 2) * (‖ψ‖ ^ 2 - M ^ 2) := by
    have hre_eq : (inner ℂ ψ
        (D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ)).re =
        ∫ u : ℝ, Real.exp (min (n : ℝ) u / 2) ∂μ := by
      change (inner ℂ ψ (PhysProof.BorelPVM.offDiagOpB E
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) _ _ ψ)).re = _
      rw [PhysProof.BorelPVM.offDiagOpB_inner, PhysProof.BorelPVM.offDiagIntegralB_self]
      change (∫ u : ℝ, (Real.exp (min (n : ℝ) u / 2) : ℂ) ∂μ).re = _
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hge_mid : Real.exp (-δ / 2) * (‖ψ‖ ^ 2 - M ^ 2) ≤
        ∫ u : ℝ, Real.exp (min (n : ℝ) u / 2) ∂μ := by
      have hint_cut : MeasureTheory.Integrable (fun u : ℝ => Real.exp (min (n : ℝ) u / 2)) μ :=
        (MeasureTheory.integrable_const (Real.exp ((n : ℝ) / 2))).mono'
          (by fun_prop : Continuous (fun u : ℝ => Real.exp (min (n : ℝ) u / 2))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two))
      have h1 : ∫ u : ℝ, (Set.Icc (-δ) δ).indicator (fun _ => Real.exp (-δ / 2)) u ∂μ ≤
          ∫ u : ℝ, Real.exp (min (n : ℝ) u / 2) ∂μ := by
        refine MeasureTheory.integral_mono
          ((MeasureTheory.integrable_const _).indicator measurableSet_Icc) hint_cut fun u => ?_
        by_cases hu : u ∈ Set.Icc (-δ) δ
        · rw [Set.indicator_of_mem hu]
          apply Real.exp_le_exp.mpr
          rw [min_eq_right (hu.2.trans hn)]
          linarith [hu.1]
        · rw [Set.indicator_of_notMem hu]
          exact (Real.exp_pos _).le
      have h2 : ∫ u : ℝ, (Set.Icc (-δ) δ).indicator (fun _ => Real.exp (-δ / 2)) u ∂μ =
          Real.exp (-δ / 2) * μ.real (Set.Icc (-δ) δ) := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_comm]
      calc Real.exp (-δ / 2) * (‖ψ‖ ^ 2 - M ^ 2)
          ≤ Real.exp (-δ / 2) * μ.real (Set.Icc (-δ) δ) :=
            mul_le_mul_of_nonneg_left hμ_mid (Real.exp_pos _).le
        _ ≤ ∫ u : ℝ, Real.exp (min (n : ℝ) u / 2) ∂μ := by linarith
    have hnorm_sub :
        ‖D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ - ψ‖ ^ 2 =
        ‖D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ‖ ^ 2 +
          ‖ψ‖ ^ 2 -
          2 * (inner ℂ ψ (D.calculus
            (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ)).re := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]
      ring
    rw [hnorm_sub, hre_eq]
    linarith
  have hlim_L : Tendsto (fun n : ℕ =>
      ‖D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ - ψ‖ ^ 2)
      atTop (𝓝 (‖d - ψ‖ ^ 2)) :=
    ((hd.sub tendsto_const_nhds).norm).pow 2
  have hlim_R : Tendsto (fun n : ℕ =>
      ‖D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) ψ‖ ^ 2 +
        ‖ψ‖ ^ 2 - 2 * Real.exp (-δ / 2) * (‖ψ‖ ^ 2 - M ^ 2))
      atTop (𝓝 (‖d‖ ^ 2 + ‖ψ‖ ^ 2 - 2 * Real.exp (-δ / 2) * (‖ψ‖ ^ 2 - M ^ 2))) :=
    (((hd.norm.pow 2).add tendsto_const_nhds).sub tendsto_const_nhds)
  obtain ⟨N, hN⟩ := exists_nat_ge δ
  have hlim_le := le_of_tendsto_of_tendsto hlim_L hlim_R
    (Filter.eventually_atTop.mpr ⟨N, fun n hn => hstep n (hN.trans (Nat.cast_le.mpr hn))⟩)
  rw [hnorm] at hlim_le
  have hexp_ge : 1 - δ / 2 ≤ Real.exp (-δ / 2) := by
    have := Real.add_one_le_exp (-δ / 2)
    linarith
  have hexp_le : Real.exp (-δ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [sq_nonneg ‖ψ‖, sq_nonneg M]

private def scaleTestFn (ρ : ℝ) (hρ : 0 < ρ) (f : SchwartzSpace4) : SchwartzSpace4 :=
  (ρ⁻¹ ^ 3) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ρ⁻¹ (inv_ne_zero hρ.ne'))) f

private theorem scaleTestFn_apply (ρ : ℝ) (hρ : 0 < ρ) (f : SchwartzSpace4)
    (x : PhysProof.PauliJordan.Position) :
    scaleTestFn ρ hρ f x = ρ⁻¹ ^ 3 * f (ρ⁻¹ • x) := rfl

private theorem scaleTestFn_support (ρ : ℝ) (hρ : 0 < ρ) (f : SchwartzSpace4) :
    Function.support (scaleTestFn ρ hρ f : PhysProof.PauliJordan.Position → ℝ) =
      (fun y : PhysProof.PauliJordan.Position => ρ • y) ''
        Function.support (f : PhysProof.PauliJordan.Position → ℝ) := by
  ext x
  constructor
  · intro hx
    rw [Function.mem_support, scaleTestFn_apply] at hx
    refine ⟨ρ⁻¹ • x, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]⟩
    rw [Function.mem_support]
    intro h0
    exact hx (by rw [h0, mul_zero])
  · rintro ⟨y, hy, rfl⟩
    rw [Function.mem_support] at hy ⊢
    rw [scaleTestFn_apply, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hρ.ne')) hy

private theorem scaleTestFn_comm_xBoost (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) (f : SchwartzSpace4) :
    poincareActTestFn (0, xBoost s) (scaleTestFn ρ hρ f) =
      scaleTestFn ρ hρ (poincareActTestFn (0, xBoost s) f) := by
  ext x
  change scaleTestFn ρ hρ f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
      (((sl2c_to_lorentz (xBoost s))⁻¹).val.mulVec ((WithLp.equiv 2 (Fin 4 → ℝ)) x - 0))) =
    ρ⁻¹ ^ 3 * poincareActTestFn (0, xBoost s) f (ρ⁻¹ • x)
  rw [scaleTestFn_apply]
  congr 1
  change f _ = f _
  congr 1
  apply WithLp.ofLp_injective 2
  change ρ⁻¹ • (((sl2c_to_lorentz (xBoost s))⁻¹).val.mulVec (WithLp.ofLp x - 0)) =
    ((sl2c_to_lorentz (xBoost s))⁻¹).val.mulVec (ρ⁻¹ • WithLp.ofLp x - 0)
  rw [sub_zero, sub_zero, Matrix.mulVec_smul]

private theorem fourierInv_scaleTestFn (ρ : ℝ) (hρ : 0 < ρ) (f : SchwartzSpace4)
    (ξ : PhysProof.PauliJordan.Position) :
    FourierTransform.fourierInv (toComplexSchwartz (scaleTestFn ρ hρ f)) ξ =
      (ρ : ℂ) * FourierTransform.fourierInv (toComplexSchwartz f) (ρ • ξ) := by
  rw [congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz (scaleTestFn ρ hρ f))) ξ,
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz f)) (ρ • ξ),
    Real.fourierInv_eq', Real.fourierInv_eq']
  have h1 : (∫ x : PhysProof.PauliJordan.Position,
        Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ x ξ) * Complex.I) •
          (toComplexSchwartz (scaleTestFn ρ hρ f) x)) =
      ∫ x : PhysProof.PauliJordan.Position,
        (fun y : PhysProof.PauliJordan.Position =>
          ((ρ⁻¹ ^ 3 : ℝ) : ℂ) *
            (Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ y (ρ • ξ)) * Complex.I) •
              (toComplexSchwartz f y))) (ρ⁻¹ • x) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ x ξ) * Complex.I) *
        ((ρ⁻¹ ^ 3 * f (ρ⁻¹ • x) : ℝ) : ℂ) =
      ((ρ⁻¹ ^ 3 : ℝ) : ℂ) *
        (Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ (ρ⁻¹ • x) (ρ • ξ)) * Complex.I) *
          (f (ρ⁻¹ • x) : ℂ))
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      ← mul_assoc ρ⁻¹ ρ, inv_mul_cancel₀ hρ.ne', one_mul, Complex.ofReal_mul (ρ⁻¹ ^ 3)]
    ring
  rw [h1]
  have hcomp := MeasureTheory.Measure.integral_comp_smul
    (MeasureTheory.volume : MeasureTheory.Measure PhysProof.PauliJordan.Position)
    (fun y : PhysProof.PauliJordan.Position =>
      ((ρ⁻¹ ^ 3 : ℝ) : ℂ) *
        (Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ y (ρ • ξ)) * Complex.I) •
          (toComplexSchwartz f y))) ρ⁻¹
  rw [hcomp, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hρ 4), MeasureTheory.integral_const_mul, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  rw [show ρ ^ 4 * ρ⁻¹ ^ 3 = ρ from by field_simp [hρ.ne']]

private theorem onShellEnergy_smul (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (p : PhysProof.PauliJordan.Momentum) :
    onShellEnergy (ρ * m) (mul_pos hρ hm) (ρ • p) = ρ * onShellEnergy m hm p := by
  unfold onShellEnergy
  rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]

private theorem massShellEmbed_smul (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (p : PhysProof.PauliJordan.Momentum) :
    ρ • massShellEmbed m hm p = massShellEmbed (ρ * m) (mul_pos hρ hm) (ρ • p) := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change ρ * onShellEnergy m hm p = onShellEnergy (ρ * m) (mul_pos hρ hm) (ρ • p)
    exact (onShellEnergy_smul ρ m hρ hm p).symm
  · rfl
  · rfl
  · rfl

private theorem massShellRestrictionFn_scaleTestFn (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : PhysProof.PauliJordan.Momentum) :
    massShellRestrictionFn m hm (scaleTestFn ρ hρ f) p =
      (ρ : ℂ) * massShellRestrictionFn (ρ * m) (mul_pos hρ hm) f (ρ • p) := by
  unfold massShellRestrictionFn
  rw [fourierInv_scaleTestFn ρ hρ, massShellEmbed_smul ρ m hρ hm]

private def massShellWt (m : ℝ) (hm : 0 < m) (p : PhysProof.PauliJordan.Momentum) : ℝ :=
  1 / (2 * onShellEnergy m hm p)

private def lorentzInv (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

private theorem inner_massShellRestriction_eq_volume_integral (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g) =
      ∫ p : PhysProof.PauliJordan.Momentum,
        massShellWt m hm p •
          inner ℂ (massShellRestrictionFn m hm f p) (massShellRestrictionFn m hm g p) := by
  dsimp only [massShellWt]
  let u : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
  let v : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm g
  have hL2 : inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g) =
      ∫ p, inner ℂ (u p) (v p) ∂(massShellMeasure m hm) :=
    MeasureTheory.L2.inner_def u v
  rw [hL2]
  have h1 : ∫ p, inner ℂ (u p) (v p) ∂(massShellMeasure m hm) =
      ∫ p, inner ℂ (massShellRestrictionFn m hm f p) (massShellRestrictionFn m hm g p)
        ∂(massShellMeasure m hm) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
      (massShellRestrictionFn_memLp m hm g).coeFn_toLp] with p hf hg
    dsimp only [u, v, massShellRestriction]
    rw [hf, hg]
  rw [h1, massShellMeasure, integral_withDensity_eq_integral_toReal_smul]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le]
  · exact (measurable_const.div (measurable_const.mul
      (onShellEnergy_contDiff m hm).continuous.measurable)).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private theorem inner_massShellRestriction_scaleTestFn (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    inner ℂ (massShellRestriction m hm (scaleTestFn ρ hρ f))
        (massShellRestriction m hm (scaleTestFn ρ hρ g)) =
      inner ℂ (massShellRestriction (ρ * m) (mul_pos hρ hm) f)
        (massShellRestriction (ρ * m) (mul_pos hρ hm) g) := by
  rw [inner_massShellRestriction_eq_volume_integral,
    inner_massShellRestriction_eq_volume_integral]
  dsimp only [massShellWt]
  have h1 : (∫ p : PhysProof.PauliJordan.Momentum,
        (1 / (2 * onShellEnergy m hm p)) •
          inner ℂ (massShellRestrictionFn m hm (scaleTestFn ρ hρ f) p)
            (massShellRestrictionFn m hm (scaleTestFn ρ hρ g) p)) =
      ∫ p : PhysProof.PauliJordan.Momentum,
        (fun q : PhysProof.PauliJordan.Momentum =>
          (ρ ^ 3 : ℝ) • ((1 / (2 * onShellEnergy (ρ * m) (mul_pos hρ hm) q)) •
            inner ℂ (massShellRestrictionFn (ρ * m) (mul_pos hρ hm) f q)
              (massShellRestrictionFn (ρ * m) (mul_pos hρ hm) g q))) (ρ • p) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [massShellRestrictionFn_scaleTestFn ρ m hρ hm,
      massShellRestrictionFn_scaleTestFn ρ m hρ hm, onShellEnergy_smul ρ m hρ hm]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      Complex.real_smul, Complex.ofReal_pow]
    have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    push_cast
    field_simp [hne, hω]
  rw [h1]
  have hcomp := MeasureTheory.Measure.integral_comp_smul
    (MeasureTheory.volume : MeasureTheory.Measure PhysProof.PauliJordan.Momentum)
    (fun q : PhysProof.PauliJordan.Momentum =>
      (ρ ^ 3 : ℝ) • ((1 / (2 * onShellEnergy (ρ * m) (mul_pos hρ hm) q)) •
        inner ℂ (massShellRestrictionFn (ρ * m) (mul_pos hρ hm) f q)
          (massShellRestrictionFn (ρ * m) (mul_pos hρ hm) g q))) ρ
  rw [hcomp, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (inv_pos.mpr (pow_pos hρ 3)),
    MeasureTheory.integral_smul, smul_smul, inv_mul_cancel₀ (pow_pos hρ 3).ne', one_smul]

private theorem norm_sq_massShellRestriction_scaleTestFn (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ‖massShellRestriction m hm (scaleTestFn ρ hρ f)‖ ^ 2 =
      ‖massShellRestriction (ρ * m) (mul_pos hρ hm) f‖ ^ 2 := by
  have h := congrArg (@RCLike.re ℂ _) (inner_massShellRestriction_scaleTestFn ρ m hρ hm f f)
  simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using h

private def momToTriple : PhysProof.PauliJordan.Momentum ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))))

private theorem momToTriple_measurePreserving :
    MeasureTheory.MeasurePreserving momToTriple
      MeasureTheory.volume MeasureTheory.volume := by
  have h1 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  have h2 := ((MeasureTheory.MeasurePreserving.id MeasureTheory.volume).prod
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0)
  exact ((MeasureTheory.MeasurePreserving.id MeasureTheory.volume).prod h2).comp h1

private theorem momToTriple_apply (p : PhysProof.PauliJordan.Momentum) :
    momToTriple p = (p 0, (p 1, p 2)) := rfl

private theorem momToTriple_symm_apply (a b c : ℝ) :
    momToTriple.symm (a, (b, c)) = WithLp.toLp 2 ![a, b, c] := by
  apply momToTriple.injective
  rw [momToTriple.apply_symm_apply, momToTriple_apply]
  rfl

private theorem integral_mom_eq_triple (f : PhysProof.PauliJordan.Momentum → ℝ) :
    ∫ p : PhysProof.PauliJordan.Momentum, f p =
      ∫ q : ℝ × (ℝ × ℝ), f (WithLp.toLp 2 ![q.1, q.2.1, q.2.2]) := by
  rw [← momToTriple_measurePreserving.symm.integral_comp momToTriple.symm.measurableEmbedding f]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [momToTriple_symm_apply]

private theorem integral_triple_mul (f g h : ℝ → ℝ) :
    (∫ q : ℝ × (ℝ × ℝ), f q.1 * (g q.2.1 * h q.2.2)) =
      (∫ x : ℝ, f x) * ((∫ x : ℝ, g x) * (∫ x : ℝ, h x)) := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  have h1 := MeasureTheory.integral_prod_mul (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (ν := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)))
    f (fun y : ℝ × ℝ => g y.1 * h y.2)
  rw [h1, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_mul]

private theorem integral_rpow_neg_third_Icc {r : ℝ} (hr : 0 < r) :
    MeasureTheory.Integrable
        ((Set.Icc (-r) r).indicator (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ)))) ∧
      (∫ x : ℝ, (Set.Icc (-r) r).indicator (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ))) x) =
        3 * r ^ (2 / 3 : ℝ) := by
  have hint0r : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 3 : ℝ))) MeasureTheory.volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hval0r : ∫ x in (0 : ℝ)..r, x ^ (-(1 / 3 : ℝ)) = (3 / 2) * r ^ (2 / 3 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 3)))]
    have h1 : -(1 / 3 : ℝ) + 1 = 2 / 3 := by norm_num
    rw [h1, Real.zero_rpow (by norm_num)]
    ring
  have hpos_int : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ)))
      MeasureTheory.volume 0 r := by
    refine hint0r.congr fun x hx => ?_
    rw [Set.uIoc_of_le hr.le] at hx
    rw [abs_of_pos hx.1]
  have hneg_int : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ)))
      MeasureTheory.volume (-r) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -r ≤ 0)]
    have hpos_on : MeasureTheory.IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ))) (Set.Ioc 0 r) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hpos_int
    have hmp := MeasureTheory.Measure.measurePreserving_neg
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Set.Ioc 0 r)).mpr hpos_on
    have hpre : Neg.neg ⁻¹' Set.Ioc (0 : ℝ) r = Set.Ico (-r) 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hcomp
    have hcongr : MeasureTheory.IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ))) (Set.Ico (-r) 0) :=
      hcomp.congr_fun (fun x _ => by simp only [Function.comp_apply, abs_neg]) measurableSet_Ico
    exact hcongr.congr_set_ae MeasureTheory.Ico_ae_eq_Ioc.symm
  have hfull_int : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ)))
      MeasureTheory.volume (-r) r :=
    hneg_int.trans hpos_int
  have hfull_eq : ∫ x in (-r)..r, |x| ^ (-(1 / 3 : ℝ)) = 3 * r ^ (2 / 3 : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg_int hpos_int]
    have hL : ∫ x in (-r)..(0 : ℝ), |x| ^ (-(1 / 3 : ℝ)) =
        ∫ x in (0 : ℝ)..r, |x| ^ (-(1 / 3 : ℝ)) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r)
        (f := fun x : ℝ => |x| ^ (-(1 / 3 : ℝ)))
      simpa only [neg_zero, abs_neg] using h.symm
    have hR : ∫ x in (0 : ℝ)..r, |x| ^ (-(1 / 3 : ℝ)) = ∫ x in (0 : ℝ)..r, x ^ (-(1 / 3 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le hr.le] at hx
      rw [abs_of_pos hx.1]
    rw [hL, hR, hval0r]
    ring
  have hint_on : MeasureTheory.IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 3 : ℝ)))
      (Set.Icc (-r) r) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hfull_int
  refine ⟨hint_on.integrable_indicator measurableSet_Icc, ?_⟩
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r), hfull_eq]

private theorem norm_ge_prod_cbrt (p : PhysProof.PauliJordan.Momentum) :
    |p 0| ^ (1 / 3 : ℝ) * |p 1| ^ (1 / 3 : ℝ) * |p 2| ^ (1 / 3 : ℝ) ≤ ‖p‖ := by
  let a : ℝ := |p 0| ^ (2 / 3 : ℝ)
  let b : ℝ := |p 1| ^ (2 / 3 : ℝ)
  let c : ℝ := |p 2| ^ (2 / 3 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
  have hc : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have ha3 : a ^ 3 = p 0 ^ 2 := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [Real.rpow_two, sq_abs]
  have hb3 : b ^ 3 = p 1 ^ 2 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [Real.rpow_two, sq_abs]
  have hc3 : c ^ 3 = p 2 ^ 2 := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [Real.rpow_two, sq_abs]
  have hnorm_sq : ‖p‖ ^ 2 = a ^ 3 + b ^ 3 + c ^ 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, ha3, hb3, hc3]
  have hamgm : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    have hfact : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
    have hpos : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
    linarith
  have hsq : (|p 0| ^ (1 / 3 : ℝ) * |p 1| ^ (1 / 3 : ℝ) * |p 2| ^ (1 / 3 : ℝ)) ^ 2 = a * b * c := by
    dsimp only [a, b, c]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hle_sq : (|p 0| ^ (1 / 3 : ℝ) * |p 1| ^ (1 / 3 : ℝ) * |p 2| ^ (1 / 3 : ℝ)) ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [hsq, hnorm_sq]
    nlinarith [mul_nonneg (mul_nonneg ha hb) hc]
  nlinarith [norm_nonneg p, Real.rpow_nonneg (abs_nonneg (p 0)) (1 / 3 : ℝ),
    Real.rpow_nonneg (abs_nonneg (p 1)) (1 / 3 : ℝ),
    Real.rpow_nonneg (abs_nonneg (p 2)) (1 / 3 : ℝ)]

private theorem ae_mom_coords_ne_zero :
    ∀ᵐ p : PhysProof.PauliJordan.Momentum, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 2 ≠ 0 := by
  have hcoord (i : Fin 3) :
      MeasureTheory.volume {p : PhysProof.PauliJordan.Momentum | p i = 0} = 0 := by
    let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)
    have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).comp
        (PiLp.volume_preserving_ofLp (Fin 3))
    have hpre : {p : PhysProof.PauliJordan.Momentum | p i = 0} =
        e ⁻¹' (({0} : Set ℝ) ×ˢ Set.univ) := by
      ext p
      simp [e]
    rw [hpre, hmp.measure_preimage
      (measurableSet_singleton 0 |>.prod MeasurableSet.univ).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_singleton, zero_mul]
  have h0 : ∀ᵐ p : PhysProof.PauliJordan.Momentum, p 0 ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simpa only [Classical.not_not] using hcoord 0
  have h1 : ∀ᵐ p : PhysProof.PauliJordan.Momentum, p 1 ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simpa only [Classical.not_not] using hcoord 1
  have h2 : ∀ᵐ p : PhysProof.PauliJordan.Momentum, p 2 ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simpa only [Classical.not_not] using hcoord 2
  filter_upwards [h0, h1, h2] with p hp0 hp1 hp2
  exact ⟨hp0, hp1, hp2⟩

private theorem integral_massShellDensity_ball_le (μ : ℝ) (hμ : 0 < μ) {r : ℝ} (hr : 0 < r) :
    ∫ p : PhysProof.PauliJordan.Momentum in Metric.closedBall 0 r,
        massShellWt μ hμ p ≤ (27 / 2 : ℝ) * r ^ 2 := by
  dsimp only [massShellWt]
  let g : ℝ → ℝ := (Set.Icc (-r) r).indicator (fun x => |x| ^ (-(1 / 3 : ℝ)))
  obtain ⟨hg_int, hg_val⟩ := integral_rpow_neg_third_Icc hr
  let G : PhysProof.PauliJordan.Momentum → ℝ := fun p => (1 / 2) * (g (p 0) * (g (p 1) * g (p 2)))
  have hG_int_triple : MeasureTheory.Integrable
      (fun q : ℝ × (ℝ × ℝ) => (1 / 2 : ℝ) * (g q.1 * (g q.2.1 * g q.2.2))) :=
    (hg_int.mul_prod (hg_int.mul_prod hg_int)).const_mul (1 / 2)
  have hG_int : MeasureTheory.Integrable G := by
    have hG_eq : G = (fun q : ℝ × (ℝ × ℝ) => (1 / 2 : ℝ) * (g q.1 * (g q.2.1 * g q.2.2))) ∘
        momToTriple := funext fun p => by simp only [Function.comp_apply, G, momToTriple_apply]
    rw [hG_eq]
    exact (momToTriple_measurePreserving.integrable_comp_emb momToTriple.measurableEmbedding).mpr
      hG_int_triple
  have hG_val : ∫ p : PhysProof.PauliJordan.Momentum, G p = (27 / 2 : ℝ) * r ^ 2 := by
    rw [integral_mom_eq_triple]
    have hfun : (fun q : ℝ × (ℝ × ℝ) => G (WithLp.toLp 2 ![q.1, q.2.1, q.2.2])) =
        fun q => (1 / 2 : ℝ) * (g q.1 * (g q.2.1 * g q.2.2)) := by
      funext ⟨a, b, c⟩; rfl
    rw [hfun, MeasureTheory.integral_const_mul, integral_triple_mul g g g, hg_val]
    have hr2 : (r ^ (2 / 3 : ℝ)) ^ 3 = r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num [Real.rpow_two]
    nlinarith [hr2]
  have hL_int : MeasureTheory.Integrable
      ((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) r).indicator
        (fun p => 1 / (2 * onShellEnergy μ hμ p))) := by
    have hcont : Continuous (fun p : PhysProof.PauliJordan.Momentum =>
        1 / (2 * onShellEnergy μ hμ p)) :=
      continuous_const.div (continuous_const.mul (onShellEnergy_contDiff μ hμ).continuous)
        (fun p => (mul_pos two_pos (onShellEnergy_pos μ hμ p)).ne')
    exact (hcont.continuousOn.integrableOn_compact
      (ProperSpace.isCompact_closedBall (0 : PhysProof.PauliJordan.Momentum) r)).integrable_indicator
      measurableSet_closedBall
  rw [← MeasureTheory.integral_indicator measurableSet_closedBall, ← hG_val]
  refine MeasureTheory.integral_mono_ae hL_int hG_int ?_
  filter_upwards [ae_mom_coords_ne_zero] with p ⟨hp0, hp1, hp2⟩
  by_cases hp : p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) r
  · rw [Set.indicator_of_mem hp]
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hcoord (i : Fin 3) : p i ∈ Set.Icc (-r) r := by
      rw [Set.mem_Icc, ← abs_le]
      have h := (PiLp.norm_apply_le (p := (2 : ENNReal)) p i).trans hp
      simpa only [Real.norm_eq_abs] using h
    dsimp only [G, g]
    rw [Set.indicator_of_mem (hcoord 0), Set.indicator_of_mem (hcoord 1),
      Set.indicator_of_mem (hcoord 2)]
    have hprod_pos : 0 < |p 0| ^ (1 / 3 : ℝ) * |p 1| ^ (1 / 3 : ℝ) * |p 2| ^ (1 / 3 : ℝ) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hp0) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hp1) _))
        (Real.rpow_pos_of_pos (abs_pos.mpr hp2) _)
    have hω_ge : |p 0| ^ (1 / 3 : ℝ) * |p 1| ^ (1 / 3 : ℝ) * |p 2| ^ (1 / 3 : ℝ) ≤
        onShellEnergy μ hμ p := by
      have h1 : ‖p‖ ≤ onShellEnergy μ hμ p := by
        unfold onShellEnergy
        calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
          _ ≤ Real.sqrt (‖p‖ ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])
      exact (norm_ge_prod_cbrt p).trans h1
    have hinv : (|p 0| ^ (1 / 3 : ℝ) * |p 1| ^ (1 / 3 : ℝ) * |p 2| ^ (1 / 3 : ℝ))⁻¹ =
        |p 0| ^ (-(1 / 3 : ℝ)) * (|p 1| ^ (-(1 / 3 : ℝ)) * |p 2| ^ (-(1 / 3 : ℝ))) := by
      rw [mul_inv, mul_inv, Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _),
        Real.rpow_neg (abs_nonneg _)]
      ring
    have h2 : 1 / (2 * onShellEnergy μ hμ p) = (1 / 2 : ℝ) * (onShellEnergy μ hμ p)⁻¹ := by ring
    rw [h2]
    calc (1 / 2 : ℝ) * (onShellEnergy μ hμ p)⁻¹
        ≤ (1 / 2 : ℝ) * (|p 0| ^ (1 / 3 : ℝ) * |p 1| ^ (1 / 3 : ℝ) * |p 2| ^ (1 / 3 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hprod_pos hω_ge) (by norm_num)
      _ = (1 / 2 : ℝ) *
            (|p 0| ^ (-(1 / 3 : ℝ)) * (|p 1| ^ (-(1 / 3 : ℝ)) * |p 2| ^ (-(1 / 3 : ℝ)))) := by
          rw [hinv]
  · rw [Set.indicator_of_notMem hp]
    dsimp only [G, g]
    have hnn (x : ℝ) : 0 ≤ (Set.Icc (-r) r).indicator (fun t => |t| ^ (-(1 / 3 : ℝ))) x := by
      by_cases hx : x ∈ Set.Icc (-r) r
      · rw [Set.indicator_of_mem hx]; exact Real.rpow_nonneg (abs_nonneg _) _
      · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (by norm_num) (mul_nonneg (hnn _) (mul_nonneg (hnn _) (hnn _)))

private theorem massShellRestrictionFn_sq_density_bound (μ : ℝ) (hμ : 0 < μ)
    (f : SchwartzSpace4) :
    let F : SchwartzMap PhysProof.PauliJordan.Position ℂ :=
      FourierTransform.fourierInv (toComplexSchwartz f)
    let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 F
    let S₃ : ℝ := SchwartzMap.seminorm ℝ 3 0 F
    (∀ p : PhysProof.PauliJordan.Momentum,
      ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * massShellWt μ hμ p ≤
        (Metric.closedBall 0 1).indicator (fun q => S₀ ^ 2 * massShellWt μ hμ q) p +
          4 * S₃ ^ 2 * (lorentzInv (p 0) * (lorentzInv (p 1) * lorentzInv (p 2)))) ∧
    MeasureTheory.Integrable (fun p : PhysProof.PauliJordan.Momentum =>
      ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * massShellWt μ hμ p) ∧
    ‖massShellRestriction μ hμ f‖ ^ 2 =
      ∫ p : PhysProof.PauliJordan.Momentum,
        ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * massShellWt μ hμ p := by
  intro F S₀ S₃
  dsimp only [massShellWt, lorentzInv]
  have hpt (p : PhysProof.PauliJordan.Momentum) :
      ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * (1 / (2 * onShellEnergy μ hμ p)) ≤
        (Metric.closedBall 0 1).indicator (fun q => S₀ ^ 2 * (1 / (2 * onShellEnergy μ hμ q))) p +
          4 * S₃ ^ 2 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹)) := by
    have hgout_nn : 0 ≤ 4 * S₃ ^ 2 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹)) := by
      positivity
    by_cases hp : p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) 1
    · have hF0 : ‖massShellRestrictionFn μ hμ f p‖ ≤ S₀ := by
        change ‖F (massShellEmbed μ hμ p)‖ ≤ S₀
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 F (massShellEmbed μ hμ p)
      have hsq0 : ‖massShellRestrictionFn μ hμ f p‖ ^ 2 ≤ S₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hF0 2
      rw [Set.indicator_of_mem hp]
      have := mul_le_mul_of_nonneg_right hsq0 (massShellDensity_pos μ hμ p).le
      linarith
    · rw [Set.indicator_of_notMem hp, zero_add]
      have hp_gt : (1 : ℝ) < ‖p‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hp
      have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp_gt
      have hF3 : ‖p‖ ^ 3 * ‖massShellRestrictionFn μ hμ f p‖ ≤ S₃ := by
        have hle := SchwartzMap.le_seminorm ℝ 3 0 F (massShellEmbed μ hμ p)
        rw [norm_iteratedFDeriv_zero] at hle
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (massShellEmbed_norm_ge μ hμ p) 3)
          (norm_nonneg _)).trans hle
      have hF_le : ‖massShellRestrictionFn μ hμ f p‖ ≤ S₃ / ‖p‖ ^ 3 :=
        (le_div_iff₀ (pow_pos hp_pos 3)).mpr (by linarith)
      have hF_sq : ‖massShellRestrictionFn μ hμ f p‖ ^ 2 ≤ S₃ ^ 2 / ‖p‖ ^ 6 := by
        calc ‖massShellRestrictionFn μ hμ f p‖ ^ 2
            ≤ (S₃ / ‖p‖ ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF_le 2
          _ = S₃ ^ 2 / ‖p‖ ^ 6 := by rw [div_pow]; ring
      have hω_ge1 : (1 : ℝ) ≤ onShellEnergy μ hμ p := by
        have : ‖p‖ ≤ onShellEnergy μ hμ p := by
          unfold onShellEnergy
          calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
            _ ≤ Real.sqrt (‖p‖ ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])
        linarith
      have hdens : 1 / (2 * onShellEnergy μ hμ p) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      have hprod_le : (1 + p 0 ^ 2) * (1 + p 1 ^ 2) * (1 + p 2 ^ 2) ≤ 8 * ‖p‖ ^ 6 := by
        have hn2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 : 1 + p 0 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by nlinarith [hn2, sq_nonneg (p 1), sq_nonneg (p 2)]
        have h1 : 1 + p 1 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by nlinarith [hn2, sq_nonneg (p 0), sq_nonneg (p 2)]
        have h2 : 1 + p 2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by nlinarith [hn2, sq_nonneg (p 0), sq_nonneg (p 1)]
        have hm1 := mul_le_mul h0 h1 (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 h2 (by positivity) (by positivity)
        linarith
      have hinv_le : (1 : ℝ) / ‖p‖ ^ 6 ≤
          8 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹)) := by
        rw [← mul_inv, ← mul_inv, ← mul_assoc, div_le_iff₀ (pow_pos hp_pos 6)]
        have hp3 : (0 : ℝ) < (1 + p 0 ^ 2) * (1 + p 1 ^ 2) * (1 + p 2 ^ 2) := by positivity
        have := div_le_div_of_nonneg_right hprod_le hp3.le
        rw [div_self hp3.ne'] at this
        simpa only [div_eq_mul_inv, mul_assoc, mul_comm ((_ : ℝ)⁻¹)] using this
      calc ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * (1 / (2 * onShellEnergy μ hμ p))
          ≤ (S₃ ^ 2 / ‖p‖ ^ 6) * (1 / 2) :=
            mul_le_mul hF_sq hdens (massShellDensity_pos μ hμ p).le (by positivity)
        _ = (S₃ ^ 2 / 2) * (1 / ‖p‖ ^ 6) := by ring
        _ ≤ (S₃ ^ 2 / 2) *
              (8 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹))) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 4 * S₃ ^ 2 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹)) := by ring
  have hgin_int : MeasureTheory.Integrable ((Metric.closedBall 0 1).indicator
      (fun q : PhysProof.PauliJordan.Momentum => S₀ ^ 2 * (1 / (2 * onShellEnergy μ hμ q)))) := by
    have hcont : Continuous (fun q : PhysProof.PauliJordan.Momentum =>
        S₀ ^ 2 * (1 / (2 * onShellEnergy μ hμ q))) :=
      continuous_const.mul (continuous_const.div
        (continuous_const.mul (onShellEnergy_contDiff μ hμ).continuous)
        (fun p => (mul_pos two_pos (onShellEnergy_pos μ hμ p)).ne'))
    exact (hcont.continuousOn.integrableOn_compact
      (ProperSpace.isCompact_closedBall (0 : PhysProof.PauliJordan.Momentum) 1)).integrable_indicator
      measurableSet_closedBall
  have hgout_int : MeasureTheory.Integrable (fun p : PhysProof.PauliJordan.Momentum =>
      4 * S₃ ^ 2 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹))) := by
    have h_eq : (fun p : PhysProof.PauliJordan.Momentum =>
        4 * S₃ ^ 2 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹))) =
        (fun q : ℝ × (ℝ × ℝ) =>
          4 * S₃ ^ 2 * ((1 + q.1 ^ 2)⁻¹ * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹))) ∘
          momToTriple :=
      funext fun p => by simp only [Function.comp_apply, momToTriple_apply]
    rw [h_eq]
    exact (momToTriple_measurePreserving.integrable_comp_emb momToTriple.measurableEmbedding).mpr
      ((integrable_inv_one_add_sq.mul_prod
        (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul (4 * S₃ ^ 2))
  have hL_int : MeasureTheory.Integrable (fun p : PhysProof.PauliJordan.Momentum =>
      ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * (1 / (2 * onShellEnergy μ hμ p))) := by
    have hcontL : Continuous (fun p : PhysProof.PauliJordan.Momentum =>
        ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * (1 / (2 * onShellEnergy μ hμ p))) :=
      ((massShellRestrictionFn_continuous μ hμ f).norm.pow 2).mul
        (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff μ hμ).continuous)
          (fun p => (mul_pos two_pos (onShellEnergy_pos μ hμ p)).ne'))
    refine (hgin_int.add hgout_int).mono' hcontL.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (massShellDensity_pos μ hμ p).le)]
    exact hpt p
  have hnorm_eq : ‖massShellRestriction μ hμ f‖ ^ 2 =
      ∫ p : PhysProof.PauliJordan.Momentum,
        ‖massShellRestrictionFn μ hμ f p‖ ^ 2 * (1 / (2 * onShellEnergy μ hμ p)) := by
    have hre := congrArg (@RCLike.re ℂ _)
      (inner_massShellRestriction_eq_volume_integral μ hμ f f)
    dsimp only [massShellWt] at hre
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex] at hre
    rw [hre]
    have hint : MeasureTheory.Integrable (fun p : PhysProof.PauliJordan.Momentum =>
        (1 / (2 * onShellEnergy μ hμ p)) •
          inner ℂ (massShellRestrictionFn μ hμ f p) (massShellRestrictionFn μ hμ f p)) := by
      have hcontC : Continuous (fun p : PhysProof.PauliJordan.Momentum =>
          (1 / (2 * onShellEnergy μ hμ p)) •
            inner ℂ (massShellRestrictionFn μ hμ f p) (massShellRestrictionFn μ hμ f p)) :=
        (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff μ hμ).continuous)
          (fun p => (mul_pos two_pos (onShellEnergy_pos μ hμ p)).ne')).smul
          ((massShellRestrictionFn_continuous μ hμ f).inner
            (massShellRestrictionFn_continuous μ hμ f))
      refine hL_int.mono' hcontC.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_smul, Real.norm_of_nonneg (massShellDensity_pos μ hμ p).le,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
    change Complex.reCLM (∫ p : PhysProof.PauliJordan.Momentum,
        (1 / (2 * onShellEnergy μ hμ p)) •
          inner ℂ (massShellRestrictionFn μ hμ f p) (massShellRestrictionFn μ hμ f p)) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change ((1 / (2 * onShellEnergy μ hμ p)) •
      inner ℂ (massShellRestrictionFn μ hμ f p) (massShellRestrictionFn μ hμ f p)).re = _
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), mul_comm]
  exact ⟨hpt, hL_int, hnorm_eq⟩

private theorem massShellRestriction_norm_uniform_le (f : SchwartzSpace4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ℝ) (hμ : 0 < μ), ‖massShellRestriction μ hμ f‖ ≤ C := by
  let F : SchwartzMap PhysProof.PauliJordan.Position ℂ :=
    FourierTransform.fourierInv (toComplexSchwartz f)
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 F
  let S₃ : ℝ := SchwartzMap.seminorm ℝ 3 0 F
  let B : ℝ := Real.sqrt (S₀ ^ 2 * (27 / 2) + 4 * S₃ ^ 2 * Real.pi ^ 3)
  refine ⟨B, Real.sqrt_nonneg _, fun μ hμ => ?_⟩
  have hsq_le : ‖massShellRestriction μ hμ f‖ ^ 2 ≤
      S₀ ^ 2 * (27 / 2) + 4 * S₃ ^ 2 * Real.pi ^ 3 := by
    let g_in : PhysProof.PauliJordan.Momentum → ℝ :=
      (Metric.closedBall 0 1).indicator (fun p => S₀ ^ 2 * (1 / (2 * onShellEnergy μ hμ p)))
    let g_out : PhysProof.PauliJordan.Momentum → ℝ := fun p =>
      4 * S₃ ^ 2 * ((1 + p 0 ^ 2)⁻¹ * ((1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹))
    obtain ⟨hpt, hL_int, hnorm_eq⟩ := massShellRestrictionFn_sq_density_bound μ hμ f
    dsimp only [massShellWt, lorentzInv] at hpt hL_int hnorm_eq
    have hgin_int : MeasureTheory.Integrable g_in := by
      have hcont : Continuous (fun p : PhysProof.PauliJordan.Momentum =>
          S₀ ^ 2 * (1 / (2 * onShellEnergy μ hμ p))) :=
        continuous_const.mul (continuous_const.div
          (continuous_const.mul (onShellEnergy_contDiff μ hμ).continuous)
          (fun p => (mul_pos two_pos (onShellEnergy_pos μ hμ p)).ne'))
      exact (hcont.continuousOn.integrableOn_compact
        (ProperSpace.isCompact_closedBall (0 : PhysProof.PauliJordan.Momentum) 1)).integrable_indicator
        measurableSet_closedBall
    have hgin_val : ∫ p, g_in p ≤ S₀ ^ 2 * (27 / 2) := by
      dsimp only [g_in]
      rw [MeasureTheory.integral_indicator measurableSet_closedBall,
        MeasureTheory.integral_const_mul]
      have hball := integral_massShellDensity_ball_le μ hμ one_pos
      dsimp only [massShellWt] at hball
      simp only [one_pow, mul_one] at hball
      exact mul_le_mul_of_nonneg_left hball (sq_nonneg S₀)
    have hgout_int : MeasureTheory.Integrable g_out := by
      have h_eq : g_out = (fun q : ℝ × (ℝ × ℝ) =>
          4 * S₃ ^ 2 * ((1 + q.1 ^ 2)⁻¹ * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹))) ∘
          momToTriple :=
        funext fun p => by simp only [Function.comp_apply, g_out, momToTriple_apply]
      rw [h_eq]
      exact (momToTriple_measurePreserving.integrable_comp_emb momToTriple.measurableEmbedding).mpr
        ((integrable_inv_one_add_sq.mul_prod
          (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul (4 * S₃ ^ 2))
    have hgout_val : ∫ p, g_out p = 4 * S₃ ^ 2 * Real.pi ^ 3 := by
      rw [integral_mom_eq_triple]
      have hfun : (fun q : ℝ × (ℝ × ℝ) => g_out (WithLp.toLp 2 ![q.1, q.2.1, q.2.2])) =
          fun q => 4 * S₃ ^ 2 * ((1 + q.1 ^ 2)⁻¹ * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹)) := by
        funext ⟨a, b, c⟩; rfl
      rw [hfun, MeasureTheory.integral_const_mul,
        integral_triple_mul (fun x : ℝ => (1 + x ^ 2)⁻¹)
          (fun x : ℝ => (1 + x ^ 2)⁻¹) (fun x : ℝ => (1 + x ^ 2)⁻¹),
        integral_univ_inv_one_add_sq]
      ring
    rw [hnorm_eq]
    have htot := MeasureTheory.integral_mono hL_int (hgin_int.add hgout_int) hpt
    change _ ≤ ∫ x, (g_in x + g_out x) at htot
    rw [MeasureTheory.integral_add hgin_int hgout_int, hgout_val] at htot
    linarith
  have hB_sq : B ^ 2 = S₀ ^ 2 * (27 / 2) + 4 * S₃ ^ 2 * Real.pi ^ 3 :=
    Real.sq_sqrt (by positivity)
  nlinarith [norm_nonneg (massShellRestriction μ hμ f), Real.sqrt_nonneg
    (S₀ ^ 2 * (27 / 2) + 4 * S₃ ^ 2 * Real.pi ^ 3)]

private def seedCenter : PhysProof.PauliJordan.Position :=
  WithLp.toLp 2 ![0, 1, 0, 0]

private def seedBump : ContDiffBump seedCenter :=
  ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

private def seedTestFn : SchwartzSpace4 :=
  seedBump.hasCompactSupport.toSchwartzMap seedBump.contDiff

private theorem seedTestFn_apply (x : PhysProof.PauliJordan.Position) :
    seedTestFn x = seedBump x :=
  HasCompactSupport.toSchwartzMap_toFun seedBump.hasCompactSupport seedBump.contDiff x

private theorem seedTestFn_support_ball {x : PhysProof.PauliJordan.Position}
    (hx : x ∈ Function.support (seedTestFn : PhysProof.PauliJordan.Position → ℝ)) :
    ‖x - seedCenter‖ < 1 / 3 := by
  have hx' : x ∈ Function.support seedBump := by
    simpa only [Function.mem_support, seedTestFn_apply] using hx
  rw [seedBump.support_eq, Metric.mem_ball, dist_eq_norm] at hx'
  exact hx'

private theorem seedFourier_zero_pos :
    0 < (FourierTransform.fourierInv (toComplexSchwartz seedTestFn) 0).re := by
  rw [congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz seedTestFn)) 0,
    Real.fourierInv_eq']
  have hfun : (fun v : PhysProof.PauliJordan.Position =>
        Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ v 0) * Complex.I) •
          (toComplexSchwartz seedTestFn v)) =
      fun v => (seedTestFn v : ℂ) := by
    funext v
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul]
    rfl
  rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  have hint_ind : MeasureTheory.Integrable
      ((Metric.closedBall seedCenter (1 / 6)).indicator (fun _ => (1 : ℝ))) :=
    (MeasureTheory.integrableOn_const (hs :=
      (ProperSpace.isCompact_closedBall seedCenter (1 / 6)).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hmono : ∫ x : PhysProof.PauliJordan.Position,
        (Metric.closedBall seedCenter (1 / 6)).indicator (fun _ => (1 : ℝ)) x ≤
      ∫ x : PhysProof.PauliJordan.Position, seedTestFn x := by
    refine MeasureTheory.integral_mono hint_ind seedTestFn.integrable fun x => ?_
    rw [seedTestFn_apply]
    by_cases hx : x ∈ Metric.closedBall seedCenter (1 / 6)
    · rw [Set.indicator_of_mem hx, seedBump.one_of_mem_closedBall hx]
    · rw [Set.indicator_of_notMem hx]
      exact seedBump.nonneg
  have hpos_ball : 0 < ∫ x : PhysProof.PauliJordan.Position,
      (Metric.closedBall seedCenter (1 / 6)).indicator (fun _ => (1 : ℝ)) x := by
    rw [MeasureTheory.integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
      MeasureTheory.measureReal_def]
    refine ENNReal.toReal_pos ?_
      (ProperSpace.isCompact_closedBall seedCenter (1 / 6)).measure_lt_top.ne
    have hsub : Metric.ball seedCenter (1 / 6) ⊆ Metric.closedBall seedCenter (1 / 6) :=
      Metric.ball_subset_closedBall
    have hbpos : 0 < MeasureTheory.volume (Metric.ball seedCenter (1 / 6)) :=
      Metric.isOpen_ball.measure_pos _ ⟨seedCenter, Metric.mem_ball_self (by norm_num)⟩
    exact (lt_of_lt_of_le hbpos (MeasureTheory.measure_mono hsub)).ne'
  linarith

private def rapCurve (M p₁ p₂ r : ℝ) : PhysProof.PauliJordan.Position :=
  WithLp.toLp 2 ![M * Real.cosh r, M * Real.sinh r, p₁, p₂]

private theorem exp_abs_le_two_cosh (r : ℝ) : Real.exp |r| ≤ 2 * Real.cosh r := by
  rw [Real.cosh_eq]
  rcases le_total r 0 with hr | hr
  · rw [abs_of_nonpos hr]; linarith [Real.exp_pos r]
  · rw [abs_of_nonneg hr]; linarith [Real.exp_pos (-r)]

private theorem norm_rapCurve_ge {M : ℝ} (hM : 0 < M) (p₁ p₂ r : ℝ) :
    M / 2 * Real.exp |r| ≤ ‖rapCurve M p₁ p₂ r‖ := by
  have h0 : |M * Real.cosh r| ≤ ‖rapCurve M p₁ p₂ r‖ := by
    simpa only [rapCurve, Real.norm_eq_abs, Matrix.cons_val_zero] using
      PiLp.norm_apply_le (p := (2 : ENNReal)) (rapCurve M p₁ p₂ r) (0 : Fin 4)
  rw [abs_of_pos (mul_pos hM (Real.cosh_pos r))] at h0
  have h1 := exp_abs_le_two_cosh r
  nlinarith

private theorem integrable_exp_neg_abs :
    MeasureTheory.Integrable (fun r : ℝ => Real.exp (-|r|)) ∧
    (∫ r : ℝ, Real.exp (-|r|)) = 2 := by
  have hpos : MeasureTheory.IntegrableOn (fun r : ℝ => Real.exp (-r)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun x _ => by ring_nf) measurableSet_Ioi
  have hpos_abs : MeasureTheory.IntegrableOn (fun r : ℝ => Real.exp (-|r|)) (Set.Ioi 0) :=
    hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg_abs : MeasureTheory.IntegrableOn (fun r : ℝ => Real.exp (-|r|)) (Set.Iio 0) := by
    have h0 : MeasureTheory.IntegrableOn (fun r : ℝ => Real.exp (-|r|)) (Set.Ioi (-(0 : ℝ))) := by
      simpa only [neg_zero] using hpos_abs
    simpa only [abs_neg] using h0.comp_neg_Iio (c := (0 : ℝ))
  have hpos_Ici : MeasureTheory.IntegrableOn (fun r : ℝ => Real.exp (-|r|)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hpos_abs
  have hint : MeasureTheory.Integrable (fun r : ℝ => Real.exp (-|r|)) := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
    exact hneg_abs.union hpos_Ici
  refine ⟨hint, ?_⟩
  rw [← MeasureTheory.setIntegral_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)),
    MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hneg_abs hpos_Ici]
  have hR_Ioi : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-|r|) = 1 := by
    have heq : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-|r|) =
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
    rw [heq, integral_exp_neg_Ioi_zero]
  have hR : ∫ r in Set.Ici (0 : ℝ), Real.exp (-|r|) = 1 := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hR_Ioi]
  have hL : ∫ r in Set.Iio (0 : ℝ), Real.exp (-|r|) = 1 := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun r : ℝ => Real.exp (-|r|))
    rw [neg_zero, MeasureTheory.integral_Iic_eq_integral_Iio] at hcomp
    have hcongr : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-|-r|) =
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-|r|) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [abs_neg]
    linarith [hcomp, hcongr, hR_Ioi]
  linarith

private theorem setIntegral_exp_neg_abs_tail {A : ℝ} (hA : 0 ≤ A) :
    ∫ r in {r : ℝ | A < |r|}, Real.exp (-|r|) = 2 * Real.exp (-A) := by
  have hset : {r : ℝ | A < |r|} = Set.Iio (-A) ∪ Set.Ioi A := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> rintro (h | h)
    · right; exact h
    · left; linarith
    · right; linarith
    · left; exact h
  have hdisj : Disjoint (Set.Iio (-A)) (Set.Ioi A) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2
      linarith
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    integrable_exp_neg_abs.1.integrableOn integrable_exp_neg_abs.1.integrableOn]
  have hR : ∫ r in Set.Ioi A, Real.exp (-|r|) = Real.exp (-A) := by
    have h1 : ∫ r in Set.Ioi A, Real.exp (-|r|) = ∫ r in Set.Ioi A, Real.exp (-r) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        rw [abs_of_pos (lt_of_le_of_lt hA hx)]
    rw [h1]
    have hmp := MeasureTheory.measurePreserving_add_right MeasureTheory.volume A
    have hshift := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight A).measurableEmbedding
      (fun x : ℝ => Real.exp (-x)) (Set.Ioi A)
    have hpre : (· + A) ⁻¹' Set.Ioi A = Set.Ioi (0 : ℝ) := by
      ext x; simp
    rw [hpre] at hshift
    rw [← hshift]
    have hfac : (fun x : ℝ => Real.exp (-(x + A))) = fun x => Real.exp (-A) * Real.exp (-x) := by
      funext x; rw [← Real.exp_add]; congr 1; ring
    rw [hfac, MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hL : ∫ r in Set.Iio (-A), Real.exp (-|r|) = Real.exp (-A) := by
    have hcomp := integral_comp_neg_Ioi A (fun r : ℝ => Real.exp (-|r|))
    rw [MeasureTheory.integral_Iic_eq_integral_Iio] at hcomp
    have hcongr : ∫ r in Set.Ioi A, Real.exp (-|-r|) =
        ∫ r in Set.Ioi A, Real.exp (-|r|) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [abs_neg]
    linarith [hcomp, hcongr, hR]
  linarith

private theorem riemann_sum_error_of_exp_decay (φ : ℝ → ℝ) {D₁ y L : ℝ} {N : ℕ}
    (hD₁ : 0 ≤ D₁) (hL : 0 < L) (hN : 0 < N) (hh1 : L / (N : ℝ) ≤ 1)
    (hφ_cont : Continuous φ)
    (hderiv : ∀ s : ℝ, DifferentiableAt ℝ φ s ∧ ‖deriv φ s‖ ≤ D₁ * Real.exp (-|s|)) :
    |(L / (N : ℝ)) * ∑ k ∈ Finset.range N, φ (y + (k : ℝ) * (L / (N : ℝ))) -
        ∫ r in y..(y + L), φ r| ≤
      (L / (N : ℝ)) * D₁ * Real.exp 1 * 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let h : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL hN_pos
  let tk : ℕ → ℝ := fun k => y + (k : ℝ) * h
  have hsum_int :
      ∫ r in y..(y + L), φ r = ∑ k ∈ Finset.range N, ∫ r in tk k..tk (k + 1), φ r := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := tk) (n := N) (f := φ) (fun k _ => hφ_cont.intervalIntegrable _ _)
    have ht0 : tk 0 = y := by simp [tk]
    have htN : tk N = y + L := by
      dsimp only [tk, h]
      rw [mul_div_cancel₀ _ hN_pos.ne']
    rw [ht0, htN] at h1
    exact h1.symm
  have hpiece (k : ℕ) :
      |h * φ (tk k) - ∫ r in tk k..tk (k + 1), φ r| ≤
        h * D₁ * Real.exp 1 * ∫ r in tk k..tk (k + 1), Real.exp (-|r|) := by
    have htk_le : tk k ≤ tk (k + 1) := by dsimp only [tk]; push_cast; linarith
    have hdiff_len : tk (k + 1) - tk k = h := by dsimp only [tk]; push_cast; ring
    have hconst : h * φ (tk k) = ∫ _r in tk k..tk (k + 1), φ (tk k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff_len]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hφ_cont.intervalIntegrable _ _)]
    have hcont1 : Continuous (fun r : ℝ => |φ (tk k) - φ r|) :=
      continuous_abs.comp (continuous_const.sub hφ_cont)
    have hcont2 : Continuous (fun r : ℝ => h * D₁ * Real.exp 1 * Real.exp (-|r|)) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_abs.neg)
    have habs_le : |∫ r in tk k..tk (k + 1), (φ (tk k) - φ r)| ≤
        ∫ r in tk k..tk (k + 1), (h * D₁ * Real.exp 1 * Real.exp (-|r|)) := by
      calc |∫ r in tk k..tk (k + 1), (φ (tk k) - φ r)|
          ≤ ∫ r in tk k..tk (k + 1), |φ (tk k) - φ r| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm
                (f := fun r => φ (tk k) - φ r) htk_le
        _ ≤ ∫ r in tk k..tk (k + 1), (h * D₁ * Real.exp 1 * Real.exp (-|r|)) := by
            refine intervalIntegral.integral_mono_on htk_le
              (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun r hr => ?_
            have hmv : ‖φ (tk k) - φ r‖ ≤
                (D₁ * Real.exp 1 * Real.exp (-|r|)) * ‖tk k - r‖ := by
              refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (tk k) (tk (k + 1)))
                (fun s _ => (hderiv s).1) (fun s hs => ?_) (convex_Icc _ _)
                hr ⟨le_rfl, htk_le⟩
              refine (hderiv s).2.trans ?_
              have hdist : |r| - 1 ≤ |s| := by
                have hsr : |r - s| ≤ 1 := by
                  rw [abs_le]
                  constructor <;> linarith [hr.1, hr.2, hs.1, hs.2, hh1]
                have htri := abs_sub_abs_le_abs_sub r s
                linarith
              have hexp : Real.exp (-|s|) ≤ Real.exp 1 * Real.exp (-|r|) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith)
              have := mul_le_mul_of_nonneg_left hexp hD₁
              linarith
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (tk k) r] at hmv
            have hrlen : |r - tk k| ≤ h := by
              rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
            calc |φ (tk k) - φ r| ≤ (D₁ * Real.exp 1 * Real.exp (-|r|)) * h :=
                  hmv.trans (mul_le_mul_of_nonneg_left hrlen (by positivity))
              _ = h * D₁ * Real.exp 1 * Real.exp (-|r|) := by ring
    rwa [intervalIntegral.integral_const_mul] at habs_le
  change |h * ∑ k ∈ Finset.range N, φ (tk k) - ∫ r in y..(y + L), φ r| ≤ h * D₁ * Real.exp 1 * 2
  rw [Finset.mul_sum, hsum_int, ← Finset.sum_sub_distrib]
  have hsum_abs : |∑ k ∈ Finset.range N, (h * φ (tk k) - ∫ r in tk k..tk (k + 1), φ r)| ≤
      ∑ k ∈ Finset.range N, (h * D₁ * Real.exp 1 * ∫ r in tk k..tk (k + 1), Real.exp (-|r|)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hpiece k)
  rw [← Finset.mul_sum] at hsum_abs
  have hsum_exp : ∑ k ∈ Finset.range N, ∫ r in tk k..tk (k + 1), Real.exp (-|r|) =
      ∫ r in y..(y + L), Real.exp (-|r|) := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := tk) (n := N) (f := fun r : ℝ => Real.exp (-|r|))
      (fun k _ => (Real.continuous_exp.comp continuous_abs.neg).intervalIntegrable _ _)
    have ht0 : tk 0 = y := by simp [tk]
    have htN : tk N = y + L := by dsimp only [tk, h]; rw [mul_div_cancel₀ _ hN_pos.ne']
    rw [ht0, htN] at h1
    exact h1
  rw [hsum_exp] at hsum_abs
  have hint_le2 : ∫ r in y..(y + L), Real.exp (-|r|) ≤ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integrable_exp_neg_abs.2]
    exact MeasureTheory.setIntegral_le_integral integrable_exp_neg_abs.1
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  exact hsum_abs.trans (mul_le_mul_of_nonneg_left hint_le2 (by positivity))

private theorem seedFourier_rapidity_uniform_constants :
    ∃ (r₀ A₀ h₀ : ℝ), 0 < r₀ ∧ 0 < A₀ ∧ 0 < h₀ ∧
      ∀ (M p₁ p₂ L : ℝ) (N : ℕ),
        r₀ / 2 ≤ M → M ≤ r₀ → p₁ ^ 2 + p₂ ^ 2 ≤ r₀ ^ 2 →
        4 * A₀ ≤ L → 0 < N → L / (N : ℝ) ≤ h₀ →
        ∀ y ∈ Set.Icc (-L + A₀) (-A₀),
          1 / (2 * L) ≤
            (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
              (FourierTransform.fourierInv (toComplexSchwartz seedTestFn)
                (rapCurve M p₁ p₂ (y + (k : ℝ) * (L / (N : ℝ))))).re := by
  let F : SchwartzMap PhysProof.PauliJordan.Position ℂ :=
    FourierTransform.fourierInv (toComplexSchwartz seedTestFn)
  let I₀ : ℝ := (F 0).re
  have hI₀ : 0 < I₀ := seedFourier_zero_pos
  have hcontF : Continuous (fun k : PhysProof.PauliJordan.Position => (F k).re) :=
    Complex.continuous_re.comp F.continuous
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp (hcontF.continuousAt (x := 0))
    (I₀ / 2) (half_pos hI₀)
  let δ : ℝ := δ' / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hnear : ∀ k : PhysProof.PauliJordan.Position, ‖k‖ ≤ 3 * δ → I₀ / 2 ≤ (F k).re := by
    intro k hk
    have hlt : dist k 0 < δ' := by
      rw [dist_zero_right]; dsimp only [δ] at hk; linarith
    have hd := hδ' hlt
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  let C₀ : ℝ := SchwartzMap.seminorm ℝ 1 0 F
  let C₁ : ℝ := SchwartzMap.seminorm ℝ 2 1 F
  have hC₀ : 0 ≤ C₀ := apply_nonneg (SchwartzMap.seminorm ℝ 1 0) F
  have hC₁ : 0 ≤ C₁ := apply_nonneg (SchwartzMap.seminorm ℝ 2 1) F
  let r₀ : ℝ := min (δ / 2) (δ * Real.exp (-((4 * C₀ / δ + 2) / I₀)))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (mul_pos hδ_pos (Real.exp_pos _))
  have hr₀_le_half : r₀ ≤ δ / 2 := min_le_left _ _
  have hr₀_le_exp : r₀ ≤ δ * Real.exp (-((4 * C₀ / δ + 2) / I₀)) := min_le_right _ _
  let A₀ : ℝ := max 1 (Real.log (8 * C₀ / r₀ + 1))
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let D₁ : ℝ := 8 * C₁ / r₀
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  let h₀ : ℝ := min 1 (1 / (4 * Real.exp 1 * D₁ + 1))
  have hh₀_pos : 0 < h₀ := lt_min one_pos (by positivity)
  refine ⟨r₀, A₀, h₀, hr₀_pos, hA₀_pos, hh₀_pos, fun M p₁ p₂ L N hM_lo hM_hi hp_le hL hN hh y hy => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (half_pos hr₀_pos) hM_lo
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let φ : ℝ → ℝ := fun r => (F (rapCurve M p₁ p₂ r)).re
  have hφ_bound (r : ℝ) : |φ r| ≤ (2 * C₀ / M) * Real.exp (-|r|) := by
    have h1 : |φ r| ≤ ‖F (rapCurve M p₁ p₂ r)‖ := Complex.abs_re_le_norm _
    have h2 : ‖rapCurve M p₁ p₂ r‖ * ‖F (rapCurve M p₁ p₂ r)‖ ≤ C₀ := by
      simpa only [pow_one, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 1 0 F (rapCurve M p₁ p₂ r)
    have hkn : M / 2 * Real.exp |r| ≤ ‖rapCurve M p₁ p₂ r‖ := norm_rapCurve_ge hM_pos p₁ p₂ r
    have hkn_pos : 0 < M / 2 * Real.exp |r| := mul_pos (half_pos hM_pos) (Real.exp_pos _)
    have h3 : (M / 2 * Real.exp |r|) * ‖F (rapCurve M p₁ p₂ r)‖ ≤ C₀ :=
      (mul_le_mul_of_nonneg_right hkn (norm_nonneg _)).trans h2
    have h4 : ‖F (rapCurve M p₁ p₂ r)‖ ≤ C₀ / (M / 2 * Real.exp |r|) :=
      (le_div_iff₀ hkn_pos).mpr (by linarith)
    calc |φ r| ≤ C₀ / (M / 2 * Real.exp |r|) := h1.trans h4
      _ = (2 * C₀ / M) * Real.exp (-|r|) := by rw [Real.exp_neg]; field_simp [hM_pos.ne']
  have hφ_cont : Continuous φ := by
    refine hcontF.comp ?_
    unfold rapCurve
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul Real.continuous_cosh
    · exact continuous_const.mul Real.continuous_sinh
    · exact continuous_const
    · exact continuous_const
  have hφ_int : MeasureTheory.Integrable φ :=
    (integrable_exp_neg_abs.1.const_mul (2 * C₀ / M)).mono' hφ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using hφ_bound r)
  have hfull_ge : (2 : ℝ) ≤ ∫ r : ℝ, φ r := by
    let AM : ℝ := Real.log (δ / M)
    have hδM_ge2 : (2 : ℝ) ≤ δ / M := by
      rw [le_div_iff₀ hM_pos]; linarith
    have hAM_pos : 0 < AM := Real.log_pos (by linarith)
    have hlog_ge : (4 * C₀ / δ + 2) / I₀ ≤ AM := by
      have h1 : Real.exp ((4 * C₀ / δ + 2) / I₀) ≤ δ / M := by
        rw [le_div_iff₀ hM_pos]
        calc Real.exp ((4 * C₀ / δ + 2) / I₀) * M
            = M * Real.exp ((4 * C₀ / δ + 2) / I₀) := mul_comm _ _
          _ ≤ r₀ * Real.exp ((4 * C₀ / δ + 2) / I₀) :=
              mul_le_mul_of_nonneg_right hM_hi (Real.exp_pos _).le
          _ ≤ (δ * Real.exp (-((4 * C₀ / δ + 2) / I₀))) *
                Real.exp ((4 * C₀ / δ + 2) / I₀) :=
              mul_le_mul_of_nonneg_right hr₀_le_exp (Real.exp_pos _).le
          _ = δ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hmid_pt : ∀ r ∈ Set.Icc (-AM) AM, I₀ / 2 ≤ φ r := fun r hr => by
      have habs : |r| ≤ AM := abs_le.mpr hr
      have hexp_le : Real.exp |r| ≤ δ / M := by
        calc Real.exp |r| ≤ Real.exp AM := Real.exp_le_exp.mpr habs
          _ = δ / M := Real.exp_log (by positivity)
      have hcosh : M * Real.cosh r ≤ δ := by
        have hce : Real.cosh r ≤ Real.exp |r| := by
          rw [Real.cosh_eq]
          rcases le_total r 0 with hle | hle
          · rw [abs_of_nonpos hle]
            have : Real.exp r ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
            linarith
          · rw [abs_of_nonneg hle]
            have : Real.exp (-r) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
            linarith
        have h1 : M * Real.cosh r ≤ M * (δ / M) :=
          mul_le_mul_of_nonneg_left (hce.trans hexp_le) hM_pos.le
        rwa [mul_div_cancel₀ _ hM_pos.ne'] at h1
      have hsinh : |M * Real.sinh r| ≤ δ := by
        rw [abs_mul, abs_of_pos hM_pos]
        have hsc : |Real.sinh r| ≤ Real.cosh r := by
          rw [abs_le]
          have h1 := Real.sinh_eq r
          have h2 := Real.cosh_eq r
          constructor <;> linarith [Real.exp_pos r, Real.exp_pos (-r)]
        exact (mul_le_mul_of_nonneg_left hsc hM_pos.le).trans hcosh
      have hnorm_le : ‖rapCurve M p₁ p₂ r‖ ≤ 3 * δ := by
        have hsq : ‖rapCurve M p₁ p₂ r‖ ^ 2 ≤ (3 * δ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_four, rapCurve, Real.norm_eq_abs, sq_abs,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          have hs1 : (M * Real.cosh r) ^ 2 ≤ δ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hM_pos.le (Real.cosh_pos r).le) hcosh 2
          have hs2 : (M * Real.sinh r) ^ 2 ≤ δ ^ 2 := by
            rw [← sq_abs (M * Real.sinh r)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsinh 2
          have hs3 : p₁ ^ 2 + p₂ ^ 2 ≤ δ ^ 2 := by
            have : r₀ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hr₀_pos.le (by linarith) 2
            linarith
          nlinarith [hδ_pos]
        nlinarith [norm_nonneg (rapCurve M p₁ p₂ r), hδ_pos]
      exact hnear _ hnorm_le
    have hsplit : ∫ r : ℝ, φ r =
        (∫ r in Set.Icc (-AM) AM, φ r) + ∫ r in {r : ℝ | AM < |r|}, φ r := by
      have hcompl : (Set.Icc (-AM) AM : Set ℝ)ᶜ = {r : ℝ | AM < |r|} := by
        ext r
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
      rw [← hcompl, MeasureTheory.integral_add_compl measurableSet_Icc hφ_int]
    have hmid_int : I₀ * AM ≤ ∫ r in Set.Icc (-AM) AM, φ r := by
      have h1 : ∫ _r in Set.Icc (-AM) AM, (I₀ / 2) ≤ ∫ r in Set.Icc (-AM) AM, φ r :=
        MeasureTheory.setIntegral_mono_on
          (MeasureTheory.integrableOn_const (hs := by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
          hφ_int.integrableOn measurableSet_Icc hmid_pt
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
      linarith
    have htail_int : |∫ r in {r : ℝ | AM < |r|}, φ r| ≤ 4 * C₀ / δ := by
      have hS : MeasurableSet {r : ℝ | AM < |r|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have h1 : |∫ r in {r : ℝ | AM < |r|}, φ r| ≤
          ∫ r in {r : ℝ | AM < |r|}, (2 * C₀ / M) * Real.exp (-|r|) := by
        calc |∫ r in {r : ℝ | AM < |r|}, φ r|
            ≤ ∫ r in {r : ℝ | AM < |r|}, |φ r| := by
              simpa only [Real.norm_eq_abs] using
                MeasureTheory.norm_integral_le_integral_norm (μ := MeasureTheory.volume.restrict _) φ
          _ ≤ ∫ r in {r : ℝ | AM < |r|}, (2 * C₀ / M) * Real.exp (-|r|) :=
              MeasureTheory.setIntegral_mono_on hφ_int.norm.integrableOn
                (integrable_exp_neg_abs.1.const_mul (2 * C₀ / M)).integrableOn hS
                (fun r _ => hφ_bound r)
      rw [MeasureTheory.integral_const_mul, setIntegral_exp_neg_abs_tail hAM_pos.le] at h1
      have hexpAM : Real.exp (-AM) = M / δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [hexpAM] at h1
      have hcalc : (2 * C₀ / M) * (2 * (M / δ)) = 4 * C₀ / δ := by
        field_simp [hM_pos.ne', hδ_pos.ne']; ring
      linarith
    have hIAM : 4 * C₀ / δ + 2 ≤ I₀ * AM := by
      have := mul_le_mul_of_nonneg_left hlog_ge hI₀.le
      rwa [mul_div_cancel₀ _ hI₀.ne'] at this
    linarith [(abs_le.mp htail_int).1]
  have hinterval_ge : (1 : ℝ) ≤ ∫ r in y..(y + L), φ r := by
    have hsub : Set.Icc (-A₀) A₀ ⊆ Set.Icc y (y + L) := fun r hr =>
      ⟨by linarith [hy.2, hr.1], by linarith [hy.1, hr.2]⟩
    have hcompl_sub : (Set.Icc y (y + L) : Set ℝ)ᶜ ⊆ {r : ℝ | A₀ < |r|} := fun r hr => by
      simp only [Set.mem_compl_iff] at hr
      have hnot : r ∉ Set.Icc (-A₀) A₀ := fun h => hr (hsub h)
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      simp only [Set.mem_ofPred_eq, lt_abs]
      rcases hnot with h1 | h2
      · right; linarith
      · left; exact h2
    have hS : MeasurableSet {r : ℝ | A₀ < |r|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hsplit : ∫ r : ℝ, φ r =
        (∫ r in Set.Icc y (y + L), φ r) + ∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, φ r :=
      (MeasureTheory.integral_add_compl measurableSet_Icc hφ_int).symm
    have htail_le : |∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, φ r| ≤ 1 := by
      have h1 : |∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, φ r| ≤
          ∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, (2 * C₀ / M) * Real.exp (-|r|) := by
        calc |∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, φ r|
            ≤ ∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, |φ r| := by
              simpa only [Real.norm_eq_abs] using
                MeasureTheory.norm_integral_le_integral_norm (μ := MeasureTheory.volume.restrict _) φ
          _ ≤ ∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, (2 * C₀ / M) * Real.exp (-|r|) :=
              MeasureTheory.setIntegral_mono_on hφ_int.norm.integrableOn
                (integrable_exp_neg_abs.1.const_mul (2 * C₀ / M)).integrableOn
                measurableSet_Icc.compl (fun r _ => hφ_bound r)
      have h2 : ∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, (2 * C₀ / M) * Real.exp (-|r|) ≤
          (2 * C₀ / M) * (2 * Real.exp (-A₀)) := by
        calc ∫ r in (Set.Icc y (y + L) : Set ℝ)ᶜ, (2 * C₀ / M) * Real.exp (-|r|)
            ≤ ∫ r in {r : ℝ | A₀ < |r|}, (2 * C₀ / M) * Real.exp (-|r|) :=
              MeasureTheory.setIntegral_mono_set
                (integrable_exp_neg_abs.1.const_mul (2 * C₀ / M)).integrableOn
                (Filter.Eventually.of_forall fun r => by positivity)
                (Filter.Eventually.of_forall hcompl_sub)
          _ = (2 * C₀ / M) * (2 * Real.exp (-A₀)) := by
              rw [MeasureTheory.integral_const_mul, setIntegral_exp_neg_abs_tail hA₀_pos.le]
      have hA₀_log : Real.log (8 * C₀ / r₀ + 1) ≤ A₀ := le_max_right _ _
      have hexpA₀ : Real.exp (-A₀) ≤ (8 * C₀ / r₀ + 1)⁻¹ := by
        rw [Real.exp_neg]
        apply inv_anti₀ (by positivity)
        calc 8 * C₀ / r₀ + 1 = Real.exp (Real.log (8 * C₀ / r₀ + 1)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp A₀ := Real.exp_le_exp.mpr hA₀_log
      have hM_inv : 2 * C₀ / M ≤ 4 * C₀ / r₀ := by
        rw [div_le_div_iff₀ hM_pos hr₀_pos]
        nlinarith [hM_lo, hC₀]
      have h3 : (2 * C₀ / M) * (2 * Real.exp (-A₀)) ≤
          (8 * C₀ / r₀) * (8 * C₀ / r₀ + 1)⁻¹ := by
        calc (2 * C₀ / M) * (2 * Real.exp (-A₀))
            ≤ (4 * C₀ / r₀) * (2 * (8 * C₀ / r₀ + 1)⁻¹) :=
              mul_le_mul hM_inv (mul_le_mul_of_nonneg_left hexpA₀ zero_le_two)
                (by positivity) (by positivity)
          _ = (8 * C₀ / r₀) * (8 * C₀ / r₀ + 1)⁻¹ := by ring
      have h4 : (8 * C₀ / r₀) * (8 * C₀ / r₀ + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      linarith
    have hIcc_eq : ∫ r in Set.Icc y (y + L), φ r = ∫ r in y..(y + L), φ r := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
    linarith [(abs_le.mp htail_le).2]
  have hderiv_bound (s : ℝ) :
      DifferentiableAt ℝ φ s ∧ ‖deriv φ s‖ ≤ D₁ * Real.exp (-|s|) := by
    let γ : ℝ → PhysProof.PauliJordan.Position := fun t => rapCurve M p₁ p₂ t
    let γ' : PhysProof.PauliJordan.Position := WithLp.toLp 2 ![M * Real.sinh s, M * Real.cosh s, 0, 0]
    have hγ_d : HasDerivAt γ γ' s := by
      have hpi : HasDerivAt (fun t : ℝ => (![M * Real.cosh t, M * Real.sinh t, p₁, p₂] : Fin 4 → ℝ))
          ![M * Real.sinh s, M * Real.cosh s, 0, 0] s := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · exact (Real.hasDerivAt_cosh s).const_mul M
        · exact (Real.hasDerivAt_sinh s).const_mul M
        · exact hasDerivAt_const s p₁
        · exact hasDerivAt_const s p₂
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s hpi
    have hF_d : HasFDerivAt (F : PhysProof.PauliJordan.Position → ℂ)
        (fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s)) (γ s) :=
      (F.smooth'.differentiable (by simp) (γ s)).hasFDerivAt
    have hφ_d : HasDerivAt φ
        (Complex.reCLM (fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s) γ')) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hF_d.comp_hasDerivAt s hγ_d)
    refine ⟨hφ_d.differentiableAt, ?_⟩
    rw [hφ_d.deriv]
    have h1 : ‖Complex.reCLM (fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s) γ')‖ ≤
        ‖fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s)‖ * ‖γ'‖ :=
      (Complex.abs_re_le_norm _).trans ((fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s)).le_opNorm γ')
    have hγ'_le : ‖γ'‖ ≤ 2 * ‖γ s‖ := by
      have hsq : ‖γ'‖ ^ 2 ≤ (2 * ‖γ s‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, γ', γ, rapCurve, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg (M * Real.cosh s),
          sq_nonneg (M * Real.sinh s)]
      nlinarith [norm_nonneg γ', norm_nonneg (γ s)]
    have hF_semi : ‖γ s‖ ^ 2 * ‖fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s)‖ ≤ C₁ := by
      simpa only [norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℝ 2 1 F (γ s)
    have hkn : M / 2 * Real.exp |s| ≤ ‖γ s‖ := norm_rapCurve_ge hM_pos p₁ p₂ s
    have hkn_pos : 0 < ‖γ s‖ := lt_of_lt_of_le (mul_pos (half_pos hM_pos) (Real.exp_pos _)) hkn
    have hfd_le : ‖fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s)‖ ≤ C₁ / ‖γ s‖ ^ 2 :=
      (le_div_iff₀ (pow_pos hkn_pos 2)).mpr (by linarith)
    calc ‖Complex.reCLM (fderiv ℝ (F : PhysProof.PauliJordan.Position → ℂ) (γ s) γ')‖
        ≤ (C₁ / ‖γ s‖ ^ 2) * (2 * ‖γ s‖) :=
          h1.trans (mul_le_mul hfd_le hγ'_le (norm_nonneg _) (by positivity))
      _ = 2 * C₁ / ‖γ s‖ := by field_simp [hkn_pos.ne']
      _ ≤ 2 * C₁ / (M / 2 * Real.exp |s|) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos (half_pos hM_pos) (Real.exp_pos _)) hkn
      _ = (4 * C₁ / M) * Real.exp (-|s|) := by rw [Real.exp_neg]; field_simp [hM_pos.ne']; ring
      _ ≤ D₁ * Real.exp (-|s|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          dsimp only [D₁]
          rw [div_le_div_iff₀ hM_pos hr₀_pos]
          nlinarith [hM_lo, hC₁]
  let h : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL_pos hN_pos
  have hh_le1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have htot_err :
      |h * ∑ k ∈ Finset.range N, φ (y + (k : ℝ) * h) - ∫ r in y..(y + L), φ r| ≤ 1 / 2 := by
    have herr :=
      riemann_sum_error_of_exp_decay φ (y := y) hD₁ hL_pos hN hh_le1 hφ_cont hderiv_bound
    have hh_bound : h ≤ 1 / (4 * Real.exp 1 * D₁ + 1) := hh.trans (min_le_right _ _)
    have hfinal : h * D₁ * Real.exp 1 * 2 ≤ 1 / 2 := by
      have hden : 0 < 4 * Real.exp 1 * D₁ + 1 := by positivity
      have hm := (le_div_iff₀ hden).mp hh_bound
      nlinarith [Real.exp_pos (1 : ℝ), hD₁, hh_pos]
    exact herr.trans hfinal
  have hsum_ge : 1 / 2 ≤ h * ∑ k ∈ Finset.range N, φ (y + (k : ℝ) * h) := by
    linarith [(abs_le.mp htot_err).1]
  have hscale : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, φ (y + (k : ℝ) * h) =
      (h * ∑ k ∈ Finset.range N, φ (y + (k : ℝ) * h)) / L := by
    rw [mul_div_right_comm]
    refine congrArg (· * ∑ k ∈ Finset.range N, φ (y + (k : ℝ) * h)) ?_
    dsimp only [h]
    field_simp [hL_pos.ne', hN_pos.ne']
  rw [hscale, div_le_div_iff₀ (mul_pos two_pos hL_pos) hL_pos]
  nlinarith [hsum_ge, hL_pos]

private def boostAvgTestFn (L : ℝ) (N : ℕ) (f : SchwartzSpace4) : SchwartzSpace4 :=
  ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N,
    poincareActTestFn (0, xBoost ((k : ℝ) * (L / (N : ℝ)))) f

private theorem massShellRestrictionFn_poincareActTestFn_boost (μ : ℝ) (hμ : 0 < μ)
    (s : ℝ) (f : SchwartzSpace4) (p : PhysProof.PauliJordan.Momentum) :
    massShellRestrictionFn μ hμ (poincareActTestFn (0, xBoost s) f) p =
      massShellRestrictionFn μ hμ f
        (PhysProof.FockAntiunitary.lorentzShellMap μ (sl2c_to_lorentz (xBoost s)) p) := by
  have hFourier (q : SchwartzSpace4) (z : PhysProof.PauliJordan.Position) :
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun y => (q y : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, PhysProof.PoincareFourierAction.fourierInv_poincareActTestFn ((0, xBoost s) : PoincareCover),
    hFourier, ← PhysProof.FockAntiunitary.embed_lorentzShellMap μ hμ (sl2c_to_lorentz (xBoost s)) p]
  simp only [WithLp.toLp_zero, inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul]

private def boostAvgWt (N : ℕ) : ℂ := (((N : ℝ)⁻¹ : ℝ) : ℂ)

private def boostAvgStep (L : ℝ) (N : ℕ) (k : ℕ) : ℝ := (k : ℝ) * (L / (N : ℝ))

private theorem massShellRestrictionFn_boostAvgTestFn (μ : ℝ) (hμ : 0 < μ)
    (L : ℝ) (N : ℕ) (f : SchwartzSpace4) (p : PhysProof.PauliJordan.Momentum) :
    massShellRestrictionFn μ hμ (boostAvgTestFn L N f) p =
      boostAvgWt N * ∑ k ∈ Finset.range N,
        massShellRestrictionFn μ hμ f
          (PhysProof.FockAntiunitary.lorentzShellMap μ
            (sl2c_to_lorentz (xBoost (boostAvgStep L N k))) p) := by
  dsimp only [boostAvgTestFn, boostAvgWt, boostAvgStep]
  rw [congrFun (massShellRestrictionFn_smul μ hμ ((N : ℝ)⁻¹) _) p]
  change (((N : ℝ)⁻¹ : ℝ) : ℂ) * massShellRestrictionFn μ hμ
      (∑ k ∈ Finset.range N, poincareActTestFn (0, xBoost ((k : ℝ) * (L / (N : ℝ)))) f) p = _
  refine congrArg ((((N : ℝ)⁻¹ : ℝ) : ℂ) * ·) ?_
  induction Finset.range N using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := congrFun (massShellRestrictionFn_smul μ hμ 0 (0 : SchwartzSpace4)) p
    simpa only [zero_smul, Complex.ofReal_zero, Pi.smul_apply, smul_eq_mul, zero_mul] using h0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      congrFun (massShellRestrictionFn_add μ hμ _ _) p, Pi.add_apply, ih,
      massShellRestrictionFn_poincareActTestFn_boost]

private theorem lorentzShellMap_xBoost_rapCurve (μ : ℝ) (hμ : 0 < μ)
    (p₁ p₂ y s : ℝ) :
    let M : ℝ := Real.sqrt (p₁ ^ 2 + p₂ ^ 2 + μ ^ 2)
    massShellEmbed μ hμ
      (PhysProof.FockAntiunitary.lorentzShellMap μ (sl2c_to_lorentz (xBoost s))
        (WithLp.toLp 2 ![M * Real.sinh y, p₁, p₂])) =
      rapCurve M p₁ p₂ (y + s) := by
  intro M
  have hM_sq : M ^ 2 = p₁ ^ 2 + p₂ ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  let p : PhysProof.PauliJordan.Momentum := WithLp.toLp 2 ![M * Real.sinh y, p₁, p₂]
  have hω : onShellEnergy μ hμ p = M * Real.cosh y := by
    unfold onShellEnergy
    have hnsq : ‖p‖ ^ 2 + μ ^ 2 = (M * Real.cosh y) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, p, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hM_sq, Real.cosh_sq_sub_sinh_sq y]
    rw [hnsq, Real.sqrt_sq (mul_nonneg hM_pos.le (Real.cosh_pos y).le)]
  have hq : PhysProof.FockAntiunitary.lorentzShellMap μ (sl2c_to_lorentz (xBoost s)) p =
      WithLp.toLp 2 ![M * Real.sinh (y + s), p₁, p₂] := by
    apply WithLp.ofLp_injective 2
    ext i
    change (PhysProof.MassShellLorentz.transposeLorentz (sl2c_to_lorentz (xBoost s))).val.mulVec
      (WithLp.ofLp (PhysProof.MassShellLorentz.shell μ p)) i.succ = _
    rw [PhysProof.MassShellLorentz.transposeLorentz_val, sl2c_to_lorentz_xBoost_transpose,
      sl2c_to_lorentz_xBoost_val]
    have hsh0 : WithLp.ofLp (PhysProof.MassShellLorentz.shell μ p) 0 = M * Real.cosh y := by
      change PhysProof.MassShellLorentz.energy μ p = M * Real.cosh y
      exact hω
    have hsh1 : WithLp.ofLp (PhysProof.MassShellLorentz.shell μ p) 1 = M * Real.sinh y := rfl
    have hsh2 : WithLp.ofLp (PhysProof.MassShellLorentz.shell μ p) 2 = p₁ := rfl
    have hsh3 : WithLp.ofLp (PhysProof.MassShellLorentz.shell μ p) 3 = p₂ := rfl
    fin_cases i
    · have hl : (Matrix.of ![![Real.cosh s, Real.sinh s, 0, 0], ![Real.sinh s, Real.cosh s, 0, 0],
            ![0, 0, 1, 0], ![0, 0, 0, 1]]).mulVec
            (WithLp.ofLp (PhysProof.MassShellLorentz.shell μ p)) 1 =
          Real.sinh s * (M * Real.cosh y) + Real.cosh s * (M * Real.sinh y) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hsh0, hsh1, hsh2, hsh3]
      change (Matrix.of ![![Real.cosh s, Real.sinh s, 0, 0], ![Real.sinh s, Real.cosh s, 0, 0],
            ![0, 0, 1, 0], ![0, 0, 0, 1]]).mulVec
            (WithLp.ofLp (PhysProof.MassShellLorentz.shell μ p)) 1 = M * Real.sinh (y + s)
      rw [hl, Real.sinh_add]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hsh0, hsh1, hsh2, hsh3]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hsh0, hsh1, hsh2, hsh3]
  rw [hq]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change onShellEnergy μ hμ (WithLp.toLp 2 ![M * Real.sinh (y + s), p₁, p₂]) =
      M * Real.cosh (y + s)
    unfold onShellEnergy
    have hnsq : ‖(WithLp.toLp 2 ![M * Real.sinh (y + s), p₁, p₂] :
        PhysProof.PauliJordan.Momentum)‖ ^ 2 + μ ^ 2 = (M * Real.cosh (y + s)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hM_sq, Real.cosh_sq_sub_sinh_sq (y + s)]
    rw [hnsq, Real.sqrt_sq (mul_nonneg hM_pos.le (Real.cosh_pos _).le)]
  · rfl
  · rfl
  · rfl

private theorem boostAvgTestFn_massShell_norm_sq_ge :
    ∃ (r₀ A₀ h₀ c₀ : ℝ), 0 < r₀ ∧ 0 < A₀ ∧ 0 < h₀ ∧ 0 < c₀ ∧
      ∀ (μ : ℝ) (hμ : 0 < μ) (L : ℝ) (N : ℕ),
        μ ≤ r₀ / 4 → 4 * A₀ ≤ L → 0 < N → L / (N : ℝ) ≤ h₀ →
        c₀ / L ≤ ‖massShellRestriction μ hμ (boostAvgTestFn L N seedTestFn)‖ ^ 2 := by
  obtain ⟨r₀, A₀, h₀, hr₀, hA₀, hh₀, hpt_ge⟩ := seedFourier_rapidity_uniform_constants
  let c₀ : ℝ := r₀ ^ 2 / 1024
  refine ⟨r₀, A₀, h₀, c₀, hr₀, hA₀, hh₀, by dsimp only [c₀]; positivity,
    fun μ hμ L N hμ_le hL hN hh => ?_⟩
  have hL_pos : 0 < L := by linarith
  let g := boostAvgTestFn L N seedTestFn
  let H : PhysProof.PauliJordan.Momentum → ℝ := fun p =>
    ‖massShellRestrictionFn μ hμ g p‖ ^ 2 * (1 / (2 * onShellEnergy μ hμ p))
  have hH_nn (p : PhysProof.PauliJordan.Momentum) : 0 ≤ H p :=
    mul_nonneg (sq_nonneg _) (massShellDensity_pos μ hμ p).le
  obtain ⟨_, hH_int_m, hnorm_eq⟩ := massShellRestrictionFn_sq_density_bound μ hμ g
  dsimp only [massShellWt] at hH_int_m hnorm_eq
  rw [hnorm_eq, integral_mom_eq_triple]
  let Q₁ : Set ℝ := Set.Icc (r₀ / 2) (5 * r₀ / 8)
  let Q₂ : Set ℝ := Set.Icc 0 (r₀ / 8)
  let H3 : ℝ × (ℝ × ℝ) → ℝ := fun q => H (WithLp.toLp 2 ![q.1, q.2.1, q.2.2])
  have hH3_int : MeasureTheory.Integrable H3 := by
    have heq : H3 = H ∘ momToTriple.symm := funext fun ⟨a, b, c⟩ => by
      simp only [Function.comp_apply, H3, momToTriple_symm_apply]
    rw [heq]
    exact (momToTriple_measurePreserving.symm.integrable_comp_emb
      momToTriple.symm.measurableEmbedding).mpr hH_int_m
  have hswap : ∫ q : ℝ × (ℝ × ℝ), H3 q =
      ∫ y : ℝ × ℝ, ∫ p₀ : ℝ, H3 (p₀, y) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hH3_int]
  rw [hswap]
  have hslice_ge (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Q₁) (hp₂ : p₂ ∈ Q₂) :
      1 / (16 * L) ≤ ∫ p₀ : ℝ, H3 (p₀, (p₁, p₂)) := by
    let M : ℝ := Real.sqrt (p₁ ^ 2 + p₂ ^ 2 + μ ^ 2)
    have hM_sq : M ^ 2 = p₁ ^ 2 + p₂ ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
    have hM_lo : r₀ / 2 ≤ M := by
      have hsq : (r₀ / 2) ^ 2 ≤ M ^ 2 := by
        rw [hM_sq]; nlinarith [hp₁.1, hr₀, sq_nonneg p₂, sq_nonneg μ]
      nlinarith [hr₀]
    have hp_sq : p₁ ^ 2 + p₂ ^ 2 ≤ r₀ ^ 2 := by
      nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hr₀]
    have hM_hi : M ≤ r₀ := by
      have hsq : M ^ 2 ≤ r₀ ^ 2 := by
        rw [hM_sq]; nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hμ_le, hμ, hr₀]
      nlinarith [hr₀]
    let y₁ : ℝ := -L + A₀
    let y₂ : ℝ := -A₀
    have hy_le : y₁ ≤ y₂ := by dsimp only [y₁, y₂]; linarith
    let a₁ : ℝ := M * Real.sinh y₁
    let a₂ : ℝ := M * Real.sinh y₂
    have ha_le : a₁ ≤ a₂ :=
      mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hy_le) hM_pos.le
    have hslice_cont : Continuous (fun p₀ : ℝ => H3 (p₀, (p₁, p₂))) := by
      have hH_cont : Continuous H :=
        ((massShellRestrictionFn_continuous μ hμ g).norm.pow 2).mul
          (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff μ hμ).continuous)
            (fun p => (mul_pos two_pos (onShellEnergy_pos μ hμ p)).ne'))
      refine hH_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    have hsub : ∫ p₀ in a₁..a₂, H3 (p₀, (p₁, p₂)) =
        ∫ y in y₁..y₂, (M * Real.cosh y) * H3 (M * Real.sinh y, (p₁, p₂)) := by
      have hcv := intervalIntegral.integral_comp_mul_deriv'
        (f := fun y : ℝ => M * Real.sinh y) (f' := fun y : ℝ => M * Real.cosh y)
        (g := fun p₀ : ℝ => H3 (p₀, (p₁, p₂))) (a := y₁) (b := y₂)
        (fun y _ => (Real.hasDerivAt_sinh y).const_mul M)
        (continuous_const.mul Real.continuous_cosh).continuousOn hslice_cont.continuousOn
      refine hcv.symm.trans (intervalIntegral.integral_congr fun y _ => ?_)
      simp only [Function.comp_apply, mul_comm]
    have hslice_int : MeasureTheory.Integrable (fun p₀ : ℝ => H3 (p₀, (p₁, p₂))) := by
      have hH_nn3 (p₀ : ℝ) : 0 ≤ H3 (p₀, (p₁, p₂)) := hH_nn _
      let Fg := FourierTransform.fourierInv (toComplexSchwartz g)
      let S₀ := SchwartzMap.seminorm ℝ 0 0 Fg
      let S₂ := SchwartzMap.seminorm ℝ 2 0 Fg
      have hbd (p₀ : ℝ) : H3 (p₀, (p₁, p₂)) ≤
          (2 * S₀ ^ 2 + S₂ ^ 2) / (2 * μ) * (1 + p₀ ^ 2)⁻¹ := by
        let q : PhysProof.PauliJordan.Momentum := WithLp.toLp 2 ![p₀, p₁, p₂]
        have h0 : ‖massShellRestrictionFn μ hμ g q‖ ≤ S₀ := by
          change ‖Fg (massShellEmbed μ hμ q)‖ ≤ S₀
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
            SchwartzMap.le_seminorm ℝ 0 0 Fg (massShellEmbed μ hμ q)
        have h2 : p₀ ^ 2 * ‖massShellRestrictionFn μ hμ g q‖ ≤ S₂ := by
          have hle := SchwartzMap.le_seminorm ℝ 2 0 Fg (massShellEmbed μ hμ q)
          rw [norm_iteratedFDeriv_zero] at hle
          have hp0_le : p₀ ^ 2 ≤ ‖massShellEmbed μ hμ q‖ ^ 2 := by
            have hq0 : |p₀| ≤ ‖q‖ := by
              simpa only [q, Real.norm_eq_abs, Matrix.cons_val_zero] using
                PiLp.norm_apply_le (p := (2 : ENNReal)) q (0 : Fin 3)
            have h1 : |p₀| ≤ ‖massShellEmbed μ hμ q‖ := hq0.trans (massShellEmbed_norm_ge μ hμ q)
            rw [← sq_abs p₀]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          exact (mul_le_mul_of_nonneg_right hp0_le (norm_nonneg _)).trans hle
        have hcomb : (1 + p₀ ^ 2) * ‖massShellRestrictionFn μ hμ g q‖ ^ 2 ≤
            2 * S₀ ^ 2 + S₂ ^ 2 := by
          have hA : ‖massShellRestrictionFn μ hμ g q‖ ^ 2 ≤ S₀ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h0 2
          by_cases hp0 : |p₀| ≤ 1
          · have hp02 : p₀ ^ 2 ≤ 1 := by rw [← sq_abs p₀]; nlinarith [abs_nonneg p₀]
            have hprod : (1 + p₀ ^ 2) * ‖massShellRestrictionFn μ hμ g q‖ ^ 2 ≤
                2 * ‖massShellRestrictionFn μ hμ g q‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
            nlinarith [sq_nonneg S₂]
          · push Not at hp0
            have hp02 : (1 : ℝ) ≤ p₀ ^ 2 := by rw [← sq_abs p₀]; nlinarith
            have h1 : (p₀ ^ 2 * ‖massShellRestrictionFn μ hμ g q‖) ^ 2 ≤ S₂ ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
            have hdiff_nn : 0 ≤ (p₀ ^ 2 - 1) * (p₀ * ‖massShellRestrictionFn μ hμ g q‖) ^ 2 :=
              mul_nonneg (sub_nonneg.mpr hp02) (sq_nonneg _)
            have hB : p₀ ^ 2 * ‖massShellRestrictionFn μ hμ g q‖ ^ 2 ≤ S₂ ^ 2 := by
              nlinarith [h1, hdiff_nn]
            nlinarith [sq_nonneg S₀]
        have h1 : ‖massShellRestrictionFn μ hμ g q‖ ^ 2 ≤
            (2 * S₀ ^ 2 + S₂ ^ 2) * (1 + p₀ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
          exact hcomb
        calc H3 (p₀, (p₁, p₂)) =
              ‖massShellRestrictionFn μ hμ g q‖ ^ 2 * (1 / (2 * onShellEnergy μ hμ q)) := rfl
          _ ≤ ((2 * S₀ ^ 2 + S₂ ^ 2) * (1 + p₀ ^ 2)⁻¹) * (1 / (2 * μ)) :=
              mul_le_mul h1 (massShellDensity_le μ hμ q) (massShellDensity_pos μ hμ q).le
                (by positivity)
          _ = (2 * S₀ ^ 2 + S₂ ^ 2) / (2 * μ) * (1 + p₀ ^ 2)⁻¹ := by ring
      refine (integrable_inv_one_add_sq.const_mul ((2 * S₀ ^ 2 + S₂ ^ 2) / (2 * μ))).mono'
        hslice_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p₀ => ?_)
      rw [Real.norm_of_nonneg (hH_nn3 p₀)]
      exact hbd p₀
    have hge_sub : ∫ p₀ in a₁..a₂, H3 (p₀, (p₁, p₂)) ≤ ∫ p₀ : ℝ, H3 (p₀, (p₁, p₂)) := by
      rw [intervalIntegral.integral_of_le ha_le]
      exact MeasureTheory.setIntegral_le_integral hslice_int
        (Filter.Eventually.of_forall fun p₀ => hH_nn _)
    have hpt_y : ∀ y ∈ Set.Icc y₁ y₂,
        1 / (8 * L ^ 2) ≤ (M * Real.cosh y) * H3 (M * Real.sinh y, (p₁, p₂)) := by
      intro y hy
      let p : PhysProof.PauliJordan.Momentum := WithLp.toLp 2 ![M * Real.sinh y, p₁, p₂]
      have hω : onShellEnergy μ hμ p = M * Real.cosh y := by
        unfold onShellEnergy
        have hnsq : ‖p‖ ^ 2 + μ ^ 2 = (M * Real.cosh y) ^ 2 := by
          have hp2 : ‖p‖ ^ 2 = (M * Real.sinh y) ^ 2 + p₁ ^ 2 + p₂ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, p]
          rw [hp2]
          nlinarith [hM_sq, Real.cosh_sq_sub_sinh_sq y]
        rw [hnsq, Real.sqrt_sq (mul_nonneg hM_pos.le (Real.cosh_pos y).le)]
      have hcancel : (M * Real.cosh y) * H3 (M * Real.sinh y, (p₁, p₂)) =
          (1 / 2 : ℝ) * ‖massShellRestrictionFn μ hμ g p‖ ^ 2 := by
        change (M * Real.cosh y) * (‖massShellRestrictionFn μ hμ g p‖ ^ 2 *
          (1 / (2 * onShellEnergy μ hμ p))) = _
        rw [hω]
        have hmc : M * Real.cosh y ≠ 0 := (mul_pos hM_pos (Real.cosh_pos y)).ne'
        field_simp [hmc]
      rw [hcancel]
      have hre_ge : 1 / (2 * L) ≤ (massShellRestrictionFn μ hμ g p).re := by
        rw [massShellRestrictionFn_boostAvgTestFn]
        dsimp only [boostAvgWt, boostAvgStep]
        have hre_eq : ((((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.range N,
              massShellRestrictionFn μ hμ seedTestFn
                (PhysProof.FockAntiunitary.lorentzShellMap μ
                  (sl2c_to_lorentz (xBoost ((k : ℝ) * (L / (N : ℝ))))) p)).re =
            (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
              (FourierTransform.fourierInv (toComplexSchwartz seedTestFn)
                (rapCurve M p₁ p₂ (y + (k : ℝ) * (L / (N : ℝ))))).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.re_sum]
          refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ => ?_)
          unfold massShellRestrictionFn
          dsimp only [p, M]
          rw [lorentzShellMap_xBoost_rapCurve μ hμ p₁ p₂ y ((k : ℝ) * (L / (N : ℝ)))]
        rw [hre_eq]
        exact hpt_ge M p₁ p₂ L N hM_lo hM_hi hp_sq hL hN hh y hy
      have hnorm_ge : 1 / (2 * L) ≤ ‖massShellRestrictionFn μ hμ g p‖ :=
        hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hsq_ge : (1 / (2 * L)) ^ 2 ≤ ‖massShellRestrictionFn μ hμ g p‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnorm_ge 2
      have hcalc : (1 / 2 : ℝ) * (1 / (2 * L)) ^ 2 = 1 / (8 * L ^ 2) := by ring
      linarith
    have hint_y : 1 / (16 * L) ≤
        ∫ y in y₁..y₂, (M * Real.cosh y) * H3 (M * Real.sinh y, (p₁, p₂)) := by
      have h1 : ∫ _y in y₁..y₂, (1 / (8 * L ^ 2)) ≤
          ∫ y in y₁..y₂, (M * Real.cosh y) * H3 (M * Real.sinh y, (p₁, p₂)) :=
        intervalIntegral.integral_mono_on hy_le intervalIntegrable_const
          (((continuous_const.mul Real.continuous_cosh).mul
            (hslice_cont.comp (continuous_const.mul Real.continuous_sinh))).intervalIntegrable _ _)
          hpt_y
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hlen : L / 2 ≤ y₂ - y₁ := by dsimp only [y₁, y₂]; linarith
      have hprod : 1 / (16 * L) ≤ (y₂ - y₁) * (1 / (8 * L ^ 2)) := by
        calc 1 / (16 * L) = (L / 2) * (1 / (8 * L ^ 2)) := by field_simp [hL_pos.ne']; ring
          _ ≤ (y₂ - y₁) * (1 / (8 * L ^ 2)) := mul_le_mul_of_nonneg_right hlen (by positivity)
      linarith
    linarith
  have houter : c₀ / L ≤ ∫ y : ℝ × ℝ, ∫ p₀ : ℝ, H3 (p₀, y) := by
    have hint_outer : MeasureTheory.Integrable (fun y : ℝ × ℝ => ∫ p₀ : ℝ, H3 (p₀, y)) := by
      have h := hH3_int
      rw [MeasureTheory.Measure.volume_eq_prod] at h
      exact h.integral_prod_right
    have hQ_meas : MeasurableSet (Q₁ ×ˢ Q₂) := measurableSet_Icc.prod measurableSet_Icc
    have hQ_fin : MeasureTheory.volume (Q₁ ×ˢ Q₂) ≠ ⊤ := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 : ∫ _y in Q₁ ×ˢ Q₂, (1 / (16 * L)) ≤ ∫ y in Q₁ ×ˢ Q₂, ∫ p₀ : ℝ, H3 (p₀, y) :=
      MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (hs := hQ_fin))
        hint_outer.integrableOn hQ_meas (fun y hy => hslice_ge y.1 y.2 hy.1 hy.2)
    have h2 : ∫ y in Q₁ ×ˢ Q₂, ∫ p₀ : ℝ, H3 (p₀, y) ≤ ∫ y : ℝ × ℝ, ∫ p₀ : ℝ, H3 (p₀, y) :=
      MeasureTheory.setIntegral_le_integral hint_outer
        (Filter.Eventually.of_forall fun y => MeasureTheory.integral_nonneg fun p₀ => hH_nn _)
    have hvolQ : MeasureTheory.volume.real (Q₁ ×ˢ Q₂) =
        (5 * r₀ / 8 - r₀ / 2) * (r₀ / 8 - 0) := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvolQ] at h1
    have hvol : (5 * r₀ / 8 - r₀ / 2) * (r₀ / 8 - 0) * (1 / (16 * L)) = c₀ / L := by
      dsimp only [c₀]; ring
    linarith
  exact houter

private def boostPoinc (s : ℝ) : PoincareCover := (0, xBoost s)

private theorem boostPoinc_mul (s t : ℝ) :
    boostPoinc s * boostPoinc t = boostPoinc (s + t) := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
    simp [lorentzAction]
  · change xBoost s * xBoost t = xBoost (s + t)
    exact (xBoost_add s t).symm

private theorem boostPoinc_zero : boostPoinc 0 = 1 := by
  apply Prod.ext
  · rfl
  · exact xBoost_zero

private theorem poincareOneParticle_boost_comp (μ : ℝ) (hμ : 0 < μ) (s t : ℝ)
    (v : OneParticleSpace μ hμ) :
    PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc s)
      (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc t) v) =
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc (s + t)) v := by
  have hc := congrArg (fun T : OneParticleSpace μ hμ →ₗᵢ[ℂ] OneParticleSpace μ hμ => T v)
    (PhysProof.FockAntiunitary.poincareOneParticle_mul μ hμ (boostPoinc s) (boostPoinc t))
  rw [boostPoinc_mul] at hc
  exact hc.symm

private theorem poincareOneParticle_boost_zero (μ : ℝ) (hμ : 0 < μ)
    (v : OneParticleSpace μ hμ) :
    PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc 0) v = v := by
  rw [boostPoinc_zero]
  exact congrArg (fun T : OneParticleSpace μ hμ →ₗᵢ[ℂ] OneParticleSpace μ hμ => T v)
    (PhysProof.FockAntiunitary.poincareOneParticle_one μ hμ)

private theorem poincareOneParticle_xBoost_lipschitz (μ : ℝ) (hμ : 0 < μ) (f : SchwartzSpace4)
    (r : ℝ) :
    ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r)
        (massShellRestriction μ hμ f) - massShellRestriction μ hμ f‖ ≤
      ‖massShellRestriction μ hμ
        (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn f)‖ * |r| := by
  let γ : ℝ → OneParticleSpace μ hμ := fun t =>
    PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc t) (massShellRestriction μ hμ f)
  let w : OneParticleSpace μ hμ :=
    -(massShellRestriction μ hμ
      (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn f))
  have hderiv (t : ℝ) :
      HasDerivAt γ (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc t) w) t := by
    have h0 :=
      PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.hasDerivAt_poincareOneParticle_xBoost
        μ hμ f
    have hlin : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt γ w (t - t) := by
      rw [sub_self]
      exact h0
    have h1 : HasDerivAt (fun s : ℝ => γ (s - t)) w t := by
      have hs := HasDerivAt.scomp (h := fun s : ℝ => s - t) t h0' hlin
      change HasDerivAt _ ((1 : ℝ) • w) t at hs
      rwa [one_smul] at hs
    have hcomp :=
      ((PhysProof.FockAntiunitary.poincareOneParticle μ hμ
        (boostPoinc t)).toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change γ s = PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc t)
      (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc (s - t))
        (massShellRestriction μ hμ f))
    rw [poincareOneParticle_boost_comp, add_sub_cancel]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun t _ => (hderiv t).differentiableAt)
    (fun t _ => by
      rw [(hderiv t).deriv,
        (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc t)).norm_map, norm_neg])
    convex_univ (Set.mem_univ 0) (Set.mem_univ r)
  have hγ0 : γ 0 = massShellRestriction μ hμ f := poincareOneParticle_boost_zero μ hμ _
  rw [hγ0, sub_zero, Real.norm_eq_abs] at hmv
  exact hmv

private theorem sum_range_shift_sub {E : Type*} [AddCommGroup E] (a : ℕ → E) (N m : ℕ) :
    (∑ k ∈ Finset.range N, a (k + m)) - ∑ k ∈ Finset.range N, a k =
      (∑ k ∈ Finset.range m, a (k + N)) - ∑ k ∈ Finset.range m, a k := by
  have h1 : (∑ k ∈ Finset.range m, a k) + ∑ k ∈ Finset.range N, a (k + m) =
      ∑ k ∈ Finset.range (m + N), a k := by
    rw [Finset.sum_range_add]
    refine congrArg ((∑ k ∈ Finset.range m, a k) + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [add_comm]
  have h2 : (∑ k ∈ Finset.range N, a k) + ∑ k ∈ Finset.range m, a (k + N) =
      ∑ k ∈ Finset.range (N + m), a k := by
    rw [Finset.sum_range_add]
    refine congrArg ((∑ k ∈ Finset.range N, a k) + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [add_comm]
  rw [add_comm N m] at h2
  have h3 : (∑ k ∈ Finset.range m, a k) + ∑ k ∈ Finset.range N, a (k + m) =
      (∑ k ∈ Finset.range N, a k) + ∑ k ∈ Finset.range m, a (k + N) := h1.trans h2.symm
  rw [sub_eq_sub_iff_add_eq_add]
  calc (∑ k ∈ Finset.range N, a (k + m)) + ∑ k ∈ Finset.range m, a k
      = (∑ k ∈ Finset.range m, a k) + ∑ k ∈ Finset.range N, a (k + m) := add_comm _ _
    _ = (∑ k ∈ Finset.range N, a k) + ∑ k ∈ Finset.range m, a (k + N) := h3
    _ = (∑ k ∈ Finset.range m, a (k + N)) + ∑ k ∈ Finset.range N, a k := add_comm _ _

private theorem boostAvg_telescoping_nat (μ : ℝ) (hμ : 0 < μ) (h : ℝ) (N m : ℕ) (hN : 0 < N)
    (v : OneParticleSpace μ hμ) :
    let u : OneParticleSpace μ hμ :=
      (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
        PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h)) v
    ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((m : ℝ) * h)) u - u‖ ≤
      (2 * (m : ℝ) / (N : ℝ)) * ‖v‖ := by
  intro u
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnorm_u : ‖u‖ ≤ ‖v‖ := by
    dsimp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum := norm_sum_le (Finset.range N) (fun k =>
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h)) v)
    have hconst : ∑ k ∈ Finset.range N,
        ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h)) v‖ =
        (N : ℝ) * ‖v‖ := by
      simp only [LinearIsometry.norm_map, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst] at hsum
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N,
            PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h)) v‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = ‖v‖ := by field_simp [hN_pos.ne']
  by_cases hmN : N ≤ m
  · have htri :
        ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((m : ℝ) * h)) u - u‖ ≤
          2 * ‖v‖ := by
      calc _ ≤ ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((m : ℝ) * h)) u‖ +
            ‖u‖ := norm_sub_le _ _
        _ = ‖u‖ + ‖u‖ := by
            rw [(PhysProof.FockAntiunitary.poincareOneParticle μ hμ
              (boostPoinc ((m : ℝ) * h))).norm_map]
        _ ≤ 2 * ‖v‖ := by linarith
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
      (one_le_div hN_pos).mpr (Nat.cast_le.mpr hmN)
    calc _ ≤ 2 * ‖v‖ := htri
      _ ≤ 2 * ((m : ℝ) / (N : ℝ)) * ‖v‖ := by nlinarith [norm_nonneg v]
      _ = (2 * (m : ℝ) / (N : ℝ)) * ‖v‖ := by ring
  · push Not at hmN
    let a : ℕ → OneParticleSpace μ hμ := fun k =>
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h)) v
    have hshift_eq :
        PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((m : ℝ) * h)) u =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N, a (k + m) := by
      dsimp only [u]
      rw [map_smul, map_sum]
      refine congrArg ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun k _ => ?_)
      dsimp only [a]
      rw [poincareOneParticle_boost_comp,
        show (m : ℝ) * h + (k : ℝ) * h = ((k + m : ℕ) : ℝ) * h by push_cast; ring]
    have htel := sum_range_shift_sub a N m
    rw [hshift_eq]
    have hdiff : (((N : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k ∈ Finset.range N, a (k + m)) -
        (((N : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k ∈ Finset.range N, a k) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) •
          ((∑ k ∈ Finset.range m, a (k + N)) - ∑ k ∈ Finset.range m, a k) := by
      rw [← smul_sub, htel]
    change ‖(((N : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k ∈ Finset.range N, a (k + m)) -
        (((N : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k ∈ Finset.range N, a k)‖ ≤ _
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have ha_norm (k : ℕ) : ‖a k‖ = ‖v‖ :=
      (PhysProof.FockAntiunitary.poincareOneParticle μ hμ _).norm_map v
    have hb1 : ‖∑ k ∈ Finset.range m, a (k + N)‖ ≤ (m : ℝ) * ‖v‖ :=
      (norm_sum_le _ _).trans (by
        simp only [ha_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl])
    have hb2 : ‖∑ k ∈ Finset.range m, a k‖ ≤ (m : ℝ) * ‖v‖ :=
      (norm_sum_le _ _).trans (by
        simp only [ha_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl])
    have hsub_le : ‖(∑ k ∈ Finset.range m, a (k + N)) - ∑ k ∈ Finset.range m, a k‖ ≤
        2 * (m : ℝ) * ‖v‖ :=
      (norm_sub_le _ _).trans (by linarith)
    calc (N : ℝ)⁻¹ * ‖(∑ k ∈ Finset.range m, a (k + N)) - ∑ k ∈ Finset.range m, a k‖
        ≤ (N : ℝ)⁻¹ * (2 * (m : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hN_pos.le)
      _ = (2 * (m : ℝ) / (N : ℝ)) * ‖v‖ := by ring

private theorem boostAvgTestFn_boost_shift_le (μ : ℝ) (hμ : 0 < μ) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) (f : SchwartzSpace4) (s : ℝ) :
    ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc s)
        (massShellRestriction μ hμ (boostAvgTestFn L N f)) -
        massShellRestriction μ hμ (boostAvgTestFn L N f)‖ ≤
      (2 * |s| / L + 2 / (N : ℝ)) * ‖massShellRestriction μ hμ f‖ +
        (L / (N : ℝ)) *
          ‖massShellRestriction μ hμ
            (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn f)‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let h : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL hN_pos
  let v : OneParticleSpace μ hμ := massShellRestriction μ hμ f
  let u : OneParticleSpace μ hμ :=
    (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h)) v
  have hu_eq : massShellRestriction μ hμ (boostAvgTestFn L N f) = u := by
    dsimp only [boostAvgTestFn, u, v, h]
    rw [massShellRestriction_smul]
    congr 1
    induction Finset.range N using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact massShellRestriction_zero μ hμ
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, massShellRestriction_add, ih]
      congr 1
      exact (PhysProof.FockAntiunitary.poincareOneParticle_restriction μ hμ
        (boostPoinc ((a : ℝ) * (L / (N : ℝ)))) f).symm
  rw [hu_eq]
  let j : ℤ := ⌊s / h⌋
  let r : ℝ := s - (j : ℝ) * h
  have hr_nn : 0 ≤ r := by
    dsimp only [r, j]
    have hfl : (⌊s / h⌋ : ℝ) ≤ s / h := Int.floor_le (s / h)
    have := (le_div_iff₀ hh_pos).mp hfl
    linarith
  have hr_lt : r < h := by
    dsimp only [r, j]
    have hfl : s / h < (⌊s / h⌋ : ℝ) + 1 := Int.lt_floor_add_one (s / h)
    have := (div_lt_iff₀ hh_pos).mp hfl
    linarith
  have hj_abs : |(j : ℝ)| ≤ |s| / h + 1 := by
    have hfl1 : (j : ℝ) ≤ s / h := Int.floor_le (s / h)
    have hfl2 : s / h - 1 < (j : ℝ) := by linarith [Int.lt_floor_add_one (s / h)]
    rw [abs_le]
    have hs1 := (abs_le.mp (le_refl |s|)).1
    have hs2 := (abs_le.mp (le_refl |s|)).2
    have hd1 : -(|s| / h) ≤ s / h := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hs1 hh_pos.le
    have hd2 : s / h ≤ |s| / h := div_le_div_of_nonneg_right hs2 hh_pos.le
    constructor <;> linarith
  have hcomp_s :
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc s) u =
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r)
        (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((j : ℝ) * h)) u) := by
    rw [poincareOneParticle_boost_comp, show r + (j : ℝ) * h = s by dsimp only [r]; ring]
  have hstep_j :
      ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((j : ℝ) * h)) u - u‖ ≤
      (2 * |s| / L + 2 / (N : ℝ)) * ‖v‖ := by
    have hnat :
        ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((j : ℝ) * h)) u - u‖ ≤
        (2 * (j.natAbs : ℝ) / (N : ℝ)) * ‖v‖ := by
      rcases Int.natAbs_eq j with hj_pos | hj_neg
      · have hcast : (j : ℝ) = (j.natAbs : ℝ) := by rw [hj_pos]; simp
        rw [hcast]
        exact boostAvg_telescoping_nat μ hμ h N j.natAbs hN v
      · have hcast : (j : ℝ) = -(j.natAbs : ℝ) := by rw [hj_neg]; simp
        rw [hcast, neg_mul]
        have hmul_id :
            PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((j.natAbs : ℝ) * h))
              (PhysProof.FockAntiunitary.poincareOneParticle μ hμ
                (boostPoinc (-((j.natAbs : ℝ) * h))) u) = u := by
          rw [poincareOneParticle_boost_comp, add_neg_cancel, poincareOneParticle_boost_zero]
        have heq_norm :
            ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ
                (boostPoinc (-((j.natAbs : ℝ) * h))) u - u‖ =
            ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ
                (boostPoinc ((j.natAbs : ℝ) * h)) u - u‖ := by
          rw [← (PhysProof.FockAntiunitary.poincareOneParticle μ hμ
            (boostPoinc ((j.natAbs : ℝ) * h))).norm_map, map_sub, hmul_id, norm_sub_rev]
        rw [heq_norm]
        exact boostAvg_telescoping_nat μ hμ h N j.natAbs hN v
    have hnat_eq : (j.natAbs : ℝ) = |(j : ℝ)| := by
      rcases Int.natAbs_eq j with hj | hj
      · have hcast : (j : ℝ) = (j.natAbs : ℝ) := by rw [hj]; simp
        rw [hcast, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hcast : (j : ℝ) = -(j.natAbs : ℝ) := by rw [hj]; simp
        rw [hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hnat_eq] at hnat
    have hcoef : 2 * |(j : ℝ)| / (N : ℝ) ≤ 2 * |s| / L + 2 / (N : ℝ) := by
      have h1 : 2 * |(j : ℝ)| / (N : ℝ) ≤ 2 * (|s| / h + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj_abs zero_le_two) hN_pos.le
      have h2 : 2 * (|s| / h + 1) / (N : ℝ) = 2 * |s| / L + 2 / (N : ℝ) := by
        dsimp only [h]; field_simp [hL.ne', hN_pos.ne']
      linarith
    exact hnat.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg v))
  have hstep_r :
      ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) u - u‖ ≤
      h * ‖massShellRestriction μ hμ
        (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn f)‖ := by
    have hdiff : PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) u - u =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
          PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h))
            (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) v - v) := by
      dsimp only [u]
      rw [map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub, poincareOneParticle_boost_comp, poincareOneParticle_boost_comp, add_comm]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum := norm_sum_le (Finset.range N) (fun k =>
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h))
        (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) v - v))
    have hconst : ∑ k ∈ Finset.range N,
        ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h))
          (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) v - v)‖ =
        (N : ℝ) * ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) v - v‖ := by
      simp only [LinearIsometry.norm_map, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst] at hsum
    have hcancel : (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N,
        PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((k : ℝ) * h))
          (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) v - v)‖ ≤
        ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) v - v‖ := by
      calc _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) *
            ‖PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) v - v‖) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
        _ = _ := by field_simp [hN_pos.ne']
    have hlip := poincareOneParticle_xBoost_lipschitz μ hμ f r
    rw [abs_of_nonneg hr_nn] at hlip
    calc _ ≤ ‖massShellRestriction μ hμ
          (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn f)‖ * r :=
            hcancel.trans hlip
      _ ≤ ‖massShellRestriction μ hμ
          (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn f)‖ * h :=
            mul_le_mul_of_nonneg_left hr_lt.le (norm_nonneg _)
      _ = h * ‖massShellRestriction μ hμ
          (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn f)‖ :=
            mul_comm _ _
  have htri : PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc s) u - u =
      PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r)
        (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((j : ℝ) * h)) u - u) +
        (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) u - u) := by
    rw [hcomp_s, map_sub]
    abel
  rw [htri]
  have h1 := norm_add_le
    (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r)
      (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc ((j : ℝ) * h)) u - u))
    (PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r) u - u)
  rw [(PhysProof.FockAntiunitary.poincareOneParticle μ hμ (boostPoinc r)).norm_map] at h1
  linarith

private theorem seedTestFn_coords_lt {x : PhysProof.PauliJordan.Position}
    (hx : x ∈ Function.support (seedTestFn : PhysProof.PauliJordan.Position → ℝ)) :
    |x 0| < 1 / 3 ∧ |x 1 - 1| < 1 / 3 ∧ |x 2| < 1 / 3 ∧ |x 3| < 1 / 3 := by
  have hx_ball := seedTestFn_support_ball hx
  have hxc (i : Fin 4) : |x i - seedCenter i| < 1 / 3 := by
    have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal)) (x - seedCenter) i).trans_lt hx_ball
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [seedCenter] using hxc 0
  · simpa [seedCenter] using hxc 1
  · simpa [seedCenter] using hxc 2
  · simpa [seedCenter] using hxc 3

private theorem boostAvgTestFn_scale_support_subset_stdDoubleCone
    {R L ρ : ℝ} {N : ℕ} (hR : 0 < R) (hL : 0 < L) (hN : 0 < N)
    (hρ : 0 < ρ) (hρ_bd : ρ < R * Real.exp (-L) / 24) :
    Function.support (scaleTestFn ρ hρ (boostAvgTestFn L N seedTestFn) :
        PhysProof.PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' interior (DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0]) := by
  let a0 : MinkowskiSpace := ![-R, R, 0, 0]
  let b0 : MinkowskiSpace := ![R, R, 0, 0]
  let U : Set MinkowskiSpace := {w : MinkowskiSpace |
    -R < w 0 ∧ w 0 < R ∧
    lorentzInner (w - a0) (w - a0) < 0 ∧
    lorentzInner (b0 - w) (b0 - w) < 0}
  have hU_open : IsOpen U := by
    have hc0 : Continuous (fun w : MinkowskiSpace => w 0) := continuous_apply 0
    have hli : Continuous (fun w : MinkowskiSpace => lorentzInner w w) := by
      have hfun : (fun w : MinkowskiSpace => lorentzInner w w) =
          fun w => -(w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 :=
        funext fun w => PhysProof.lorentzInner_self_eq w
      rw [hfun]
      exact ((((continuous_apply 0).pow 2).neg.add ((continuous_apply 1).pow 2)).add
        ((continuous_apply 2).pow 2)).add ((continuous_apply 3).pow 2)
    have h1 : IsOpen {w : MinkowskiSpace | -R < w 0} := isOpen_lt continuous_const hc0
    have h2 : IsOpen {w : MinkowskiSpace | w 0 < R} := isOpen_lt hc0 continuous_const
    have h3 : IsOpen {w : MinkowskiSpace | lorentzInner (w - a0) (w - a0) < 0} :=
      isOpen_lt (hli.comp (continuous_id.sub continuous_const)) continuous_const
    have h4 : IsOpen {w : MinkowskiSpace | lorentzInner (b0 - w) (b0 - w) < 0} :=
      isOpen_lt (hli.comp (continuous_const.sub continuous_id)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hU_sub : U ⊆ DoubleCone a0 b0 := by
    intro w ⟨h1, h2, h3, h4⟩
    exact ⟨le_of_lt h1, le_of_lt h3, le_of_lt h2, le_of_lt h4⟩
  have hU_int : U ⊆ interior (DoubleCone a0 b0) := interior_maximal hU_sub hU_open
  intro z hz
  rw [scaleTestFn_support] at hz
  rcases hz with ⟨y, hy, rfl⟩
  have hex : ∃ k ∈ Finset.range N,
      poincareActTestFn (0, xBoost ((k : ℝ) * (L / (N : ℝ)))) seedTestFn y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : (boostAvgTestFn L N seedTestFn : PhysProof.PauliJordan.Position → ℝ) y = 0 := by
      change ((N : ℝ)⁻¹ : ℝ) *
          (∑ k ∈ Finset.range N,
            poincareActTestFn (0, xBoost ((k : ℝ) * (L / (N : ℝ)))) seedTestFn) y = 0
      rw [sum_apply, Finset.sum_eq_zero (fun k hk => hall k hk), mul_zero]
    exact hy hsum0
  obtain ⟨k, hk, hkne⟩ := hex
  let s : ℝ := (k : ℝ) * (L / (N : ℝ))
  have hs0 : 0 ≤ s := by dsimp only [s]; positivity
  have hsL : s ≤ L := by
    have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hk))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc s = (k : ℝ) / (N : ℝ) * L := by dsimp only [s]; ring
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr hkN) hL.le
      _ = L := one_mul L
  let Λ : RestrictedLorentzGroup := sl2c_to_lorentz (xBoost s)
  obtain ⟨x, hx_supp, hx_val⟩ :
      ∃ x : PhysProof.PauliJordan.Position,
        x ∈ Function.support (seedTestFn : PhysProof.PauliJordan.Position → ℝ) ∧
        WithLp.ofLp x = Λ⁻¹.val.mulVec (WithLp.ofLp y) :=
    ⟨(PhysProof.FreeScalarLocalAlgebras.poincarePositionEquiv (0, xBoost s)).symm y, hkne, by
      change Λ⁻¹.val.mulVec (WithLp.ofLp y - 0) = _
      rw [sub_zero]⟩
  obtain ⟨hx0, hx1, hx2, hx3⟩ := seedTestFn_coords_lt hx_supp
  have hy_eq : WithLp.ofLp y = Λ.val.mulVec (WithLp.ofLp x) := by
    rw [hx_val, Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, mul_inv_cancel,
      RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  have hy0 : y 0 = Real.cosh s * x 0 + Real.sinh s * x 1 := by
    have h := congrFun hy_eq 0
    dsimp only [Λ] at h
    rw [sl2c_to_lorentz_xBoost_val] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
  have hy1 : y 1 = Real.sinh s * x 0 + Real.cosh s * x 1 := by
    have h := congrFun hy_eq 1
    dsimp only [Λ] at h
    rw [sl2c_to_lorentz_xBoost_val] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
  have hy2 : y 2 = x 2 := by
    have h := congrFun hy_eq 2
    dsimp only [Λ] at h
    rw [sl2c_to_lorentz_xBoost_val] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
  have hy3 : y 3 = x 3 := by
    have h := congrFun hy_eq 3
    dsimp only [Λ] at h
    rw [sl2c_to_lorentz_xBoost_val] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
  have hy_plus : y 1 + y 0 = Real.exp s * (x 1 + x 0) := by
    rw [hy0, hy1, Real.cosh_eq, Real.sinh_eq]; ring
  have hy_minus : y 1 - y 0 = Real.exp (-s) * (x 1 - x 0) := by
    rw [hy0, hy1, Real.cosh_eq, Real.sinh_eq]; ring
  have hx_p_lo : 1 / 3 < x 1 + x 0 := by linarith [(abs_lt.mp hx0).1, (abs_lt.mp hx1).1]
  have hx_m_lo : 1 / 3 < x 1 - x 0 := by linarith [(abs_lt.mp hx0).2, (abs_lt.mp hx1).1]
  have hx_p_hi : x 1 + x 0 < 2 := by linarith [(abs_lt.mp hx0).2, (abs_lt.mp hx1).2]
  have hx_m_hi : x 1 - x 0 < 2 := by linarith [(abs_lt.mp hx0).1, (abs_lt.mp hx1).2]
  have hexp_ge : Real.exp (-L) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have hexp_s_ge : Real.exp (-L) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
  have hexp_s_le : Real.exp s ≤ Real.exp L := Real.exp_le_exp.mpr hsL
  have hexp_neg_le : Real.exp (-s) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
  have hyp_lo : Real.exp (-L) / 3 < y 1 + y 0 := by
    rw [hy_plus]
    calc Real.exp (-L) / 3 = Real.exp (-L) * (1 / 3) := by ring
      _ ≤ Real.exp s * (1 / 3) := mul_le_mul_of_nonneg_right hexp_s_ge (by norm_num)
      _ < Real.exp s * (x 1 + x 0) := mul_lt_mul_of_pos_left hx_p_lo (Real.exp_pos s)
  have hym_lo : Real.exp (-L) / 3 < y 1 - y 0 := by
    rw [hy_minus]
    calc Real.exp (-L) / 3 = Real.exp (-L) * (1 / 3) := by ring
      _ ≤ Real.exp (-s) * (1 / 3) := mul_le_mul_of_nonneg_right hexp_ge (by norm_num)
      _ < Real.exp (-s) * (x 1 - x 0) := mul_lt_mul_of_pos_left hx_m_lo (Real.exp_pos (-s))
  have hyp_hi : y 1 + y 0 < 2 * Real.exp L := by
    rw [hy_plus]
    calc Real.exp s * (x 1 + x 0) < Real.exp s * 2 := mul_lt_mul_of_pos_left hx_p_hi (Real.exp_pos s)
      _ ≤ Real.exp L * 2 := mul_le_mul_of_nonneg_right hexp_s_le zero_le_two
      _ = 2 * Real.exp L := by ring
  have hym_hi : y 1 - y 0 < 2 * Real.exp L := by
    rw [hy_minus]
    calc Real.exp (-s) * (x 1 - x 0) < Real.exp (-s) * 2 :=
          mul_lt_mul_of_pos_left hx_m_hi (Real.exp_pos (-s))
      _ ≤ Real.exp L * 2 := mul_le_mul_of_nonneg_right hexp_neg_le zero_le_two
      _ = 2 * Real.exp L := by ring
  have hy0_abs : |y 0| < 2 * Real.exp L := by
    rw [abs_lt]
    constructor <;> linarith [Real.exp_pos (-L)]
  have hquad_lt : y 1 ^ 2 - y 0 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < 4 := by
    have hinv : y 1 ^ 2 - y 0 ^ 2 = x 1 ^ 2 - x 0 ^ 2 := by
      have h1 : y 1 ^ 2 - y 0 ^ 2 = (y 1 + y 0) * (y 1 - y 0) := by ring
      rw [h1, hy_plus, hy_minus]
      have hexp1 : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (x 1 + x 0) * (x 1 - x 0) * hexp1
    rw [hinv, hy2, hy3]
    have hx1_sq : x 1 ^ 2 < 2 := by nlinarith [(abs_lt.mp hx1).1, (abs_lt.mp hx1).2]
    have hx2_sq : x 2 ^ 2 < 1 / 9 := by nlinarith [(abs_lt.mp hx2).1, (abs_lt.mp hx2).2]
    have hx3_sq : x 3 ^ 2 < 1 / 9 := by nlinarith [(abs_lt.mp hx3).1, (abs_lt.mp hx3).2]
    nlinarith [sq_nonneg (x 0)]
  apply hU_int
  change -R < ρ * y 0 ∧ ρ * y 0 < R ∧
    lorentzInner (WithLp.ofLp (ρ • y) - a0) (WithLp.ofLp (ρ • y) - a0) < 0 ∧
    lorentzInner (b0 - WithLp.ofLp (ρ • y)) (b0 - WithLp.ofLp (ρ • y)) < 0
  have hρ_expL : ρ * (2 * Real.exp L) < R := by
    have hexp_cancel : Real.exp (-L) * Real.exp L = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ρ * (2 * Real.exp L)
        < (R * Real.exp (-L) / 24) * (2 * Real.exp L) :=
          mul_lt_mul_of_pos_right hρ_bd (by positivity)
      _ = R / 12 * (Real.exp (-L) * Real.exp L) := by ring
      _ = R / 12 := by rw [hexp_cancel, mul_one]
      _ < R := by linarith
  have hρy0 : |ρ * y 0| < R := by
    rw [abs_mul, abs_of_pos hρ]
    exact (mul_lt_mul_of_pos_left hy0_abs hρ).trans hρ_expL
  have hρ4 : ρ * 4 < 2 * R * (Real.exp (-L) / 3) := by
    have : (R * Real.exp (-L) / 24) * 4 = R * Real.exp (-L) / 6 := by ring
    nlinarith [Real.exp_pos (-L)]
  have hli_a : lorentzInner (WithLp.ofLp (ρ • y) - a0) (WithLp.ofLp (ρ • y) - a0) =
      ρ * (ρ * (y 1 ^ 2 - y 0 ^ 2 + y 2 ^ 2 + y 3 ^ 2) - 2 * R * (y 1 + y 0)) := by
    rw [PhysProof.lorentzInner_self_eq]
    simp only [Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, a0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hli_b : lorentzInner (b0 - WithLp.ofLp (ρ • y)) (b0 - WithLp.ofLp (ρ • y)) =
      ρ * (ρ * (y 1 ^ 2 - y 0 ^ 2 + y 2 ^ 2 + y 3 ^ 2) - 2 * R * (y 1 - y 0)) := by
    rw [PhysProof.lorentzInner_self_eq]
    simp only [Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, b0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨(abs_lt.mp hρy0).1, (abs_lt.mp hρy0).2, ?_, ?_⟩
  · rw [hli_a]
    refine mul_neg_of_pos_of_neg hρ ?_
    have h1 : ρ * (y 1 ^ 2 - y 0 ^ 2 + y 2 ^ 2 + y 3 ^ 2) < ρ * 4 :=
      mul_lt_mul_of_pos_left hquad_lt hρ
    have h2 : 2 * R * (Real.exp (-L) / 3) < 2 * R * (y 1 + y 0) :=
      mul_lt_mul_of_pos_left hyp_lo (by positivity)
    linarith
  · rw [hli_b]
    refine mul_neg_of_pos_of_neg hρ ?_
    have h1 : ρ * (y 1 ^ 2 - y 0 ^ 2 + y 2 ^ 2 + y 3 ^ 2) < ρ * 4 :=
      mul_lt_mul_of_pos_left hquad_lt hρ
    have h2 : 2 * R * (Real.exp (-L) / 3) < 2 * R * (y 1 - y 0) :=
      mul_lt_mul_of_pos_left hym_lo (by positivity)
    linarith

private theorem massShellRestriction_scale_boostAvg_ball_norm_sq_le
    (m ρ L K : ℝ) (N : ℕ) (hm : 0 < m) (hρ : 0 < ρ) (hN : 0 < N) (hK : 0 < K) :
    let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0
      (FourierTransform.fourierInv (toComplexSchwartz seedTestFn))
    ∫ p : PhysProof.PauliJordan.Momentum in Metric.closedBall 0 K,
        ‖massShellRestrictionFn m hm (scaleTestFn ρ hρ (boostAvgTestFn L N seedTestFn)) p‖ ^ 2 *
          massShellWt m hm p ≤
      (27 / 2 : ℝ) * S₀ ^ 2 * (ρ * K) ^ 2 := by
  intro S₀
  dsimp only [massShellWt]
  let g := boostAvgTestFn L N seedTestFn
  let F := FourierTransform.fourierInv (toComplexSchwartz seedTestFn)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hg_bd (q : PhysProof.PauliJordan.Momentum) :
      ‖massShellRestrictionFn (ρ * m) (mul_pos hρ hm) g q‖ ≤ S₀ := by
    rw [massShellRestrictionFn_boostAvgTestFn]
    dsimp only [boostAvgWt, boostAvgStep]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hterm (k : ℕ) :
        ‖massShellRestrictionFn (ρ * m) (mul_pos hρ hm) seedTestFn
          (PhysProof.FockAntiunitary.lorentzShellMap (ρ * m)
            (sl2c_to_lorentz (xBoost ((k : ℝ) * (L / (N : ℝ))))) q)‖ ≤ S₀ := by
      change ‖F _‖ ≤ S₀
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 F _
    have hsum : ‖∑ k ∈ Finset.range N,
          massShellRestrictionFn (ρ * m) (mul_pos hρ hm) seedTestFn
            (PhysProof.FockAntiunitary.lorentzShellMap (ρ * m)
              (sl2c_to_lorentz (xBoost ((k : ℝ) * (L / (N : ℝ))))) q)‖ ≤ (N : ℝ) * S₀ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans (by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]))
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N,
            massShellRestrictionFn (ρ * m) (mul_pos hρ hm) seedTestFn
              (PhysProof.FockAntiunitary.lorentzShellMap (ρ * m)
                (sl2c_to_lorentz (xBoost ((k : ℝ) * (L / (N : ℝ))))) q)‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * S₀) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = S₀ := by field_simp [hN_pos.ne']
  let Φ : PhysProof.PauliJordan.Momentum → ℝ := fun q =>
    (Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) (ρ * K)).indicator
      (fun r => ρ ^ 3 * (S₀ ^ 2 * (1 / (2 * onShellEnergy (ρ * m) (mul_pos hρ hm) r)))) q
  have hΦ_int : MeasureTheory.Integrable Φ := by
    have hcont : Continuous (fun r : PhysProof.PauliJordan.Momentum =>
        ρ ^ 3 * (S₀ ^ 2 * (1 / (2 * onShellEnergy (ρ * m) (mul_pos hρ hm) r)))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.div
        (continuous_const.mul (onShellEnergy_contDiff (ρ * m) (mul_pos hρ hm)).continuous)
        (fun r => (mul_pos two_pos (onShellEnergy_pos (ρ * m) (mul_pos hρ hm) r)).ne')))
    exact (hcont.continuousOn.integrableOn_compact
      (ProperSpace.isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have hL_int : MeasureTheory.Integrable
      ((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator (fun p =>
        ‖massShellRestrictionFn m hm (scaleTestFn ρ hρ g) p‖ ^ 2 *
          (1 / (2 * onShellEnergy m hm p)))) :=
    (massShellRestrictionFn_sq_density_bound m hm (scaleTestFn ρ hρ g)).2.1.indicator
      measurableSet_closedBall
  have hR_int : MeasureTheory.Integrable (fun p : PhysProof.PauliJordan.Momentum => Φ (ρ • p)) := by
    have hfun : (fun p : PhysProof.PauliJordan.Momentum => Φ (ρ • p)) =
        (Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator (fun p =>
          ρ ^ 3 * (S₀ ^ 2 * (1 / (2 * onShellEnergy (ρ * m) (mul_pos hρ hm) (ρ • p))))) := by
      funext p
      have hmem_iff : ρ • p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) (ρ * K) ↔
          p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hρ]
        exact mul_le_mul_iff_right₀ hρ
      dsimp only [Φ]
      by_cases hp : p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K
      · rw [Set.indicator_of_mem (hmem_iff.mpr hp), Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hp), Set.indicator_of_notMem hp]
    rw [hfun]
    have hcont : Continuous (fun p : PhysProof.PauliJordan.Momentum =>
        ρ ^ 3 * (S₀ ^ 2 * (1 / (2 * onShellEnergy (ρ * m) (mul_pos hρ hm) (ρ • p))))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.div
        (continuous_const.mul ((onShellEnergy_contDiff (ρ * m) (mul_pos hρ hm)).continuous.comp
          (continuous_const_smul ρ)))
        (fun r => (mul_pos two_pos (onShellEnergy_pos (ρ * m) (mul_pos hρ hm) (ρ • r))).ne')))
    exact (hcont.continuousOn.integrableOn_compact
      (ProperSpace.isCompact_closedBall (0 : PhysProof.PauliJordan.Momentum) K)).integrable_indicator
      measurableSet_closedBall
  rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
  have hmono : ∫ p : PhysProof.PauliJordan.Momentum,
        (Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator (fun p =>
          ‖massShellRestrictionFn m hm (scaleTestFn ρ hρ g) p‖ ^ 2 *
            (1 / (2 * onShellEnergy m hm p))) p ≤
      ∫ p : PhysProof.PauliJordan.Momentum, Φ (ρ • p) := by
    refine MeasureTheory.integral_mono hL_int hR_int fun p => ?_
    have hmem_iff : ρ • p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) (ρ * K) ↔
        p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ]
      exact mul_le_mul_iff_right₀ hρ
    by_cases hp : p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K
    · rw [Set.indicator_of_mem hp]
      dsimp only [Φ]
      rw [Set.indicator_of_mem (hmem_iff.mpr hp), massShellRestrictionFn_scaleTestFn ρ m hρ hm,
        onShellEnergy_smul ρ m hρ hm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        mul_pow]
      have hsq : ‖massShellRestrictionFn (ρ * m) (mul_pos hρ hm) g (ρ • p)‖ ^ 2 ≤ S₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hg_bd (ρ • p)) 2
      have hω_pos : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
      have hrew : ρ ^ 2 * ‖massShellRestrictionFn (ρ * m) (mul_pos hρ hm) g (ρ • p)‖ ^ 2 *
            (1 / (2 * onShellEnergy m hm p)) =
          ρ ^ 3 * (‖massShellRestrictionFn (ρ * m) (mul_pos hρ hm) g (ρ • p)‖ ^ 2 *
            (1 / (2 * (ρ * onShellEnergy m hm p)))) := by
        field_simp [hρ.ne', hω_pos.ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (by positivity))
        (pow_nonneg hρ.le 3)
    · rw [Set.indicator_of_notMem hp]
      dsimp only [Φ]
      rw [Set.indicator_of_notMem (mt hmem_iff.mp hp)]
  have hcomp := MeasureTheory.Measure.integral_comp_smul
    (MeasureTheory.volume : MeasureTheory.Measure PhysProof.PauliJordan.Momentum) Φ ρ
  have hval : ∫ p : PhysProof.PauliJordan.Momentum, Φ (ρ • p) ≤
      (27 / 2 : ℝ) * S₀ ^ 2 * (ρ * K) ^ 2 := by
    rw [hcomp, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (inv_pos.mpr (pow_pos hρ 3))]
    dsimp only [Φ]
    rw [MeasureTheory.integral_indicator measurableSet_closedBall,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hρ 3).ne', one_mul]
    have hball := integral_massShellDensity_ball_le (ρ * m) (mul_pos hρ hm) (mul_pos hρ hK)
    dsimp only [massShellWt] at hball
    calc S₀ ^ 2 * ∫ p in Metric.closedBall 0 (ρ * K), 1 / (2 * onShellEnergy (ρ * m) (mul_pos hρ hm) p)
        ≤ S₀ ^ 2 * ((27 / 2 : ℝ) * (ρ * K) ^ 2) := mul_le_mul_of_nonneg_left hball (sq_nonneg S₀)
      _ = (27 / 2 : ℝ) * S₀ ^ 2 * (ρ * K) ^ 2 := by ring
  exact hmono.trans hval

private theorem oneParticle_weak_tendsto_zero_of_ball_sq_tendsto_zero
    (m : ℝ) (hm : 0 < m) (f : ℕ → SchwartzSpace4)
    (hnorm : ∀ n, ‖massShellRestriction m hm (f n)‖ = 1)
    (hball : ∀ K : ℝ, 0 < K →
      Tendsto (fun n => ∫ p : PhysProof.PauliJordan.Momentum in Metric.closedBall 0 K,
        ‖massShellRestrictionFn m hm (f n) p‖ ^ 2 * (1 / (2 * onShellEnergy m hm p)))
        atTop (𝓝 0))
    (w : OneParticleSpace m hm) :
    Tendsto (fun n => inner ℂ w (massShellRestriction m hm (f n))) atTop (𝓝 0) := by
  let D : Set (OneParticleSpace m hm) :=
    {ψ : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) |
      ∃ g : PhysProof.PauliJordan.Momentum → ℂ,
        ⇑ψ =ᵐ[massShellMeasure m hm] g ∧ HasCompactSupport g ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g}
  have hD : Dense D :=
    MeasureTheory.Lp.dense_hasCompactSupport_contDiff
      (μ := massShellMeasure m hm) (F := ℂ) (p := 2) (by norm_num)
  have hD_lim : ∀ ψ ∈ D,
      Tendsto (fun n => inner ℂ ψ (massShellRestriction m hm (f n))) atTop (𝓝 0) := by
    rintro ψ ⟨g, hψg, hg_supp, _⟩
    obtain ⟨K₀, hK₀⟩ := hg_supp.isCompact.isBounded.subset_closedBall
      (0 : PhysProof.PauliJordan.Momentum)
    let K : ℝ := max K₀ 1
    have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hKsub : tsupport g ⊆ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K :=
      hK₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hK_meas : MeasurableSet (Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K) :=
      measurableSet_closedBall
    let v : ℕ → OneParticleSpace m hm := fun n =>
      ((massShellRestrictionFn_memLp m hm (f n)).indicator hK_meas.nullMeasurableSet).toLp
        ((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator
          (massShellRestrictionFn m hm (f n)))
    have hinner_eq (n : ℕ) : inner ℂ ψ (massShellRestriction m hm (f n)) = inner ℂ ψ (v n) := by
      let ψL : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := ψ
      let u : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm (f n)
      let vn : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := v n
      change inner ℂ ψL u = inner ℂ ψL vn
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hψg, (massShellRestrictionFn_memLp m hm (f n)).coeFn_toLp,
        ((massShellRestrictionFn_memLp m hm (f n)).indicator
          hK_meas.nullMeasurableSet).coeFn_toLp]
        with p hpg hup hvp
      dsimp only [ψL, u, vn, v, massShellRestriction] at hup hvp ⊢
      rw [hpg, hup, hvp]
      by_cases hp : p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K
      · rw [Set.indicator_of_mem hp]
      · have hnot : p ∉ tsupport g := fun hm => hp (hKsub hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left, inner_zero_left]
    have hv_norm_sq (n : ℕ) : ‖v n‖ ^ 2 =
        ∫ p : PhysProof.PauliJordan.Momentum in Metric.closedBall 0 K,
          ‖massShellRestrictionFn m hm (f n) p‖ ^ 2 * (1 / (2 * onShellEnergy m hm p)) := by
      let vn : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := v n
      have hre : ‖v n‖ ^ 2 = (inner ℂ vn vn).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (v n)).symm
      rw [hre, MeasureTheory.L2.inner_def]
      have h1 : ∫ p, inner ℂ (vn p) (vn p) ∂(massShellMeasure m hm) =
          ∫ p, inner ℂ
              ((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator
                (massShellRestrictionFn m hm (f n)) p)
              ((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator
                (massShellRestrictionFn m hm (f n)) p)
            ∂(massShellMeasure m hm) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [((massShellRestrictionFn_memLp m hm (f n)).indicator
          hK_meas.nullMeasurableSet).coeFn_toLp] with p hvp
        dsimp only [vn, v] at hvp ⊢
        rw [hvp]
      rw [h1, massShellMeasure, integral_withDensity_eq_integral_toReal_smul]
      · have h2 : (∫ p : PhysProof.PauliJordan.Momentum,
              (ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))).toReal •
                inner ℂ
                  ((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator
                    (massShellRestrictionFn m hm (f n)) p)
                  ((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator
                    (massShellRestrictionFn m hm (f n)) p)) =
            ∫ p : PhysProof.PauliJordan.Momentum,
              (((Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K).indicator (fun q =>
                ‖massShellRestrictionFn m hm (f n) q‖ ^ 2 *
                  (1 / (2 * onShellEnergy m hm q))) p : ℝ) : ℂ) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le]
          by_cases hp : p ∈ Metric.closedBall (0 : PhysProof.PauliJordan.Momentum) K
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Complex.real_smul,
              inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
            push_cast; ring
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, inner_zero_left,
              smul_zero, Complex.ofReal_zero]
        rw [h2, integral_complex_ofReal, Complex.ofReal_re,
          MeasureTheory.integral_indicator measurableSet_closedBall]
      · exact (measurable_const.div (measurable_const.mul
          (onShellEnergy_contDiff m hm).continuous.measurable)).ennreal_ofReal
      · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hv_lim : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 0) := by
        simpa only [hv_norm_sq] using hball K hK
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n => ‖ψ‖ * ‖v n‖) (fun _ => norm_nonneg _)
      (fun n => by rw [hinner_eq n]; exact norm_inner_le_norm ψ (v n)) ?_
    simpa only [mul_zero] using hv_lim.const_mul ‖ψ‖
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hψ, hwψ⟩ := Metric.mem_closure_iff.mp (hD w) (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hwψ
  have hψ_ev : ∀ᶠ n in atTop, ‖inner ℂ ψ (massShellRestriction m hm (f n))‖ < ε / 2 := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp (hD_lim ψ hψ) (ε / 2) (half_pos hε))
  filter_upwards [hψ_ev] with n hn
  rw [dist_zero_right]
  have hsplit : inner ℂ w (massShellRestriction m hm (f n)) =
      inner ℂ (w - ψ) (massShellRestriction m hm (f n)) +
        inner ℂ ψ (massShellRestriction m hm (f n)) := by
    rw [inner_sub_left]; ring
  rw [hsplit]
  have h1 : ‖inner ℂ (w - ψ) (massShellRestriction m hm (f n))‖ ≤ ‖w - ψ‖ := by
    calc ‖inner ℂ (w - ψ) (massShellRestriction m hm (f n))‖
        ≤ ‖w - ψ‖ * ‖massShellRestriction m hm (f n)‖ := norm_inner_le_norm _ _
      _ = ‖w - ψ‖ := by rw [hnorm n, mul_one]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem dense_span_expVec_scalar (m : ℝ) (hm : 0 < m) :
    Dense ((Submodule.span ℂ
        (Set.range (PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec
          (h := OneParticleSpace m hm))) :
        Submodule ℂ (BoseFockSpace (OneParticleSpace m hm))) :
      Set (BoseFockSpace (OneParticleSpace m hm))) := by
  let h := OneParticleSpace m hm
  let C : Submodule ℂ (BoseFockSpace h) :=
    (Submodule.span ℂ
      (Set.range (PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec
        (h := h)))).topologicalClosure
  let InvAlg : StarSubalgebra ℂ (BoseFockSpace h →L[ℂ] BoseFockSpace h) :=
    { carrier := {A | (∀ x ∈ C, A x ∈ C) ∧ (∀ x ∈ C, (star A) x ∈ C)}
      mul_mem' := fun {a b} ha hb =>
        ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => by
          rw [star_mul]; exact hb.2 _ (ha.2 x hx)⟩
      one_mem' := ⟨fun _ hx => hx, fun _ hx => by rw [star_one]; exact hx⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun x hx => C.add_mem (ha.1 x hx) (hb.1 x hx),
         fun x hx => by rw [star_add]; exact C.add_mem (ha.2 x hx) (hb.2 x hx)⟩
      zero_mem' := ⟨fun _ _ => C.zero_mem, fun _ _ => by rw [star_zero]; exact C.zero_mem⟩
      algebraMap_mem' := fun c =>
        ⟨fun x hx => C.smul_mem c hx, fun x hx => by
          rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
          exact C.smul_mem (star c) hx⟩
      star_mem' := fun {a} ha => ⟨ha.2, by simpa only [star_star] using ha.1⟩ }
  have hInv_cl : IsClosed (InvAlg : Set (BoseFockSpace h →L[ℂ] BoseFockSpace h)) := by
    have h1 : IsClosed {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, A x ∈ C} := by
      have heq : {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, A x ∈ C} =
          ⋂ x : C, {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | A x.val ∈ (C : Set _)} := by
        ext A; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_closure.preimage
        (ContinuousLinearMap.apply ℂ (BoseFockSpace h) x.val).continuous
    have h2 : IsClosed {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, (star A) x ∈ C} :=
      h1.preimage continuous_star
    exact h1.inter h2
  have hgen_inv (f : h) (t : ℝ) (x : BoseFockSpace h) (hx : x ∈ C) :
      ((segalUnitaryGroup f).U t).toClm x ∈ C := by
    have hcl : IsClosed {z : BoseFockSpace h | ((segalUnitaryGroup f).U t).toClm z ∈ (C : Set _)} :=
      isClosed_closure.preimage ((segalUnitaryGroup f).U t).toClm.continuous
    refine closure_minimal ?_ hcl hx
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change ((segalUnitaryGroup f).U t).toClm
        (PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec w) ∈ C
      rw [PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.segalUnitaryGroup_expVec]
      exact C.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero =>
      change ((segalUnitaryGroup f).U t).toClm 0 ∈ C
      rw [map_zero]; exact C.zero_mem
    | add a b _ _ iha ihb =>
      change ((segalUnitaryGroup f).U t).toClm (a + b) ∈ C
      rw [map_add]; exact C.add_mem iha ihb
    | smul c a _ ih =>
      change ((segalUnitaryGroup f).U t).toClm (c • a) ∈ C
      rw [map_smul]; exact C.smul_mem c ih
  have hsub : segalLocalAlgebra (Set.univ : Set h) ≤ InvAlg := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hInv_cl
    rintro _ ⟨f, _, t, rfl⟩
    refine ⟨hgen_inv f t, fun x hx => ?_⟩
    rw [segalUnitaryGroup_star]
    exact hgen_inv f (-t) x hx
  have hd := segalLocalAlgebra_denseRange_vacuum (Set.univ : Set h) (by simp)
  have horb : PhysProof.VacuumAlgebraCyclicity.closedOrbit
      (segalLocalAlgebra (Set.univ : Set h)) (vacuum h) ≤ C := by
    refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
    rintro _ ⟨A, rfl⟩
    exact (hsub A.property).1 (vacuum h)
      (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨0, PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec_zero⟩))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  exact horb (hd x)

private theorem weylUnitary_weak_tendsto (m : ℝ) (hm : 0 < m)
    (u : ℕ → OneParticleSpace m hm) (hnorm : ∀ n, ‖u n‖ = 1)
    (hweak0 : ∀ w : OneParticleSpace m hm, Tendsto (fun n => inner ℂ w (u n)) atTop (𝓝 0))
    (φ : BoseFockSpace (OneParticleSpace m hm)) :
    Tendsto (fun n => inner ℂ (vacuum (OneParticleSpace m hm))
        (((segalUnitaryGroup (u n)).U 1).toClm φ))
      atTop (𝓝 (((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        inner ℂ (vacuum (OneParticleSpace m hm)) φ)) := by
  let c : ℂ := ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hc_le1 : ‖c‖ ≤ 1 := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    norm_num
  have hspan : ∀ ψ ∈ Submodule.span ℂ
        (Set.range (PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec
          (h := OneParticleSpace m hm))),
      Tendsto (fun n => inner ℂ (vacuum (OneParticleSpace m hm))
          (((segalUnitaryGroup (u n)).U 1).toClm ψ))
        atTop (𝓝 (c * inner ℂ (vacuum (OneParticleSpace m hm)) ψ)) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      have hvac_w : inner ℂ (vacuum (OneParticleSpace m hm))
          (PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec w) = 1 := by
        rw [← PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec_zero,
          PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.inner_expVec,
          inner_zero_left, Complex.exp_zero]
      have hval (n : ℕ) :
          inner ℂ (vacuum (OneParticleSpace m hm))
              (((segalUnitaryGroup (u n)).U 1).toClm
                (PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec w)) =
            Complex.exp ((-(1 / 2 : ℝ) : ℂ) + Complex.I * inner ℂ (u n) w) := by
        rw [PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.segalUnitaryGroup_expVec,
          inner_smul_right, ← PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.expVec_zero,
          PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.inner_expVec,
          inner_zero_left, Complex.exp_zero, mul_one, hnorm n]
        congr 1
        push_cast; ring
      have hlim_in : Tendsto (fun n => inner ℂ (u n) w) atTop (𝓝 0) := by
        have h1 : (fun n => inner ℂ (u n) w) = fun n => starRingEnd ℂ (inner ℂ w (u n)) :=
          funext fun n => (inner_conj_symm _ _).symm
        rw [h1]
        simpa only [Function.comp_def, map_zero] using
          (Complex.continuous_conj.tendsto 0).comp (hweak0 w)
      have hlim_exp :
          Tendsto (fun n => Complex.exp ((-(1 / 2 : ℝ) : ℂ) + Complex.I * inner ℂ (u n) w))
            atTop (𝓝 (Complex.exp ((-(1 / 2 : ℝ) : ℂ) + Complex.I * 0))) :=
        (Complex.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_in))
      rw [hvac_w, mul_one]
      have heq_c : Complex.exp ((-(1 / 2 : ℝ) : ℂ) + Complex.I * 0) = c := by
        rw [mul_zero, add_zero]
        dsimp only [c]
        rw [Complex.ofReal_exp]
        push_cast; rfl
      rw [heq_c] at hlim_exp
      simpa only [hval] using hlim_exp
    | zero =>
      simp only [map_zero, inner_zero_right, mul_zero, tendsto_const_nhds]
    | add a b _ _ iha ihb =>
      simp only [map_add, inner_add_right, mul_add]
      exact iha.add ihb
    | smul α a _ ih =>
      simp only [map_smul, inner_smul_right]
      have h := ih.const_mul α
      simpa only [mul_left_comm c α] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hψ, hφψ⟩ :=
    Metric.mem_closure_iff.mp (dense_span_expVec_scalar m hm φ) (ε / 4) (by positivity)
  rw [dist_eq_norm] at hφψ
  have hψ_ev : ∀ᶠ n in atTop,
      ‖inner ℂ (vacuum (OneParticleSpace m hm))
          (((segalUnitaryGroup (u n)).U 1).toClm ψ) -
        c * inner ℂ (vacuum (OneParticleSpace m hm)) ψ‖ < ε / 2 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hspan ψ hψ) (ε / 2) (half_pos hε))
  filter_upwards [hψ_ev] with n hn
  rw [dist_eq_norm]
  have hsplit :
      inner ℂ (vacuum (OneParticleSpace m hm)) (((segalUnitaryGroup (u n)).U 1).toClm φ) -
          c * inner ℂ (vacuum (OneParticleSpace m hm)) φ =
        (inner ℂ (vacuum (OneParticleSpace m hm))
            (((segalUnitaryGroup (u n)).U 1).toClm (φ - ψ)) -
          c * inner ℂ (vacuum (OneParticleSpace m hm)) (φ - ψ)) +
        (inner ℂ (vacuum (OneParticleSpace m hm)) (((segalUnitaryGroup (u n)).U 1).toClm ψ) -
          c * inner ℂ (vacuum (OneParticleSpace m hm)) ψ) := by
    simp only [map_sub, inner_sub_right]; ring
  rw [hsplit]
  have h1 : ‖inner ℂ (vacuum (OneParticleSpace m hm))
      (((segalUnitaryGroup (u n)).U 1).toClm (φ - ψ))‖ ≤ ‖φ - ψ‖ := by
    calc _ ≤ ‖vacuum (OneParticleSpace m hm)‖ *
          ‖((segalUnitaryGroup (u n)).U 1).toClm (φ - ψ)‖ := norm_inner_le_norm _ _
      _ = ‖φ - ψ‖ := by rw [vacuum_norm, one_mul, segalUnitaryGroup_norm]
  have h2 : ‖c * inner ℂ (vacuum (OneParticleSpace m hm)) (φ - ψ)‖ ≤ ‖φ - ψ‖ := by
    rw [norm_mul]
    calc ‖c‖ * ‖inner ℂ (vacuum (OneParticleSpace m hm)) (φ - ψ)‖
        ≤ 1 * (‖vacuum (OneParticleSpace m hm)‖ * ‖φ - ψ‖) :=
          mul_le_mul hc_le1 (norm_inner_le_norm _ _) (norm_nonneg _) zero_le_one
      _ = ‖φ - ψ‖ := by rw [vacuum_norm, one_mul, one_mul]
  have h3 : ‖inner ℂ (vacuum (OneParticleSpace m hm))
        (((segalUnitaryGroup (u n)).U 1).toClm (φ - ψ)) -
      c * inner ℂ (vacuum (OneParticleSpace m hm)) (φ - ψ)‖ ≤ 2 * ‖φ - ψ‖ :=
    (norm_sub_le _ _).trans (by linarith)
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem complex_exp_sub_one_le_three_mul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 3 * ‖z‖ := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp)
    (s := Metric.closedBall (0 : ℂ) 1) (C := (3 : ℝ))
    (fun w _ => Complex.differentiableAt_exp)
    (fun w hw => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      have hre : w.re ≤ 1 := by
        have h1 : w.re ≤ |w.re| := le_abs_self _
        have h2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        have h3 : ‖w‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
        linarith
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact (Real.exp_le_exp.mpr hre).trans hexp1.le)
    (convex_closedBall 0 1)
    (Metric.mem_closedBall_self zero_le_one)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
  simpa only [Complex.exp_zero, sub_zero] using hmv

private theorem norm_boost_shift_scaleTestFn (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (s : ℝ) (f : SchwartzSpace4) :
    ‖PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s)
        (massShellRestriction m hm (scaleTestFn ρ hρ f)) -
        massShellRestriction m hm (scaleTestFn ρ hρ f)‖ =
      ‖PhysProof.FockAntiunitary.poincareOneParticle (ρ * m) (mul_pos hρ hm) (boostPoinc s)
          (massShellRestriction (ρ * m) (mul_pos hρ hm) f) -
          massShellRestriction (ρ * m) (mul_pos hρ hm) f‖ := by
  have hlin : scaleTestFn ρ hρ (poincareActTestFn (0, xBoost s) f) - scaleTestFn ρ hρ f =
      scaleTestFn ρ hρ (poincareActTestFn (0, xBoost s) f - f) := by
    ext x
    change scaleTestFn ρ hρ (poincareActTestFn (0, xBoost s) f) x - scaleTestFn ρ hρ f x =
      scaleTestFn ρ hρ (poincareActTestFn (0, xBoost s) f - f) x
    rw [scaleTestFn_apply, scaleTestFn_apply, scaleTestFn_apply]
    change ρ⁻¹ ^ 3 * poincareActTestFn (0, xBoost s) f (ρ⁻¹ • x) - ρ⁻¹ ^ 3 * f (ρ⁻¹ • x) =
      ρ⁻¹ ^ 3 * (poincareActTestFn (0, xBoost s) f (ρ⁻¹ • x) - f (ρ⁻¹ • x))
    ring
  rw [PhysProof.FockAntiunitary.poincareOneParticle_restriction,
    PhysProof.FockAntiunitary.poincareOneParticle_restriction]
  change ‖massShellRestriction m hm (poincareActTestFn (0, xBoost s) (scaleTestFn ρ hρ f)) -
      massShellRestriction m hm (scaleTestFn ρ hρ f)‖ =
    ‖massShellRestriction (ρ * m) (mul_pos hρ hm) (poincareActTestFn (0, xBoost s) f) -
      massShellRestriction (ρ * m) (mul_pos hρ hm) f‖
  rw [scaleTestFn_comm_xBoost, ← massShellRestriction_sub, ← massShellRestriction_sub, hlin]
  have hsq := norm_sq_massShellRestriction_scaleTestFn ρ m hρ hm
    (poincareActTestFn (0, xBoost s) f - f)
  nlinarith [norm_nonneg (massShellRestriction m hm
      (scaleTestFn ρ hρ (poincareActTestFn (0, xBoost s) f - f))),
    norm_nonneg (massShellRestriction (ρ * m) (mul_pos hρ hm)
      (poincareActTestFn (0, xBoost s) f - f))]

private theorem stdDoubleCone_no_density_matrix
    (m : ℝ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) :
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (regionVN m hm (DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0])).toStarSubalgebra ≃⋆ₐ[ℂ]
          (K →L[ℂ] K)),
        ∀ x : (regionVN m hm (DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0])).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π x) := by
  let O : Set MinkowskiSpace := DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0]
  obtain ⟨r₀, A₀, h₀, c₀, hr₀, hA₀, hh₀, hc₀, hnorm_ge⟩ := boostAvgTestFn_massShell_norm_sq_ge
  obtain ⟨C₁, hC₁, hbd₁⟩ := massShellRestriction_norm_uniform_le seedTestFn
  obtain ⟨C₂, hC₂, hbd₂⟩ := massShellRestriction_norm_uniform_le
    (PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.boostDerivTestFn seedTestFn)
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0
    (FourierTransform.fourierInv (toComplexSchwartz seedTestFn))
  let M : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hM_ge1 (n : ℕ) : 1 ≤ M n := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hM_pos (n : ℕ) : 0 < M n := lt_of_lt_of_le one_pos (hM_ge1 n)
  let L : ℕ → ℝ := fun n => max (4 * A₀) ((768 * Real.pi * M n ^ 4 * (C₁ + 1)) ^ 2 / c₀)
  have hL_ge (n : ℕ) : 4 * A₀ ≤ L n := le_max_left _ _
  have hL_pos (n : ℕ) : 0 < L n := by linarith [hL_ge n]
  let N : ℕ → ℕ := fun n =>
    Nat.ceil (max (L n / h₀)
      (48 * M n ^ 2 * (2 * C₁ + L n * C₂ + 1) * Real.sqrt (L n / c₀))) + 1
  have hN_pos (n : ℕ) : 0 < N n := Nat.succ_pos _
  have hN_cast_pos (n : ℕ) : (0 : ℝ) < N n := Nat.cast_pos.mpr (hN_pos n)
  have hLN_le (n : ℕ) : L n / (N n : ℝ) ≤ h₀ := by
    have h1 : L n / h₀ ≤ (N n : ℝ) := by
      have hc := Nat.le_ceil (max (L n / h₀)
        (48 * M n ^ 2 * (2 * C₁ + L n * C₂ + 1) * Real.sqrt (L n / c₀)))
      have : (Nat.ceil (max (L n / h₀)
          (48 * M n ^ 2 * (2 * C₁ + L n * C₂ + 1) * Real.sqrt (L n / c₀))) : ℝ) ≤ (N n : ℝ) := by
        dsimp only [N]; push_cast; linarith
      exact (le_max_left _ _).trans (hc.trans this)
    exact (div_le_iff₀ (hN_cast_pos n)).mpr
      (by have := (div_le_iff₀ hh₀).mp h1; linarith)
  let ρ : ℕ → ℝ := fun n =>
    min (r₀ / (4 * m)) (min (R * Real.exp (-(L n)) / 48)
      (1 / (M n * Real.sqrt (L n / c₀ + 1))))
  have hρ_pos (n : ℕ) : 0 < ρ n :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρm_le (n : ℕ) : ρ n * m ≤ r₀ / 4 := by
    have h1 : ρ n ≤ r₀ / (4 * m) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hm.le
    have h3 : r₀ / (4 * m) * m = r₀ / 4 := by field_simp [hm.ne']
    linarith
  have hρ_supp (n : ℕ) : ρ n < R * Real.exp (-(L n)) / 24 := by
    have h1 : ρ n ≤ R * Real.exp (-(L n)) / 48 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 0 < R * Real.exp (-(L n)) := mul_pos hR (Real.exp_pos _)
    linarith
  have hρ_ball (n : ℕ) : L n / c₀ * ρ n ^ 2 ≤ 1 / M n ^ 2 := by
    have h1 : ρ n ≤ 1 / (M n * Real.sqrt (L n / c₀ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq : ρ n ^ 2 ≤ 1 / (M n ^ 2 * (L n / c₀ + 1)) := by
      have h2 := pow_le_pow_left₀ (hρ_pos n).le h1 2
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hden : 0 < M n ^ 2 * (L n / c₀ + 1) := by positivity
    calc L n / c₀ * ρ n ^ 2
        ≤ L n / c₀ * (1 / (M n ^ 2 * (L n / c₀ + 1))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (L n / c₀ + 1) * (1 / (M n ^ 2 * (L n / c₀ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / M n ^ 2 := by
          have hp : L n / c₀ + 1 ≠ 0 := by positivity
          rw [mul_one_div, mul_comm (M n ^ 2), div_mul_eq_div_div, div_self hp]
  let raw : ℕ → SchwartzSpace4 := fun n =>
    scaleTestFn (ρ n) (hρ_pos n) (boostAvgTestFn (L n) (N n) seedTestFn)
  let u_raw : ℕ → OneParticleSpace m hm := fun n => massShellRestriction m hm (raw n)
  have hu_raw_sq_ge (n : ℕ) : c₀ / L n ≤ ‖u_raw n‖ ^ 2 := by
    dsimp only [u_raw, raw]
    rw [norm_sq_massShellRestriction_scaleTestFn]
    exact hnorm_ge (ρ n * m) (mul_pos (hρ_pos n) hm) (L n) (N n) (hρm_le n) (hL_ge n)
      (hN_pos n) (hLN_le n)
  have hu_raw_pos (n : ℕ) : 0 < ‖u_raw n‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖u_raw n‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hcpos : 0 < c₀ / L n := div_pos hc₀ (hL_pos n)
    have hge := hu_raw_sq_ge n
    rw [h0, zero_pow two_ne_zero] at hge
    linarith
  have hinv_le (n : ℕ) : ‖u_raw n‖⁻¹ ≤ Real.sqrt (L n / c₀) := by
    have hsq : (‖u_raw n‖⁻¹) ^ 2 ≤ (Real.sqrt (L n / c₀)) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      calc (‖u_raw n‖ ^ 2)⁻¹ ≤ (c₀ / L n)⁻¹ := inv_anti₀ (div_pos hc₀ (hL_pos n)) (hu_raw_sq_ge n)
        _ = L n / c₀ := inv_div c₀ (L n)
    nlinarith [inv_pos.mpr (hu_raw_pos n), Real.sqrt_nonneg (L n / c₀)]
  let f : ℕ → SchwartzSpace4 := fun n => ‖u_raw n‖⁻¹ • raw n
  let u : ℕ → OneParticleSpace m hm := fun n => massShellRestriction m hm (f n)
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    dsimp only [u, f]
    rw [massShellRestriction_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (hu_raw_pos n).ne'
  have hf_supp (n : ℕ) :
      Function.support (f n : PhysProof.PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' interior O := by
    intro z hz
    have hz_raw : z ∈ Function.support (raw n : PhysProof.PauliJordan.Position → ℝ) := by
      rw [Function.mem_support] at hz ⊢
      intro h0
      exact hz (by change ‖u_raw n‖⁻¹ * raw n z = 0; rw [h0, mul_zero])
    exact boostAvgTestFn_scale_support_subset_stdDoubleCone hR (hL_pos n) (hN_pos n)
      (hρ_pos n) (hρ_supp n) hz_raw
  let x : ℕ → ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := fun n =>
    PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.wedgeWeylUnitary m hm (f n)
  have hx_mem (n : ℕ) : x n ∈ regionVN m hm O := by
    rw [regionVN_eq_regionVN_interior]
    exact PhysProof.Analysis.ModularTheory.BorelSpectralBridge.le_bicommutantVN _
      (PhysProof.FreeScalarLocalAlgebras.generator_mem m hm
        (WithLp.ofLp ⁻¹' interior O) (f n) (hf_supp n) 1)
  have hO_wedge : regionVN m hm O ≤ wedgeVN m hm := by
    rw [regionVN_eq_regionVN_interior]
    exact PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity.bicommutantVN_regionAlgebra_mono
      m hm (interior_stdDoubleCone_subset_rightRindlerWedge R)
  have hx_wedge (n : ℕ) : x n ∈ wedgeVN m hm := hO_wedge (hx_mem n)
  have hx_iso (n : ℕ) : star (x n) * x n = 1 :=
    PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.wedgeWeylUnitary_star_mul m hm (f n)
  let S := wedgeStandardModularData m hm
  let d : ℕ → ScalarFockSpace m hm := fun n => S.J ((star (x n)) S.xi)
  have hd_mem (n : ℕ) : (x n S.xi, d n) ∈ S.D.halfGraph := S.core_halfGraph (x n) (hx_wedge n)
  have hd_bound (n : ℕ) : ‖d n - x n S.xi‖ ≤ 1 / M n := by
    let δ : ℝ := 1 / (2 * M n ^ 2)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hpsi_norm : ‖x n S.xi‖ = 1 :=
      PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.wedgeWeylState_norm m hm (f n)
    have hd_norm : ‖d n‖ = ‖x n S.xi‖ := by
      dsimp only [d]
      rw [S.J.norm_map, hpsi_norm]
      change ‖(star ((segalUnitaryGroup (u n)).U 1).toClm) (vacuum (OneParticleSpace m hm))‖ = 1
      rw [segalUnitaryGroup_star, segalUnitaryGroup_norm, vacuum_norm]
    have hunit_bd : ∀ t ∈ Set.Icc (0 : ℝ) (2 / δ),
        ‖(PhysProof.Analysis.ModularTheory.BorelSpectralBridge.borelRealSpectralCalculus
            (fockBoostPVM m hm)).unitary t (x n S.xi) - x n S.xi‖ ≤ 1 / (2 * M n) := by
      intro t ht
      let s : ℝ := -2 * Real.pi * t
      have hs_abs : |s| ≤ 8 * Real.pi * M n ^ 2 := by
        have ht_le : t ≤ 4 * M n ^ 2 := by
          have h2δ : 2 / δ = 4 * M n ^ 2 := by dsimp only [δ]; field_simp [(hM_pos n).ne']; ring
          linarith [ht.2]
        dsimp only [s]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
          abs_of_nonneg ht.1]
        nlinarith [Real.pi_pos]
      have hu_shift :
          ‖PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s) (u n) - u n‖ ≤
            1 / (24 * M n ^ 2) := by
        have hraw_shift :
            ‖PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s) (u n) - u n‖ =
              ‖u_raw n‖⁻¹ *
                ‖PhysProof.FockAntiunitary.poincareOneParticle (ρ n * m)
                    (mul_pos (hρ_pos n) hm) (boostPoinc s)
                    (massShellRestriction (ρ n * m) (mul_pos (hρ_pos n) hm)
                      (boostAvgTestFn (L n) (N n) seedTestFn)) -
                  massShellRestriction (ρ n * m) (mul_pos (hρ_pos n) hm)
                    (boostAvgTestFn (L n) (N n) seedTestFn)‖ := by
          dsimp only [u, f]
          rw [massShellRestriction_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact congrArg (‖u_raw n‖⁻¹ * ·)
            (norm_boost_shift_scaleTestFn (ρ n) m (hρ_pos n) hm s
              (boostAvgTestFn (L n) (N n) seedTestFn))
        rw [hraw_shift]
        have hshift := boostAvgTestFn_boost_shift_le (ρ n * m) (mul_pos (hρ_pos n) hm)
          (L n) (hL_pos n) (N n) (hN_pos n) seedTestFn s
        have hc1 := hbd₁ (ρ n * m) (mul_pos (hρ_pos n) hm)
        have hc2 := hbd₂ (ρ n * m) (mul_pos (hρ_pos n) hm)
        have hcomb :
            ‖PhysProof.FockAntiunitary.poincareOneParticle (ρ n * m)
                (mul_pos (hρ_pos n) hm) (boostPoinc s)
                (massShellRestriction (ρ n * m) (mul_pos (hρ_pos n) hm)
                  (boostAvgTestFn (L n) (N n) seedTestFn)) -
              massShellRestriction (ρ n * m) (mul_pos (hρ_pos n) hm)
                (boostAvgTestFn (L n) (N n) seedTestFn)‖ ≤
              (2 * |s| / L n) * C₁ + (2 * C₁ + L n * C₂) / (N n : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ 2 * |s| / L n + 2 / (N n : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ L n / (N n : ℝ) by positivity)
          have halg : (2 * |s| / L n + 2 / (N n : ℝ)) * C₁ + L n / (N n : ℝ) * C₂ =
              (2 * |s| / L n) * C₁ + (2 * C₁ + L n * C₂) / (N n : ℝ) := by ring
          linarith
        have hterm1 : Real.sqrt (L n / c₀) * ((2 * |s| / L n) * C₁) ≤ 1 / (48 * M n ^ 2) := by
          have hL_ge2 : (768 * Real.pi * M n ^ 4 * (C₁ + 1)) ^ 2 / c₀ ≤ L n := le_max_right _ _
          have hsqrt_ge : 768 * Real.pi * M n ^ 4 * (C₁ + 1) ≤ Real.sqrt (c₀ * L n) := by
            have hsq : (768 * Real.pi * M n ^ 4 * (C₁ + 1)) ^ 2 ≤ c₀ * L n := by
              have := (div_le_iff₀ hc₀).mp hL_ge2
              linarith
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (by positivity)] at hrt
          have hident : Real.sqrt (L n / c₀) * ((2 * |s| / L n) * C₁) =
              (2 * |s| * C₁) / Real.sqrt (c₀ * L n) := by
            have h1 : Real.sqrt (L n / c₀) * Real.sqrt (c₀ * L n) = L n := by
              rw [← Real.sqrt_mul (by positivity)]
              have : L n / c₀ * (c₀ * L n) = L n ^ 2 := by field_simp [hc₀.ne']
              rw [this, Real.sqrt_sq (hL_pos n).le]
            have hsr : 0 < Real.sqrt (c₀ * L n) := Real.sqrt_pos.mpr (mul_pos hc₀ (hL_pos n))
            rw [eq_div_iff hsr.ne']
            calc Real.sqrt (L n / c₀) * ((2 * |s| / L n) * C₁) * Real.sqrt (c₀ * L n)
                = (Real.sqrt (L n / c₀) * Real.sqrt (c₀ * L n)) * (2 * |s| / L n * C₁) := by ring
              _ = L n * (2 * |s| / L n * C₁) := by rw [h1]
              _ = 2 * |s| * C₁ := by field_simp [(hL_pos n).ne']
          rw [hident, div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hc₀ (hL_pos n))) (by positivity)]
          have hnum : 2 * |s| * C₁ * (48 * M n ^ 2) ≤ 768 * Real.pi * M n ^ 4 * (C₁ + 1) := by
            have h1 : 2 * |s| ≤ 16 * Real.pi * M n ^ 2 := by linarith
            have h2 : 2 * |s| * C₁ ≤ (16 * Real.pi * M n ^ 2) * (C₁ + 1) :=
              mul_le_mul h1 (by linarith) hC₁ (by positivity)
            have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 48 * M n ^ 2 by positivity)
            linarith
          linarith
        have hterm2 : Real.sqrt (L n / c₀) * ((2 * C₁ + L n * C₂) / (N n : ℝ)) ≤
            1 / (48 * M n ^ 2) := by
          have hN_ge : 48 * M n ^ 2 * (2 * C₁ + L n * C₂ + 1) * Real.sqrt (L n / c₀) ≤
              (N n : ℝ) := by
            have hc := Nat.le_ceil (max (L n / h₀)
              (48 * M n ^ 2 * (2 * C₁ + L n * C₂ + 1) * Real.sqrt (L n / c₀)))
            have hsucc : (Nat.ceil (max (L n / h₀)
                (48 * M n ^ 2 * (2 * C₁ + L n * C₂ + 1) * Real.sqrt (L n / c₀))) : ℝ) ≤
                (N n : ℝ) := by
              dsimp only [N]; push_cast; linarith
            exact (le_max_right _ _).trans (hc.trans hsucc)
          have h1 : (2 * C₁ + L n * C₂) * Real.sqrt (L n / c₀) * (48 * M n ^ 2) ≤ (N n : ℝ) := by
            have ha : 2 * C₁ + L n * C₂ ≤ 2 * C₁ + L n * C₂ + 1 := by linarith
            have hb : (2 * C₁ + L n * C₂) * Real.sqrt (L n / c₀) ≤
                (2 * C₁ + L n * C₂ + 1) * Real.sqrt (L n / c₀) :=
              mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
            have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 48 * M n ^ 2 by positivity)
            linarith
          have h2 : Real.sqrt (L n / c₀) * ((2 * C₁ + L n * C₂) / (N n : ℝ)) =
              ((2 * C₁ + L n * C₂) * Real.sqrt (L n / c₀)) / (N n : ℝ) := by ring
          rw [h2, div_le_div_iff₀ (hN_cast_pos n) (by positivity)]
          linarith
        calc ‖u_raw n‖⁻¹ * _
            ≤ Real.sqrt (L n / c₀) *
                ((2 * |s| / L n) * C₁ + (2 * C₁ + L n * C₂) / (N n : ℝ)) :=
              mul_le_mul (hinv_le n) hcomb (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (L n / c₀) * ((2 * |s| / L n) * C₁) +
                Real.sqrt (L n / c₀) * ((2 * C₁ + L n * C₂) / (N n : ℝ)) := mul_add _ _ _
          _ ≤ 1 / (48 * M n ^ 2) + 1 / (48 * M n ^ 2) := add_le_add hterm1 hterm2
          _ = 1 / (24 * M n ^ 2) := by field_simp [(hM_pos n).ne']; ring
      let Uψ : ScalarFockSpace m hm :=
        (PhysProof.Analysis.ModularTheory.BorelSpectralBridge.borelRealSpectralCalculus
          (fockBoostPVM m hm)).unitary t (x n S.xi)
      have hUψ_eq : Uψ =
          ((PhysProof.BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (x n S.xi) := by
        dsimp only [Uψ]
        change (wedgeStandardModularData m hm).D.unitary t (x n S.xi) = _
        rw [bisognano_wichmann_modular_flow, stoneGroupB_fockBoostPVM]; rfl
      have hUψ_norm : ‖Uψ‖ = 1 := by
        rw [hUψ_eq]
        exact (((PhysProof.BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).norm_apply
          (x n S.xi)).trans hpsi_norm
      let z : ℂ := inner ℂ (u n)
        (PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s) (u n)) - 1
      have hz_eq : z = inner ℂ (u n)
          (PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s) (u n) - u n) := by
        dsimp only [z]
        rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hu_norm n]
        simp
      have hz_le : ‖z‖ ≤ 1 / (24 * M n ^ 2) := by
        rw [hz_eq]
        calc ‖inner ℂ (u n)
              (PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s) (u n) - u n)‖
            ≤ ‖u n‖ * ‖PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s) (u n) -
                u n‖ := norm_inner_le_norm _ _
          _ = ‖PhysProof.FockAntiunitary.poincareOneParticle m hm (boostPoinc s) (u n) - u n‖ := by
              rw [hu_norm n, one_mul]
          _ ≤ 1 / (24 * M n ^ 2) := hu_shift
      have hz_le1 : ‖z‖ ≤ 1 := hz_le.trans (by
        rw [div_le_one (by positivity)]
        nlinarith [hM_ge1 n])
      have hchar : inner ℂ (x n S.xi) Uψ = Complex.exp z := by
        rw [hUψ_eq]
        have hch :=
          PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.wedgeWeylState_boost_characteristic
            m hm (f n) t
        change inner ℂ (x n S.xi)
          (((PhysProof.BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (x n S.xi)) = _ at hch
        rw [hch]
        congr 1
        dsimp only [z, u, s, boostPoinc]
        rw [hu_norm n]
        simp
      have hdiff_sq : ‖Uψ - x n S.xi‖ ^ 2 ≤ (1 / (2 * M n)) ^ 2 := by
        have hnorm_sub : ‖Uψ - x n S.xi‖ ^ 2 = 2 - 2 * (inner ℂ (x n S.xi) Uψ).re := by
          rw [norm_sub_sq (𝕜 := ℂ), hUψ_norm, hpsi_norm]
          have hsym : RCLike.re (inner ℂ Uψ (x n S.xi)) = (inner ℂ (x n S.xi) Uψ).re :=
            inner_re_symm (𝕜 := ℂ) (x n S.xi) Uψ |>.symm
          linarith
        rw [hnorm_sub, hchar]
        have hexp_re : 1 - (Complex.exp z).re ≤ 3 * ‖z‖ := by
          have h1 : 1 - (Complex.exp z).re = (1 - Complex.exp z).re := by simp
          rw [h1]
          calc (1 - Complex.exp z).re ≤ |(1 - Complex.exp z).re| := le_abs_self _
            _ ≤ ‖1 - Complex.exp z‖ := Complex.abs_re_le_norm _
            _ = ‖Complex.exp z - 1‖ := norm_sub_rev _ _
            _ ≤ 3 * ‖z‖ := complex_exp_sub_one_le_three_mul hz_le1
        have h2 : 2 - 2 * (Complex.exp z).re ≤ 6 * ‖z‖ := by linarith
        have h3 : 6 * ‖z‖ ≤ 1 / (4 * M n ^ 2) := by
          have := mul_le_mul_of_nonneg_left hz_le (by norm_num : (0 : ℝ) ≤ 6)
          have heq : 6 * (1 / (24 * M n ^ 2)) = 1 / (4 * M n ^ 2) := by
            field_simp [(hM_pos n).ne']; ring
          linarith
        have h4 : (1 / (2 * M n)) ^ 2 = 1 / (4 * M n ^ 2) := by
          field_simp [(hM_pos n).ne']; ring
        linarith
      change ‖Uψ - x n S.xi‖ ≤ 1 / (2 * M n)
      nlinarith [norm_nonneg (Uψ - x n S.xi), div_pos one_pos (mul_pos two_pos (hM_pos n))]
    have hhg := halfGraph_norm_sub_le_of_unitary_bound (fockBoostPVM m hm)
      (hd_mem n) hd_norm hδ_pos hunit_bd
    rw [hpsi_norm, one_pow, mul_one] at hhg
    have hsq_eq : δ + 2 * (1 / (2 * M n)) ^ 2 = (1 / M n) ^ 2 := by
      dsimp only [δ]; field_simp [(hM_pos n).ne']; ring
    rw [hsq_eq] at hhg
    nlinarith [norm_nonneg (d n - x n S.xi), div_pos one_pos (hM_pos n)]
  have hd_lim : Tendsto (fun n => ‖d n - x n S.xi‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hd_bound ?_
    simpa only [M, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu_weak0 : ∀ w : OneParticleSpace m hm, Tendsto (fun n => inner ℂ w (u n)) atTop (𝓝 0) := by
    refine oneParticle_weak_tendsto_zero_of_ball_sq_tendsto_zero m hm f hu_norm fun K hK => ?_
    refine squeeze_zero
      (fun n => MeasureTheory.setIntegral_nonneg measurableSet_closedBall fun p _ =>
        mul_nonneg (sq_nonneg _) (massShellDensity_pos m hm p).le)
      (fun n => ?_)
      (by
        have h1 : Tendsto (fun n : ℕ => 1 / M n ^ 2) atTop (𝓝 (0 : ℝ)) := by
          have hp : Tendsto (fun n : ℕ => (1 / M n) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
          have hfun : (fun n : ℕ => 1 / M n ^ 2) = fun n => (1 / M n) ^ 2 := by
            funext n; rw [div_pow, one_pow]
          rw [hfun]
          simpa only [zero_pow two_ne_zero] using hp
        simpa only [mul_zero] using h1.const_mul ((27 / 2 : ℝ) * S₀ ^ 2 * K ^ 2))
    have hscale_int :
        ∫ p : PhysProof.PauliJordan.Momentum in Metric.closedBall 0 K,
            ‖massShellRestrictionFn m hm (f n) p‖ ^ 2 * (1 / (2 * onShellEnergy m hm p)) =
          (‖u_raw n‖⁻¹) ^ 2 *
            ∫ p : PhysProof.PauliJordan.Momentum in Metric.closedBall 0 K,
              ‖massShellRestrictionFn m hm (raw n) p‖ ^ 2 * (1 / (2 * onShellEnergy m hm p)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_closedBall fun p _ => ?_
      dsimp only [f]
      rw [congrFun (massShellRestrictionFn_smul m hm ‖u_raw n‖⁻¹ (raw n)) p, Pi.smul_apply,
        smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, mul_assoc]
    rw [hscale_int]
    have hinv_sq : (‖u_raw n‖⁻¹) ^ 2 ≤ L n / c₀ := by
      rw [inv_pow]
      calc (‖u_raw n‖ ^ 2)⁻¹ ≤ (c₀ / L n)⁻¹ := inv_anti₀ (div_pos hc₀ (hL_pos n)) (hu_raw_sq_ge n)
        _ = L n / c₀ := inv_div c₀ (L n)
    have hball_raw := massShellRestriction_scale_boostAvg_ball_norm_sq_le
      m (ρ n) (L n) K (N n) hm (hρ_pos n) (hN_pos n) hK
    dsimp only [massShellWt] at hball_raw
    calc (‖u_raw n‖⁻¹) ^ 2 *
          ∫ p in Metric.closedBall 0 K,
            ‖massShellRestrictionFn m hm (raw n) p‖ ^ 2 * (1 / (2 * onShellEnergy m hm p))
        ≤ (L n / c₀) * ((27 / 2 : ℝ) * S₀ ^ 2 * (ρ n * K) ^ 2) :=
          mul_le_mul hinv_sq hball_raw
            (MeasureTheory.setIntegral_nonneg measurableSet_closedBall fun p _ =>
              mul_nonneg (sq_nonneg _) (massShellDensity_pos m hm p).le)
            (by positivity)
      _ = ((27 / 2 : ℝ) * S₀ ^ 2 * K ^ 2) * (L n / c₀ * ρ n ^ 2) := by ring
      _ ≤ ((27 / 2 : ℝ) * S₀ ^ 2 * K ^ 2) * (1 / M n ^ 2) :=
          mul_le_mul_of_nonneg_left (hρ_ball n) (by positivity)
  have hε_lim : Tendsto (fun n => 2 * ‖d n - x n S.xi‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd_lim.const_mul 2
  have hcomm : ∀ (n : ℕ) (y : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      y ∈ (regionVN m hm O).toStarSubalgebra →
      ‖inner ℂ (vacuum (OneParticleSpace m hm))
          ((x n * y - y * x n) (vacuum (OneParticleSpace m hm)))‖ ≤
        (2 * ‖d n - x n S.xi‖) * ‖y‖ :=
    fun n y hy => commutator_bound_of_halfGraph S (hx_wedge n) (hO_wedge hy) (hd_mem n)
  have hc_lt1 : ‖((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  exact no_density_operator_of_almost_central_unitaries
    (regionVN m hm O).toStarSubalgebra (vacuum (OneParticleSpace m hm))
    ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ) hc_lt1 x hx_mem hx_iso
    (fun n => 2 * ‖d n - x n S.xi‖) hε_lim hcomm
    (fun y _ => weylUnitary_weak_tendsto m hm u hu_norm hu_weak0 (y (vacuum _)))

theorem freeScalar_doubleCone_no_density_matrix
    (m : ℝ) (hm : 0 < m) (a b : MinkowskiSpace)
    (ht : a 0 < b 0) (htl : lorentzInner (b - a) (b - a) < 0) :
    regionVN m hm (DoubleCone a b) = regionVN m hm (interior (DoubleCone a b)) ∧
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (regionVN m hm (DoubleCone a b)).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ x : (regionVN m hm (DoubleCone a b)).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π x) := by
  refine ⟨regionVN_eq_regionVN_interior m hm (DoubleCone a b), ?_⟩
  obtain ⟨R, g, hR, hDC⟩ := doubleCone_eq_poincareActOnRegion_std a b ht htl
  rw [← hDC]
  exact no_density_matrix_of_poincare_equiv m hm g
    (DoubleCone ![-R, R, 0, 0] ![R, R, 0, 0])
    (stdDoubleCone_no_density_matrix m hm R hR)

end


assert_no_sorry doubleCone_no_density_matrix_of_wedge_almost_fixed_unitaries
assert_no_sorry freeScalar_doubleCone_no_density_matrix
assert_pure_kernel doubleCone_no_density_matrix_of_wedge_almost_fixed_unitaries
assert_pure_kernel freeScalar_doubleCone_no_density_matrix
assert_statement_coupled doubleCone_no_density_matrix_of_wedge_almost_fixed_unitaries
  [regionVN, poincareWedgeStandardModularData, vacuum, DensityOperatorOn, operatorTrace]
assert_statement_coupled freeScalar_doubleCone_no_density_matrix
  [DoubleCone, regionVN, vacuum, DensityOperatorOn, operatorTrace]

end PhysProof.Physics.QFT.FreeField.DoubleConeNoDensityMatrix
