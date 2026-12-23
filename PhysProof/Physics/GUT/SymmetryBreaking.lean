import Mathlib.Tactic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.SimpleRing.Principal
import PhysProof.Physics.GUT.StandardModelGroup
import PhysProof.Physics.GUT.GeorgiGlashow
import PhysProof.Physics.GUT.ElitzurInequality
import PhysProof.Physics.GUT.FmsMechanism
import PhysProof.Algebra.LieGroup.Representations
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! GUT Symmetry Breaking — The Higgs mechanism for GUT breaking — SU(5) → SM via adjoint Higgs VEV, plus Fröhlich-Morchio-Strocchi rigorous reformulation. -/

noncomputable section

namespace PhysProof

structure ScalarField (G V : Type*) [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] where
  rep : LieGroupRep G V
  potential : V → ℝ
  potential_invariant : ∀ (g : G) (v : V), potential (rep.ρ g v) = potential v

def adjointHiggsPotential (mu_sq la1 la2 : ℝ)
    (Phi : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  let trPhi2 := (Matrix.trace (Phi * Phi)).re
  let trPhi4 := (Matrix.trace (Phi * Phi * Phi * Phi)).re
  (-mu_sq) * trPhi2 + la1 * trPhi2 ^ 2 + la2 * trPhi4

def gutBreakingVEV (v : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal (fun i =>
    if i.val < 3 then ((-1 : ℝ) / 3 : ℝ) * v
    else ((1 : ℝ) / 2 : ℝ) * v)

theorem gutBreakingVEV_traceless (v : ℝ) :
    Matrix.trace (gutBreakingVEV v) = 0 := by
  unfold gutBreakingVEV
  simp [Matrix.trace_diagonal, Fin.sum_univ_five]
  ring

theorem gutBreakingVEV_hermitian (v : ℝ) :
    (gutBreakingVEV v).conjTranspose = gutBreakingVEV v := by
  ext i j
  simp only [gutBreakingVEV, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split
  ·
    subst_vars
    simp only [ite_true]
    split <;> simp [star_mul', RCLike.star_def]
  ·
    rename_i h
    have hij : i ≠ j := fun heq => h (heq.symm)
    simp only [hij, ite_false, star_zero]

def vevStabilizer (v : ℝ) (hv : v ≠ 0) : Subgroup SU5 where
  carrier := { g | (g : Matrix (Fin 5) (Fin 5) ℂ) *
    gutBreakingVEV v = gutBreakingVEV v * (g : Matrix (Fin 5) (Fin 5) ℂ) }
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    have hab : ((a * b : SU5) : Matrix (Fin 5) (Fin 5) ℂ) =
      (a : Matrix (Fin 5) (Fin 5) ℂ) * (b : Matrix (Fin 5) (Fin 5) ℂ) := by
      simp [Submonoid.coe_mul]
    rw [hab, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    set A := (a : Matrix (Fin 5) (Fin 5) ℂ) with hA_def
    set Φ := gutBreakingVEV v
    have hmem : A ∈ Matrix.unitaryGroup (Fin 5) ℂ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup a.2
    have hAu : star A * A = 1 := (Matrix.mem_unitaryGroup_iff'.mp hmem)
    have hAu' : A * star A = 1 := (Matrix.mem_unitaryGroup_iff.mp hmem)
    have hinv : (↑(a⁻¹ : SU5) : Matrix (Fin 5) (Fin 5) ℂ) = star A := by
      show (a⁻¹ : SU5).1 = star A
      rw [show (a⁻¹ : SU5) = star a from rfl]
      exact Matrix.specialUnitaryGroup.coe_star a
    rw [hinv]
    have step1 : star A * (A * Φ) = Φ := by
      rw [← mul_assoc, hAu, one_mul]
    have step2 : star A * (Φ * A) = star A * Φ * A := by
      rw [mul_assoc]
    have step3 : star A * Φ * A = Φ := by
      rw [← step2, ← ha, step1]
    have step4 : star A * Φ * (A * star A) = Φ * star A := by
      rw [← mul_assoc, step3]
    rw [← step4, hAu', mul_one]

private theorem inclSM_mem_stabilizer
    (x : StandardModelGroup) (v : ℝ) (_ : v ≠ 0) :
    (inclSM x : Matrix (Fin 5) (Fin 5) ℂ) * gutBreakingVEV v =
    gutBreakingVEV v *
      (inclSM x : Matrix (Fin 5) (Fin 5) ℂ) := by
  obtain ⟨h, g, α⟩ := x
  ext i j
  simp only [inclSM, inclSM_SU5, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.mul_apply, gutBreakingVEV,
    Matrix.diagonal_apply, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    mul_ite, mul_zero, ite_mul, zero_mul,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp_all [finSumFinEquiv, Fin.addCases, Matrix.fromBlocks,
      Matrix.of_apply, Sum.elim] <;>
    (try push_cast) <;> ring

theorem inclSM_range_le_stabilizer
    (v : ℝ) (hv : v ≠ 0) :
    inclSM.range ≤ vevStabilizer v hv := by
  intro g ⟨x, hx⟩
  simp only [vevStabilizer, Subgroup.mem_mk]
  rw [← hx]; exact inclSM_mem_stabilizer x v hv

private lemma vev_eigenvalues_ne (v : ℝ) (hv : v ≠ 0) :
    ((-1 : ℝ) / 3 : ℝ) * v ≠ ((1 : ℝ) / 2 : ℝ) * v := by
  intro h
  have : ((-1 : ℝ) / 3 - 1 / 2) * v = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h2
  · norm_num at h1
  · exact hv h2

private lemma offDiag_zero_of_comm_vev
    (g : Matrix (Fin 5) (Fin 5) ℂ) (v : ℝ) (hv : v ≠ 0)
    (hcomm : g * gutBreakingVEV v = gutBreakingVEV v * g)
    (i j : Fin 5) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    g i j = 0 := by
  have hij := congr_fun (congr_fun hcomm i) j
  simp only [Matrix.mul_apply, gutBreakingVEV, Matrix.diagonal_apply,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    mul_ite, mul_zero, ite_mul, zero_mul] at hij
  have hi3 : i.val < 3 := hi
  have hj3 : ¬(j.val < 3) := by omega
  simp only [hi3, ↓reduceIte, hj3] at hij
  push_cast at hij
  have h56 : ((5 : ℝ) / 6 * v : ℝ) ≠ 0 := by
    apply mul_ne_zero _ hv; norm_num
  have h56c : ((5 / 6 * v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h56
  have key : g i j * ((5 / 6 * v : ℝ) : ℂ) = 0 := by
    have : g i j * (1 / 2 * (↑v : ℂ) - (-1) / 3 * ↑v) = 0 := by
      rw [mul_sub, hij]; ring
    convert this using 2; push_cast; ring
  exact (mul_eq_zero.mp key).resolve_right h56c

private lemma offDiag_zero_of_comm_vev'
    (g : Matrix (Fin 5) (Fin 5) ℂ) (v : ℝ) (hv : v ≠ 0)
    (hcomm : g * gutBreakingVEV v = gutBreakingVEV v * g)
    (i j : Fin 5) (hi : 3 ≤ i.val) (hj : j.val < 3) :
    g i j = 0 := by
  have hVsym : gutBreakingVEV v = (gutBreakingVEV v).transpose := by
    ext a b; simp [gutBreakingVEV, Matrix.diagonal_apply, Matrix.transpose_apply]
    split <;> split <;> simp_all
  have hcommT : g.transpose * gutBreakingVEV v =
      gutBreakingVEV v * g.transpose := by
    have h1 := congr_arg Matrix.transpose hcomm
    simp only [Matrix.transpose_mul] at h1
    rw [← hVsym] at h1
    exact h1.symm
  have := offDiag_zero_of_comm_vev g.transpose v hv hcommT j i hj hi
  simp [Matrix.transpose_apply] at this
  exact this

private lemma circle_star_mul_self' (α : Circle) (n : ℤ) :
    starRingEnd ℂ ((α : ℂ) ^ n) * (α : ℂ) ^ n = 1 := by
  have hn : ‖(α : ℂ) ^ n‖ = 1 := by
    rw [norm_zpow]; simp [Circle.norm_coe α]
  rw [← Complex.inv_eq_conj hn, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]

private lemma circle_mul_star_self' (α : Circle) (n : ℤ) :
    (α : ℂ) ^ n * starRingEnd ℂ ((α : ℂ) ^ n) = 1 := by
  rw [mul_comm]; exact circle_star_mul_self' α n

private theorem stabilizer_le_inclSM_range
    (v : ℝ) (hv : v ≠ 0) :
    vevStabilizer v hv ≤ inclSM.range := by
  intro g hg
  simp only [vevStabilizer, Subgroup.mem_mk, Set.mem_setOf_eq] at hg
  set G := (g : Matrix (Fin 5) (Fin 5) ℂ) with hG_def
  have hGmem : G ∈ Matrix.specialUnitaryGroup (Fin 5) ℂ := g.prop
  have hGu : G ∈ Matrix.unitaryGroup (Fin 5) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup hGmem
  have hGstarG := Matrix.mem_unitaryGroup_iff'.mp hGu
  have hGdet : G.det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp hGmem).2
  have hoff1 : ∀ i j : Fin 5, i.val < 3 → 3 ≤ j.val → G i j = 0 :=
    fun i j hi hj => offDiag_zero_of_comm_vev G v hv hg i j hi hj
  have hoff2 : ∀ i j : Fin 5, 3 ≤ i.val → j.val < 3 → G i j = 0 :=
    fun i j hi hj => offDiag_zero_of_comm_vev' G v hv hg i j hi hj
  set U : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ with hU_def
  set V' : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
    G ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩ with hV_def
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  set B := Matrix.fromBlocks U 0 0 V'
  have hblock : G = Matrix.reindex e e B := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, B]
    rcases hsi : e.symm i with i' | i' <;> rcases hsj : e.symm j with j' | j'
    ·
      simp only [Matrix.fromBlocks_apply₁₁, hU_def]
      have hi_eq : i = e (Sum.inl i') := by rw [← hsi]; simp
      have hj_eq : j = e (Sum.inl j') := by rw [← hsj]; simp
      congr 1 <;> (apply Fin.ext; simp [hi_eq, hj_eq, e, finSumFinEquiv])
    ·
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      apply hoff1
      · have : i = e (Sum.inl i') := by rw [← hsi]; simp
        simp [this, e, finSumFinEquiv]
      · have : j = e (Sum.inr j') := by rw [← hsj]; simp
        simp [this, e, finSumFinEquiv]
    ·
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      apply hoff2
      · have : i = e (Sum.inr i') := by rw [← hsi]; simp
        simp [this, e, finSumFinEquiv]
      · have : j = e (Sum.inl j') := by rw [← hsj]; simp
        simp [this, e, finSumFinEquiv]
    ·
      simp only [Matrix.fromBlocks_apply₂₂, hV_def]
      have hi_eq : i = e (Sum.inr i') := by rw [← hsi]; simp
      have hj_eq : j = e (Sum.inr j') := by rw [← hsj]; simp
      congr 1 <;> (apply Fin.ext; simp [hi_eq, hj_eq, e, finSumFinEquiv]; omega)
  have hBstarB : B.conjTranspose * B = 1 := by
    have hGunit : G.conjTranspose * G = 1 := hGstarG
    rw [hblock, Matrix.conjTranspose_reindex] at hGunit
    have hinj := (Matrix.reindex e e :
      Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ ≃ _).injective
    apply hinj
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_one_equiv] at hGunit ⊢
    exact hGunit
  have hBfb : B.conjTranspose * B =
      Matrix.fromBlocks (U.conjTranspose * U) 0 0 (V'.conjTranspose * V') := by
    simp only [B, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hBfb, ← Matrix.fromBlocks_one] at hBstarB
  have hUu : U.conjTranspose * U = 1 :=
    (Matrix.fromBlocks_inj.mp hBstarB).1
  have hVu : V'.conjTranspose * V' = 1 :=
    (Matrix.fromBlocks_inj.mp hBstarB).2.2.2
  have hdetUV : U.det * V'.det = 1 := by
    rw [hblock] at hGdet
    rw [Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₁₂] at hGdet
    exact hGdet
  have hdetU_ne : U.det ≠ 0 := left_ne_zero_of_mul_eq_one hdetUV
  have hdetU_mem_circle : U.det ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hmem := Matrix.det_of_mem_unitary
      (Matrix.mem_unitaryGroup_iff'.mpr hUu)
    have h1 : U.det * (starRingEnd ℂ) U.det = 1 := hmem.2
    rw [Complex.mul_conj] at h1
    rw [Complex.normSq_eq_norm_sq] at h1
    have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg U.det, sq_nonneg (‖U.det‖ - 1)]
  set detU_inv_circle : Circle :=
    ⟨U.det⁻¹, by
      show U.det⁻¹ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_inv,
        (mem_sphere_zero_iff_norm.mp hdetU_mem_circle), inv_one]⟩
  set α : Circle := Circle.exp (Complex.arg U.det⁻¹ / 6)
  have hα6 : (α : ℂ) ^ (6 : ℕ) = U.det⁻¹ := by
    have hpow : α ^ 6 = detU_inv_circle := by
      show Circle.exp (Complex.arg U.det⁻¹ / 6) ^ 6 = detU_inv_circle
      rw [← Circle.exp_natCast_mul,
        show (6 : ℕ) * (Complex.arg U.det⁻¹ / 6) =
          Complex.arg U.det⁻¹ from by push_cast; ring]
      exact Circle.exp_arg detU_inv_circle
    exact congr_arg Subtype.val hpow
  have hα6z : (α : ℂ) ^ (6 : ℤ) = U.det⁻¹ := by
    exact_mod_cast hα6
  set h_mat := (α : ℂ) ^ (2 : ℤ) • U
  have hh_u : h_mat.conjTranspose * h_mat = 1 := by
    simp only [h_mat, Matrix.conjTranspose_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    rw [show star ((α : ℂ) ^ (2 : ℤ)) =
      starRingEnd ℂ ((α : ℂ) ^ (2 : ℤ)) from rfl,
      circle_mul_star_self', one_smul, hUu]
  have hh_det : h_mat.det = 1 := by
    simp only [h_mat, Matrix.det_smul, Fintype.card_fin]
    rw [← zpow_natCast, ← zpow_mul,
      show (2 : ℤ) * (3 : ℕ) = (6 : ℤ) from by norm_num,
      hα6z, inv_mul_cancel₀ hdetU_ne]
  have hh_mem : h_mat ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
    ⟨Matrix.mem_unitaryGroup_iff'.mpr hh_u, hh_det⟩
  set k_mat := (α : ℂ) ^ (-(3 : ℤ)) • V'
  have hk_u : k_mat.conjTranspose * k_mat = 1 := by
    simp only [k_mat, Matrix.conjTranspose_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    rw [show star ((α : ℂ) ^ (-(3 : ℤ))) =
      starRingEnd ℂ ((α : ℂ) ^ (-(3 : ℤ))) from rfl,
      circle_mul_star_self', one_smul, hVu]
  have hk_det : k_mat.det = 1 := by
    simp only [k_mat, Matrix.det_smul, Fintype.card_fin]
    rw [← zpow_natCast, ← zpow_mul,
      show -(3 : ℤ) * (2 : ℕ) = -(6 : ℤ) from by norm_num,
      zpow_neg, hα6z, inv_inv, hdetUV]
  have hk_mem : k_mat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.mem_unitaryGroup_iff'.mpr hk_u, hk_det⟩
  set x : StandardModelGroup :=
    (⟨h_mat, hh_mem⟩, ⟨k_mat, hk_mem⟩, α)
  rw [MonoidHom.mem_range]
  refine ⟨x, Subtype.ext ?_⟩
  change inclSM_SU5 ⟨h_mat, hh_mem⟩ ⟨k_mat, hk_mem⟩ α = G
  unfold inclSM_SU5
  rw [hblock]
  congr 1
  simp only [B]
  have hupper : (↑α : ℂ) ^ (-(2 : ℤ)) • h_mat = U := by
    simp only [h_mat, smul_smul]
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α)), one_smul]
  have hlower : (↑α : ℂ) ^ (3 : ℤ) • k_mat = V' := by
    simp only [k_mat, smul_smul]
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α)), one_smul]
  rw [hupper, hlower]

private theorem inclSM_range_eq_stabilizer
    (v : ℝ) (hv : v ≠ 0) :
    inclSM.range = vevStabilizer v hv :=
  le_antisymm (inclSM_range_le_stabilizer v hv)
    (stabilizer_le_inclSM_range v hv)

private theorem inclSM_ker_eq_smKernel' :
    inclSM.ker = SMKernel := by
  apply le_antisymm
  · intro x hx
    have hinj := inclSM_quotient_injective
    have hx' : QuotientGroup.lift SMKernel inclSM
        smKernel_le_inclSM_ker
        (QuotientGroup.mk x) = 1 := by
      simp [QuotientGroup.lift_mk,
        MonoidHom.mem_ker.mp hx]
    have hx'' : QuotientGroup.lift SMKernel inclSM
        smKernel_le_inclSM_ker
        (QuotientGroup.mk x) =
      QuotientGroup.lift SMKernel inclSM
        smKernel_le_inclSM_ker 1 := by
      rw [hx', map_one]
    exact (QuotientGroup.eq_one_iff x).mp
      (hinj hx'')
  · exact smKernel_le_inclSM_ker

private def inclSM_to_stabilizer
    (v : ℝ) (hv : v ≠ 0) :
    StandardModelGroup →*
      (vevStabilizer v hv) where
  toFun x :=
    ⟨inclSM x, inclSM_mem_stabilizer x v hv⟩
  map_one' := Subtype.ext (map_one inclSM)
  map_mul' x y :=
    Subtype.ext (map_mul inclSM x y)

private theorem inclSM_to_stabilizer_surjective
    (v : ℝ) (hv : v ≠ 0) :
    Function.Surjective
      (inclSM_to_stabilizer v hv) := by
  intro ⟨g, hg⟩
  have hmem : g ∈ inclSM.range := by
    rw [inclSM_range_eq_stabilizer v hv]
    exact hg
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, Subtype.ext hx⟩

private theorem inclSM_to_stabilizer_ker
    (v : ℝ) (hv : v ≠ 0) :
    (inclSM_to_stabilizer v hv).ker =
      SMKernel := by
  ext x
  simp only [MonoidHom.mem_ker,
    inclSM_to_stabilizer, MonoidHom.coe_mk,
    OneHom.coe_mk]
  constructor
  · intro h
    have hv : inclSM x = 1 :=
      congr_arg Subtype.val h
    rw [← inclSM_ker_eq_smKernel']
    exact MonoidHom.mem_ker.mpr hv
  · intro h
    have : x ∈ inclSM.ker :=
      inclSM_ker_eq_smKernel' ▸ h
    exact Subtype.ext (MonoidHom.mem_ker.mp this)

noncomputable def stabilizer_is_standard_model
    (v : ℝ) (hv : v ≠ 0) :
    StandardModelGaugeGroup ≃* (vevStabilizer v hv) :=
  let hsurj := inclSM_to_stabilizer_surjective v hv
  let hker := inclSM_to_stabilizer_ker v hv
  (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (inclSM_to_stabilizer v hv) hsurj)

theorem massive_boson_count : (5 ^ 2 - 1) - (3 ^ 2 - 1 + (2 ^ 2 - 1) + 1) = 12 := by norm_num

example : (5 ^ 2 - 1) - (3 ^ 2 - 1 + (2 ^ 2 - 1) + 1) = 12 := by norm_num

def ElitzurTheoremHolds : Prop :=
  (∀ {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Group K] [Fintype K] [MulAction K Ω]
      (Sinv Ssrc O : Ω → ℝ) (J B M : ℝ),
      (∀ (k : K) (ω : Ω), Sinv (k • ω) = Sinv ω) →
      (∀ (k : K) (ω : Ω), |Ssrc (k • ω) - Ssrc ω| ≤ B) →
      (∀ ω, |O ω| ≤ M) →
      (∀ ω, ∑ k : K, O (k • ω) = 0) →
      |ElitzurInequality.gibbsExpect Sinv Ssrc J O| ≤ (Real.exp (|J| * B) - 1) * M) ∧
  (∀ (d : ℕ) {ε : ℝ}, 0 < ε →
      ∃ J₀ : ℝ, 0 < J₀ ∧
        ∀ (L : ℕ) [NeZero L], 2 ≤ L →
          ∀ Sinv : (LatticeRectangle.Edge d L → ℤˣ) → ℝ,
            ElitzurInequality.IsGaugeInvariant (ElitzurInequality.torusGraph d L) Sinv →
            ∀ (e : LatticeRectangle.Edge d L) (J : ℝ), |J| < J₀ →
              |ElitzurInequality.gibbsExpect Sinv ElitzurInequality.linkSource J
                (ElitzurInequality.linkSpin e)| < ε) ∧
  (∀ {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
      (G : ElitzurInequality.LinkGraph V E) (Sinv : (E → ℤˣ) → ℝ),
      ElitzurInequality.IsGaugeInvariant G Sinv →
      ∀ (e : E), G.src e ≠ G.tgt e →
        ElitzurInequality.gibbsExpect Sinv ElitzurInequality.linkSource 0
          (ElitzurInequality.linkSpin e) = 0)

theorem ElitzurTheoremHolds.placeholder : ElitzurTheoremHolds :=
  ⟨fun Sinv Ssrc O J B M hinv hsrc hO hcancel =>
      ElitzurInequality.elitzur_bound Sinv Ssrc O J B M hinv hsrc hO hcancel,
   fun d _ hε => ElitzurInequality.z2_torus_no_local_gauge_breaking d hε,
   fun G Sinv hinv e hloop =>
      ElitzurInequality.z2_link_expectation_zero_source G Sinv hinv e hloop⟩

theorem elitzur_theorem_statement : ElitzurTheoremHolds :=
  ElitzurTheoremHolds.placeholder

theorem elitzur_z2_twoLink_witness :
    ElitzurInequality.gibbsExpect (fun σ => -ElitzurInequality.wilsonLoop σ)
      ElitzurInequality.linkSource 0 (ElitzurInequality.linkSpin (0 : Fin 2)) = 0 :=
  ElitzurInequality.z2_link_expectation_zero_source ElitzurInequality.twoLinkGraph _
    (fun g σ => congrArg Neg.neg (ElitzurInequality.wilsonLoop_gaugeInvariant g σ)) 0 (by decide)

theorem elitzur_countercontrols_nonvacuous :
    (¬ ElitzurInequality.IsGaugeInvariant ElitzurInequality.twoLinkGraph
        ElitzurInequality.tiltedAction ∧
      0 < ElitzurInequality.gibbsExpect ElitzurInequality.tiltedAction
        ElitzurInequality.linkSource 0 (ElitzurInequality.linkSpin 0)) ∧
    (ElitzurInequality.IsGaugeInvariant ElitzurInequality.twoLinkGraph
        (fun σ => -ElitzurInequality.wilsonLoop σ) ∧
      0 < ElitzurInequality.gibbsExpect (fun σ => -ElitzurInequality.wilsonLoop σ)
        ElitzurInequality.linkSource 0 ElitzurInequality.wilsonLoop) ∧
    (∀ {J : ℝ}, 0 < J →
      0 < ElitzurInequality.gibbsExpect (fun _ : Fin 2 → ℤˣ => (0 : ℝ))
        ElitzurInequality.linkSource J (ElitzurInequality.linkSpin 0)) :=
  ⟨⟨ElitzurInequality.tiltedAction_not_gaugeInvariant, ElitzurInequality.tilted_expectation_pos⟩,
   ⟨fun g σ => congrArg Neg.neg (ElitzurInequality.wilsonLoop_gaugeInvariant g σ),
    ElitzurInequality.wilson_expectation_pos⟩,
   fun hJ => ElitzurInequality.control_source_polarizes hJ⟩

def FmsMechanismHolds : Prop :=
  (∀ {V E : Type} (G : ElitzurInequality.LinkGraph V E) (g : V → FmsMechanism.SU2)
      (U : E → FmsMechanism.SU2) (Φ : V → FmsMechanism.HiggsDoublet),
      (∀ x, FmsMechanism.fmsHiggsComposite (FmsMechanism.gaugeActHiggs g Φ) x =
        FmsMechanism.fmsHiggsComposite Φ x) ∧
      (∀ a e, FmsMechanism.fmsVectorComposite G a e (FmsMechanism.gaugeActLink G g U)
        (FmsMechanism.gaugeActHiggs g Φ) = FmsMechanism.fmsVectorComposite G a e U Φ)) ∧
  ((∀ {V : Type} (v : ℝ) (η : V → ℝ) (h : V → FmsMechanism.SU2) (x : V),
      FmsMechanism.fmsHiggsComposite (FmsMechanism.radialHiggs (fun y => v + η y) h) x =
        v ^ 2 + 2 * v * η x + η x ^ 2) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (η₁ η₂ : Ω → ℝ) (v : ℝ),
      MeasureTheory.MemLp η₁ 2 μ → MeasureTheory.MemLp η₂ 2 μ →
      MeasureTheory.MemLp (fun ω => η₁ ω ^ 2) 2 μ →
      MeasureTheory.MemLp (fun ω => η₂ ω ^ 2) 2 μ →
      ProbabilityTheory.covariance (fun ω => v ^ 2 + 2 * v * η₁ ω + η₁ ω ^ 2)
        (fun ω => v ^ 2 + 2 * v * η₂ ω + η₂ ω ^ 2) μ =
        4 * v ^ 2 * ProbabilityTheory.covariance η₁ η₂ μ +
        2 * v * (ProbabilityTheory.covariance η₁ (fun ω => η₂ ω ^ 2) μ +
          ProbabilityTheory.covariance (fun ω => η₁ ω ^ 2) η₂ μ) +
        ProbabilityTheory.covariance (fun ω => η₁ ω ^ 2) (fun ω => η₂ ω ^ 2) μ) ∧
    (∀ {V E : Type} (G : ElitzurInequality.LinkGraph V E) (a : Fin 3) (e : E)
      (U : E → FmsMechanism.SU2) (Φ : V → FmsMechanism.HiggsDoublet)
      (hsrc : 0 < FmsMechanism.higgsNormSq (Φ (G.src e)))
      (htgt : 0 < FmsMechanism.higgsNormSq (Φ (G.tgt e))),
      let Vlink := FmsMechanism.dressedLink G e U Φ hsrc htgt
      FmsMechanism.fmsVectorComposite G a e U Φ =
        Real.sqrt (FmsMechanism.higgsNormSq (Φ (G.src e))) *
          Real.sqrt (FmsMechanism.higgsNormSq (Φ (G.tgt e))) *
          (Matrix.trace (FmsMechanism.pauliMat a * Vlink.1)).im ∧
      (∑ b : Fin 3, FmsMechanism.su2VectorComp b Vlink ^ 2) / 2 ≤ 1 - (Vlink.1 0 0).re)) ∧
  (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (G : ElitzurInequality.LinkGraph V E) (S : FmsMechanism.GaugeHiggsConfig V E → ℝ),
      Continuous S → FmsMechanism.IsGaugeInvariantHiggsAction G S →
      ∀ (β v : ℝ), v ≠ 0 →
        (∀ (x₀ : V) (i : Fin 2),
          (∫ p, FmsMechanism.fixedLengthHiggs v p.2 x₀ i ∂FmsMechanism.fmsGibbs S β) = 0) ∧
        (∀ (a : Fin 3) (e : E),
          0 < ∫ p, FmsMechanism.fmsVectorComposite G a e p.1
            (FmsMechanism.fixedLengthHiggs v p.2) ^ 2 ∂FmsMechanism.fmsGibbs S β))

theorem FmsMechanismHolds.placeholder : FmsMechanismHolds :=
  ⟨fun G g U Φ =>
      ⟨fun x => FmsMechanism.fmsHiggsComposite_gauge_inv g Φ x,
       fun a e => FmsMechanism.fmsVectorComposite_gauge_inv G a e g U Φ⟩,
   ⟨fun v η h x => FmsMechanism.fmsHiggsComposite_radial_expansion v η h x,
    fun μ _ η₁ η₂ v h1 h2 hs1 hs2 =>
      FmsMechanism.fmsHiggsComposite_covariance_expansion μ η₁ η₂ v h1 h2 hs1 hs2,
    fun G a e U Φ hsrc htgt =>
      ⟨FmsMechanism.fmsVectorComposite_dressed_eq G a e U Φ hsrc htgt,
       FmsMechanism.su2_proca_mass_lower_bound _⟩⟩,
   fun G S hS hinv β v hv =>
      ⟨fun x₀ i => FmsMechanism.fms_elitzur_naive_vev_zero G S hS hinv β v x₀ i,
       fun a e => FmsMechanism.fms_composite_vector_sq_pos G S hS β hv a e⟩⟩

theorem fms_mechanism_statement : FmsMechanismHolds :=
  FmsMechanismHolds.placeholder

theorem fms_countercontrols_nonvacuous :
    (∃ (g : Fin 2 → FmsMechanism.SU2) (Φ : Fin 2 → FmsMechanism.HiggsDoublet),
      FmsMechanism.brokenVectorComposite ElitzurInequality.twoLinkGraph 0 (0 : Fin 2)
        (FmsMechanism.gaugeActHiggs g Φ) ≠
      FmsMechanism.brokenVectorComposite ElitzurInequality.twoLinkGraph 0 (0 : Fin 2) Φ) ∧
    (¬ FmsMechanism.IsGaugeInvariantHiggsAction ElitzurInequality.twoLinkGraph
        FmsMechanism.tiltedHiggsAction ∧
      0 < (∫ p, FmsMechanism.fixedLengthHiggs 1 p.2 0 0
        ∂FmsMechanism.fmsGibbs FmsMechanism.tiltedHiggsAction 1).re) ∧
    ((∫ p, FmsMechanism.fmsVectorComposite ElitzurInequality.twoLinkGraph 0 (0 : Fin 2) p.1
        (FmsMechanism.fixedLengthHiggs 0 p.2) ^ 2
        ∂FmsMechanism.fmsGibbs (FmsMechanism.twoLinkHoppingAction 1) 1) = 0) ∧
    (Continuous (FmsMechanism.twoLinkHoppingAction 1) ∧
      FmsMechanism.IsGaugeInvariantHiggsAction ElitzurInequality.twoLinkGraph
        (FmsMechanism.twoLinkHoppingAction 1) ∧
      FmsMechanism.twoLinkHoppingAction 1 (1, 1) ≠
        FmsMechanism.twoLinkHoppingAction 1 (fun _ => FmsMechanism.pauliSU2 0, 1)) :=
  ⟨FmsMechanism.brokenVectorComposite_not_gauge_inv,
   ⟨FmsMechanism.tiltedHiggsAction_not_gauge_inv, FmsMechanism.fms_tilted_naive_vev_re_pos⟩,
   FmsMechanism.fms_composite_vector_sq_zero_at_v_zero ElitzurInequality.twoLinkGraph
     (FmsMechanism.twoLinkHoppingAction 1) 1 0 0,
   ⟨FmsMechanism.continuous_twoLinkHoppingAction 1,
    FmsMechanism.twoLinkHoppingAction_gauge_inv 1,
    FmsMechanism.twoLinkHoppingAction_nonconst⟩⟩

example : (16 : ℕ) - 2 = 14 := by norm_num

end PhysProof

namespace PhysProof
assert_no_sorry gutBreakingVEV_hermitian
assert_no_sorry gutBreakingVEV_traceless
assert_no_sorry stabilizer_is_standard_model
assert_no_sorry inclSM_mem_stabilizer
assert_no_sorry stabilizer_le_inclSM_range
assert_no_sorry elitzur_theorem_statement
assert_no_sorry fms_mechanism_statement
assert_pure_kernel ElitzurTheoremHolds
assert_pure_kernel ElitzurTheoremHolds.placeholder
assert_pure_kernel elitzur_theorem_statement
assert_pure_kernel elitzur_z2_twoLink_witness
assert_pure_kernel elitzur_countercontrols_nonvacuous
assert_pure_kernel FmsMechanismHolds
assert_pure_kernel FmsMechanismHolds.placeholder
assert_pure_kernel fms_mechanism_statement
assert_pure_kernel fms_countercontrols_nonvacuous
end PhysProof
