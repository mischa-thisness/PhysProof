import PhysProof.Algebra.LieGroup.SpecialUnitaryAdjoint
import PhysProof.Physics.QFT.Axioms.SchwingerFamilyControls
import PhysProof.Physics.QFT.Constructive.YangMillsFields

/-! Yang-Mills Fields Controls — SU(2) has a lattice sequence; zero, copied, rescaled and scale-free fields and an empty basis each fail a clause. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace PhysProof.WilsonContinuum
open OSSchwartz SpecialUnitaryGroup SpecialUnitaryAdjoint SpecialUnitaryGroup.SU2
open SpecialUnitaryAdjoint.SU2Control (T₁_val T₂_val T₃_val)

def specialUnitaryEmbedding (n : ℕ) : UnitaryEmbedding (SpecialUnitaryGroup n) where
  dim := n
  hom :=
    { toFun := fun A => ⟨A.val, Matrix.mem_unitaryGroup_iff.mpr A.prop.1⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  continuous_hom := continuous_subtypeVal.subtype_mk _
  injective_hom := fun _ _ h =>
    Subtype.ext (congrArg (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.val) h)

section casimir

theorem hasDerivAt_exp_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X) i j) (X i j) 0 := by
  let _ := Matrix.linftyOpNormedAddCommGroup (α := ℂ) (m := Fin n) (n := Fin n)
  let _ := Matrix.linftyOpNormedRing (α := ℂ) (n := Fin n)
  let _ := Matrix.linftyOpNormedAlgebra (α := ℂ) (n := Fin n) (R := ℝ)
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X))
      (NormedSpace.exp ((0 : ℝ) • X) * X) 0 := hasDerivAt_exp_smul_const X 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℂ i j
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact L.hasFDerivAt.comp_hasDerivAt 0 h1

theorem mem_lieAlgebraSet_specialUnitary {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ lieAlgebraSet (specialUnitaryEmbedding 2) ↔ X.conjTranspose = -X ∧ X.trace = 0 := by
  constructor
  · intro hX
    have hU : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) *
        (NormedSpace.exp ((t : ℂ) • X)).conjTranspose = 1 ∧
          (NormedSpace.exp ((t : ℂ) • X)).det = 1 := fun t => by
      obtain ⟨g, hg⟩ := hX t
      have hg' : g.val = NormedSpace.exp ((t : ℂ) • X) := hg
      rw [← hg']
      exact g.prop
    have h0 : ∀ i j, NormedSpace.exp (((0 : ℝ) : ℂ) • X) i j =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by
      rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    have hd := hasDerivAt_exp_entry X
    have hskew : ∀ i j, X i j + star (X j i) = 0 := by
      intro i j
      have h1 : HasDerivAt (fun t : ℝ => ∑ k, NormedSpace.exp ((t : ℂ) • X) i k *
          star (NormedSpace.exp ((t : ℂ) • X) j k)) (∑ k, (X i k *
            star (NormedSpace.exp (((0 : ℝ) : ℂ) • X) j k) +
              NormedSpace.exp (((0 : ℝ) : ℂ) • X) i k * star (X j k))) 0 :=
        HasDerivAt.fun_sum fun k _ => (hd i k).fun_mul (hd j k).star
      have h2 : (fun t : ℝ => ∑ k, NormedSpace.exp ((t : ℂ) • X) i k *
          star (NormedSpace.exp ((t : ℂ) • X) j k)) =
            fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
        funext t
        exact congrFun (congrFun (hU t).1 i) j
      rw [h2] at h1
      have h3 := h1.unique (hasDerivAt_const (0 : ℝ) _)
      simp only [h0, Fin.sum_univ_two] at h3
      rw [← h3]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, add_comm]
    refine ⟨?_, ?_⟩
    · ext i j
      rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
      exact eq_neg_of_add_eq_zero_right (hskew i j)
    · have h1 := (((hd 0 0).fun_mul (hd 1 1)).fun_sub ((hd 0 1).fun_mul (hd 1 0)))
      have h2 : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) 0 0 *
          NormedSpace.exp ((t : ℂ) • X) 1 1 - NormedSpace.exp ((t : ℂ) • X) 0 1 *
            NormedSpace.exp ((t : ℂ) • X) 1 0) = fun _ => (1 : ℂ) := by
        funext t
        rw [← Matrix.det_fin_two]
        exact (hU t).2
      rw [h2] at h1
      have h3 := h1.unique (hasDerivAt_const (0 : ℝ) _)
      simp only [h0] at h3
      rw [Matrix.trace_fin_two]
      simpa [Matrix.one_apply] using h3
  · intro hX t
    exact ⟨expMap 2 (rsmul t ⟨X, hX⟩), rfl⟩

theorem exists_coordinates {X : Matrix (Fin 2) (Fin 2) ℂ} (h : X.conjTranspose = -X)
    (ht : X.trace = 0) : ∃ a b c : ℝ,
      X = (a : ℂ) • T₁.val + (b : ℂ) • T₂.val + (c : ℂ) • T₃.val := by
  have h01 : star (X 0 1) = -X 1 0 := congrFun (congrFun h 1) 0
  have h00 : star (X 0 0) = -X 0 0 := congrFun (congrFun h 0) 0
  rw [Matrix.trace_fin_two] at ht
  refine ⟨-2 * (X 0 1).im, -2 * (X 0 1).re, -2 * (X 0 0).im, ?_⟩
  have e00 : X 0 0 = ((X 0 0).im : ℂ) * Complex.I := by
    have hre := congrArg Complex.re h00
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    apply Complex.ext <;> simp
    linarith
  have e01 : X 0 1 = (X 0 1).re + ((X 0 1).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  have e10 : X 1 0 = -(X 0 1).re + ((X 0 1).im : ℂ) * Complex.I := by
    have h1 : X 1 0 = -star (X 0 1) := by rw [h01, neg_neg]
    rw [h1]
    apply Complex.ext <;> simp
  have e11 : X 1 1 = -(((X 0 0).im : ℂ) * Complex.I) := by
    rw [← e00]
    exact eq_neg_of_add_eq_zero_right ht
  ext i j
  fin_cases i <;> fin_cases j
  · refine e00.trans ?_
    simp [T₁_val, T₂_val, T₃_val]
    ring
  · refine e01.trans ?_
    simp [T₁_val, T₂_val, T₃_val, -Complex.re_add_im]
    ring
  · refine e10.trans ?_
    simp [T₁_val, T₂_val, T₃_val]
    ring
  · refine e11.trans ?_
    simp [T₁_val, T₂_val, T₃_val]
    ring

def su2Basis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![T₁.val, T₂.val, T₃.val]

theorem trace_su2Basis (a b : Fin 3) :
    Matrix.trace (su2Basis a * su2Basis b) = if a = b then -(1 / 2) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [su2Basis, T₁_val, T₂_val, T₃_val, Matrix.trace_fin_two] <;> ring_nf <;> simp <;> norm_num

theorem casimir_su2Basis (X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : X.conjTranspose = -X) (ht : X.trace = 0) :
    ∑ a, (su2Basis a * (su2Basis a * X - X * su2Basis a) -
      (su2Basis a * X - X * su2Basis a) * su2Basis a) = -(2 : ℂ) • X := by
  obtain ⟨a, b, c, rfl⟩ := exists_coordinates h ht
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Basis, Fin.sum_univ_three, T₁_val, T₂_val, T₃_val, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring_nf <;> simp only [hI, hI3] <;> ring

theorem isAdjointCasimir_su2 : IsAdjointCasimir (specialUnitaryEmbedding 2) 4 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hmem : ∀ a, (su2Basis a).conjTranspose = -su2Basis a ∧ (su2Basis a).trace = 0 := by
    intro a
    fin_cases a
    · exact T₁.prop
    · exact T₂.prop
    · exact T₃.prop
  change ∃ (m : ℕ) (E : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ a, E a ∈ lieAlgebraSet (specialUnitaryEmbedding 2)) ∧
    (∀ a b, -(Matrix.trace (E a * E b)).re = if a = b then 1 else 0) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X ∈ lieAlgebraSet (specialUnitaryEmbedding 2) →
      X = ∑ a, ((-(Matrix.trace (E a * X)).re : ℝ) : ℂ) • E a) ∧
    (∃ X : Matrix (Fin 2) (Fin 2) ℂ, X ∈ lieAlgebraSet (specialUnitaryEmbedding 2) ∧ X ≠ 0) ∧
    ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X ∈ lieAlgebraSet (specialUnitaryEmbedding 2) →
      ∑ a, (E a * (E a * X - X * E a) - (E a * X - X * E a) * E a) = -((4 : ℝ) : ℂ) • X
  refine ⟨3, fun a => ((Real.sqrt 2 : ℝ) : ℂ) • su2Basis a, fun a => ?_, fun a b => ?_,
    fun X hX => ?_, ⟨T₁.val, mem_lieAlgebraSet_specialUnitary.mpr T₁.prop, fun h => ?_⟩,
      fun X hX => ?_⟩
  · exact mem_lieAlgebraSet_specialUnitary.mpr (rsmul (Real.sqrt 2) ⟨su2Basis a, hmem a⟩).prop
  · rw [smul_mul_smul_comm, hs, Matrix.trace_smul, trace_su2Basis]
    split_ifs <;> norm_num
  · obtain ⟨h1, h2⟩ := mem_lieAlgebraSet_specialUnitary.mp hX
    obtain ⟨a, b, c, rfl⟩ := exists_coordinates h1 h2
    have hc : ∀ (k : Fin 3), -(Matrix.trace ((((Real.sqrt 2 : ℝ) : ℂ) • su2Basis k) *
        ((a : ℂ) • T₁.val + (b : ℂ) • T₂.val + (c : ℂ) • T₃.val))).re =
          Real.sqrt 2 * (![a, b, c] k / 2) := by
      intro k
      have e : (a : ℂ) • T₁.val + (b : ℂ) • T₂.val + (c : ℂ) • T₃.val =
          (a : ℂ) • su2Basis 0 + (b : ℂ) • su2Basis 1 + (c : ℂ) • su2Basis 2 := rfl
      rw [e]
      simp only [smul_mul_assoc, mul_add, mul_smul_comm, Matrix.trace_smul, Matrix.trace_add,
        trace_su2Basis, smul_eq_mul]
      fin_cases k <;> simp <;> ring
    simp only [hc, smul_smul, Fin.sum_univ_three]
    have hk : ∀ u : ℝ, ((Real.sqrt 2 * (u / 2) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = u := by
      intro u
      push_cast
      linear_combination ((u : ℂ) / 2) * hs
    rw [hk, hk, hk]
    rfl
  · have h1 := congrFun (congrFun h 0) 1
    simp [T₁_val] at h1
  · obtain ⟨h1, h2⟩ := mem_lieAlgebraSet_specialUnitary.mp hX
    have h3 := casimir_su2Basis X h1 h2
    have h4 : ∀ a, (((Real.sqrt 2 : ℝ) : ℂ) • su2Basis a) *
        ((((Real.sqrt 2 : ℝ) : ℂ) • su2Basis a) * X - X * (((Real.sqrt 2 : ℝ) : ℂ) • su2Basis a)) -
        ((((Real.sqrt 2 : ℝ) : ℂ) • su2Basis a) * X - X * (((Real.sqrt 2 : ℝ) : ℂ) • su2Basis a)) *
          (((Real.sqrt 2 : ℝ) : ℂ) • su2Basis a) =
        (2 : ℂ) • (su2Basis a * (su2Basis a * X - X * su2Basis a) -
          (su2Basis a * X - X * su2Basis a) * su2Basis a) := by
      intro a
      simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, hs]
    simp only [h4]
    rw [← Finset.smul_sum, h3, smul_smul]
    congr 1
    norm_num

theorem bareCoupling_su2 {β : ℝ} :
    bareCoupling (specialUnitaryEmbedding 2) 4 β = 11 / (6 * Real.pi ^ 2 * β) := by
  unfold bareCoupling
  change 11 * 4 * ((2 : ℕ) : ℝ) / (48 * Real.pi ^ 2 * β) = _
  rw [show 11 * 4 * ((2 : ℕ) : ℝ) = 8 * 11 by norm_num,
    show 48 * Real.pi ^ 2 * β = 8 * (6 * Real.pi ^ 2 * β) by ring]
  exact mul_div_mul_left _ _ (by norm_num)

theorem tendsto_twoLoopScale : Tendsto twoLoopScale (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (51 / 121) (1 / 2)
    (by norm_num)).comp tendsto_inv_nhdsGT_zero
  refine h.congr fun x => ?_
  change x⁻¹ ^ (51 / 121 : ℝ) * Real.exp (-(1 / 2) * x⁻¹) =
    Real.exp (-(1 / (2 * x))) * x ^ (-(51 / 121) : ℝ)
  have e : -(1 / 2 : ℝ) * x⁻¹ = -(1 / (2 * x)) := by
    rw [one_div, one_div, mul_inv, neg_mul]
  rw [e, Real.rpow_neg_eq_inv_rpow]
  exact mul_comm _ _

theorem nonempty_latticeSequence_su2 :
    Nonempty (LatticeSequence (specialUnitaryEmbedding 2)) := by
  let x : ℕ → ℝ := fun i => bareCoupling (specialUnitaryEmbedding 2) 4 ((i : ℝ) + 1)
  have hcoupling : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hx : ∀ i, 0 < x i := fun i => by
    change 0 < bareCoupling (specialUnitaryEmbedding 2) 4 ((i : ℝ) + 1)
    rw [bareCoupling_su2]
    positivity
  have hx0 : Tendsto x atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hx⟩
    have h := (Tendsto.const_mul_atTop (show (0 : ℝ) < 6 * Real.pi ^ 2 by positivity)
      hcoupling).const_div_atTop 11
    exact h.congr fun i => bareCoupling_su2.symm
  have hs : ∀ i, 0 < twoLoopScale (x i) := fun i =>
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hx i) _)
  exact ⟨{
    spacing := fun i => twoLoopScale (x i)
    spacing_pos := hs
    size := fun i => ⌈((i : ℝ) + 1) / twoLoopScale (x i)⌉₊
    size_pos := fun i => Nat.ceil_pos.mpr (div_pos (Nat.cast_add_one_pos i) (hs i))
    inverseCoupling := fun i => (i : ℝ) + 1
    spacing_tendsto := tendsto_twoLoopScale.comp hx0
    volume_tendsto := tendsto_atTop_mono
      (fun i => (div_le_iff₀' (hs i)).mp (Nat.le_ceil _)) hcoupling
    inverseCoupling_tendsto := hcoupling
    asymptotic_scaling := ⟨4, 1, isAdjointCasimir_su2, one_pos,
      tendsto_const_nhds.congr fun i => (div_self (hs i).ne').symm⟩ }⟩

end casimir

section zeroField

variable {ι : Type}

theorem not_connectedFourPointAt_of_eq_zero {S : Family ι} {i : ι}
    (h : ∀ (n : ℕ) (f : Test n), n ≠ 0 → S n (fun _ => i) f = 0) : ¬ ConnectedFourPointAt S i := by
  rintro ⟨f, g, p, -, -, -, -, hne⟩
  refine hne ?_
  simp only [h 4 _ (by norm_num), h 2 _ (by norm_num), mul_zero, add_zero]

theorem not_hasAsymptoticFreedomAt_of_scaling {S : Family ι} {i : ι}
    (h : ∀ (v : ℝ) (W : Spacetime → ℝ), ContinuousOn W {0}ᶜ →
      (∀ f : Test 1, HasCompactSupport f →
        S 1 (fun _ => i) f = v * OSSchwartz.integral 1 f) →
      (∀ f : Test 2, SeparatedSupport f →
        S 2 (fun _ => i) f = ∫ x, (W (point x 1 - point x 0) + v ^ 2) * f x) →
      ∃ c : ℝ, Tendsto (fun x => ‖x‖ ^ 8 * W x) (𝓝[≠] 0) (𝓝 c) ∧ 0 < c) :
    ¬ HasAsymptoticFreedomAt S i := by
  rintro ⟨v, C, W, -, hW, h1, h2, hlim⟩
  obtain ⟨c, hc, hpos⟩ := h v W hW h1 h2
  have hlog : Tendsto (fun x : Spacetime => Real.log ‖x‖ ^ 2) (𝓝[≠] 0) atTop := by
    have h3 : Tendsto (fun x : Spacetime => ‖x‖) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_norm_zero (E := Spacetime)).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x hx using norm_ne_zero_iff.mpr hx⟩
    have h4 := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp
      (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp h3))
    exact h4.congr fun x => sq_abs _
  have h4 : Tendsto (fun x : Spacetime => ‖x‖ ^ 8 * W x * Real.log ‖x‖ ^ 2) (𝓝[≠] 0) atTop :=
    hc.pos_mul_atTop hpos hlog
  have h5 : Tendsto (fun x : Spacetime => ‖x‖ ^ 8 * W x * Real.log ‖x‖ ^ 2) (𝓝[≠] 0) (𝓝 C) :=
    hlim.congr fun x => by ring
  exact not_tendsto_nhds_of_tendsto_atTop h4 C h5

end zeroField

section independence

variable {ι : Type}

theorem not_independentFields_of_factorizes {S : Family ι} {b : Finset ι} {β : ι} (hβ : β ∈ b)
    (h : ∀ (γ : ι) (f g : Test 1) (h : Test (1 + 1)), HasCompactSupport f → HasCompactSupport g →
      (∀ x ∈ tsupport f, 0 < time (point x 0)) → (∀ x ∈ tsupport g, 0 < time (point x 0)) →
        IsReflectedProduct f g h →
          S (1 + 1) (Fin.append (fun _ : Fin 1 => γ) (fun _ : Fin 1 => β)) h =
            S 1 (fun _ => γ) (timeReflect f) * S 1 (fun _ => β) g) :
    ¬ IndependentFields S b := by
  classical
  intro hS
  obtain ⟨γ, f, g, p, hf, hg, hf0, hg0, hp, hne⟩ :=
    hS (fun α => if α = β then 1 else 0) ⟨β, hβ, by simp⟩
  refine hne (Finset.sum_eq_zero fun α _ => ?_)
  by_cases hα : α = β
  · subst hα
    rw [h γ f g p hf hg hf0 hg0 hp, sub_self, mul_zero]
  · simp only [hα, ite_false, zero_mul]

theorem not_independentFields_of_copy {S : Family ι} {b : Finset ι} {β β' : ι} (hβ : β ∈ b)
    (hβ' : β' ∈ b) (hne : β ≠ β')
    (h2 : ∀ (γ : ι) (h : Test (1 + 1)),
      S (1 + 1) (Fin.append (fun _ : Fin 1 => γ) (fun _ : Fin 1 => β)) h =
        S (1 + 1) (Fin.append (fun _ : Fin 1 => γ) (fun _ : Fin 1 => β')) h)
    (h1 : ∀ f : Test 1, S 1 (fun _ => β) f = S 1 (fun _ => β') f) :
    ¬ IndependentFields S b := by
  classical
  intro hS
  obtain ⟨γ, f, g, p, -, -, -, -, -, hsum⟩ :=
    hS (fun α => (if α = β then 1 else 0) - if α = β' then 1 else 0) ⟨β, hβ, by simp [hne]⟩
  refine hsum ?_
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', hβ,
    hβ', ite_true]
  rw [h2, h1]
  ring

theorem independentFields_singleton {S : Family ι} {i : ι} (h : ConnectedTwoPointAt S i) :
    IndependentFields S {i} := by
  rintro c ⟨β, hβ, hc⟩
  obtain rfl := Finset.mem_singleton.mp hβ
  obtain ⟨f, p, hf, hf0, hp, hne⟩ := h
  have hword : Fin.append (fun _ : Fin 1 => β) (fun _ : Fin 1 => β) = fun _ => β := by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine ⟨β, f, f, p, hf, hf, hf0, hf0, hp, ?_⟩
  rw [Finset.sum_singleton, hword]
  exact mul_ne_zero hc (sub_ne_zero.mpr hne)

end independence

section rescaled

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {ρ : UnitaryEmbedding G}

theorem expectation_const_mul (D : LatticeSequence ρ) (i : ℕ) (c : ℝ)
    (A : (LatticeRectangle.Edge 4 (D.size i) → G) → ℝ) :
    D.expectation i (fun U => c * A U) = c * D.expectation i A := by
  unfold LatticeSequence.expectation wilsonExpectation
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem correlation_const_mul (D : LatticeSequence ρ) (i : ℕ) {n : ℕ} (w : Fin n → ℝ)
    (O : Fin n → Window G → ℝ) (f : Test n) :
    D.correlation i (fun k V => w k * O k V) f = (∏ k, w k) * D.correlation i O f := by
  unfold LatticeSequence.correlation
  simp only [Finset.prod_mul_distrib, expectation_const_mul]
  refine Eq.trans (congrArg _ ?_) (mul_left_comm _ _ _)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem separatedSupport_reflectedProduct {f g : Test 1} {h : Test (1 + 1)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hf0 : ∀ x ∈ tsupport f, 0 < time (point x 0)) (hg0 : ∀ x ∈ tsupport g, 0 < time (point x 0))
    (hh : IsReflectedProduct f g h) : SeparatedSupport h := by
  refine ⟨hasCompactSupport_reflectedProduct hf hg hh, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := tsupport_reflectedProduct_subset hh hx
  have t1 := hf0 _ h1
  have t2 := hg0 _ h2
  rw [time_point_timeReflectConfig, point_firstPoints] at t1
  rw [point_lastPoints] at t2
  have key : point x (Fin.castAdd 1 0) ≠ point x (Fin.natAdd 1 0) := fun he => by
    rw [he] at t1
    linarith
  intro j k hjk
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact key
  · exact key.symm
  · exact absurd rfl hjk

theorem not_independentFields_of_rescaled {ι' : Type} [DecidableEq ι'] (D : LatticeSequence ρ)
    {O : ℕ → ι' → Window G → ℝ} {S S' : Family ι'} {b : Finset ι'} {β : ι'} (hβ : β ∈ b)
    (hS : ∀ (n : ℕ) (α : Fin n → ι') (f : Test n), SeparatedSupport f →
      Tendsto (fun i => D.correlation i (fun k => O i (α k)) f) atTop (𝓝 (S n α f)))
    (hS' : ∀ (n : ℕ) (α : Fin n → ι') (f : Test n), SeparatedSupport f →
      Tendsto (fun i => D.correlation i
        (fun k V => (if α k = β then D.spacing i else 1) * O i (α k) V) f) atTop (𝓝 (S' n α f))) :
    ¬ IndependentFields S' b := by
  have hzero : ∀ (n : ℕ) (α : Fin n → ι') (k : Fin n) (f : Test n), α k = β →
      SeparatedSupport f → S' n α f = 0 := by
    intro n α k f hk hf
    have hw : Tendsto (fun i => ∏ l, if α l = β then D.spacing i else 1) atTop
        (𝓝 (∏ l, if α l = β then (0 : ℝ) else 1)) := by
      refine tendsto_finsetProd _ fun l _ => ?_
      by_cases hl : α l = β
      · simpa only [hl, ite_true] using D.spacing_tendsto
      · simpa only [hl, ite_false] using tendsto_const_nhds
    have h0 : (∏ l, if α l = β then (0 : ℝ) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, ite_eq_left rfl])
    have h1 := hw.mul (hS n α f hf)
    rw [h0, zero_mul] at h1
    exact tendsto_nhds_unique
      ((hS' n α f hf).congr fun i => correlation_const_mul D i _ _ f) h1
  refine not_independentFields_of_factorizes hβ fun γ f g h hf hg hf0 hg0 hh => ?_
  have hg1 : SeparatedSupport g :=
    ⟨hg, fun x _ j k hjk => absurd (Subsingleton.elim j k) hjk⟩
  rw [hzero (1 + 1) _ (Fin.natAdd 1 0) h (by rw [Fin.append_right])
      (separatedSupport_reflectedProduct hf hg hf0 hg0 hh),
    hzero 1 (fun _ => β) 0 g rfl hg1, mul_zero]

end rescaled

section emptyBasis

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {ρ : UnitaryEmbedding G}

theorem integrable_wilsonWeight {L : ℕ} [NeZero L] (ρ : UnitaryEmbedding G) (β : ℝ)
    {A : (LatticeRectangle.Edge 4 L → G) → ℝ} (hA : Continuous A) :
    Integrable (fun U => A U * Real.exp (-β * wilsonAction ρ U)) (haarLinks G L) := by
  haveI : IsProbabilityMeasure (haarLinks G L) := haarLinks_isProbabilityMeasure
  exact (hA.mul (Real.continuous_exp.comp (continuous_const.mul
    (continuous_wilsonAction ρ)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem expectation_add (D : LatticeSequence ρ) (i : ℕ)
    {A B : (LatticeRectangle.Edge 4 (D.size i) → G) → ℝ} (hA : Continuous A) (hB : Continuous B) :
    D.expectation i (fun U => A U + B U) = D.expectation i A + D.expectation i B := by
  haveI : NeZero (D.size i) := ⟨(D.size_pos i).ne'⟩
  unfold LatticeSequence.expectation wilsonExpectation
  simp only [add_mul]
  rw [integral_add (integrable_wilsonWeight ρ _ hA) (integrable_wilsonWeight ρ _ hB), add_div]

theorem expectation_one (D : LatticeSequence ρ) (i : ℕ) : D.expectation i (fun _ => 1) = 1 := by
  haveI : NeZero (D.size i) := ⟨(D.size_pos i).ne'⟩
  exact wilsonExpectation_one ρ _

theorem correlation_linear (D : LatticeSequence ρ) (i : ℕ) {n : ℕ}
    {A B C : Fin n → Window G → ℝ} (z κ : ℝ) (hB : ∀ k, Continuous (B k))
    (hC : ∀ k, Continuous (C k))
    (h : ∀ V : Fin n → Window G, ∏ k, A k (V k) = z * ∏ k, B k (V k) + κ * ∏ k, C k (V k))
    (f : Test n) :
    D.correlation i A f = z * D.correlation i B f + κ * D.correlation i C f := by
  have hw : ∀ x : LatticeRectangle.Site 4 (D.size i), Continuous
      fun U : LatticeRectangle.Edge 4 (D.size i) → G => windowAt U x := fun x =>
    continuous_pi fun _ => continuous_apply _
  have hE : ∀ x : Fin n → LatticeRectangle.Site 4 (D.size i),
      D.expectation i (fun U => ∏ k, A k (windowAt U (x k))) =
        z * D.expectation i (fun U => ∏ k, B k (windowAt U (x k))) +
          κ * D.expectation i (fun U => ∏ k, C k (windowAt U (x k))) := fun x => by
    have hc : ∀ (a : ℝ) {F : Fin n → Window G → ℝ}, (∀ k, Continuous (F k)) → Continuous
        fun U : LatticeRectangle.Edge 4 (D.size i) → G => a * ∏ k, F k (windowAt U (x k)) :=
      fun a F hF => continuous_const.mul (continuous_finsetProd Finset.univ fun k _ =>
        show Continuous fun U => F k (windowAt U (x k)) from (hF k).comp (hw (x k)))
    rw [← expectation_const_mul, ← expectation_const_mul]
    refine Eq.trans ?_ (expectation_add D i (hc z hB) (hc κ hC))
    exact congrArg _ (funext fun U => h fun k => windowAt U (x k))
  unfold LatticeSequence.correlation
  simp only [hE]
  rw [mul_left_comm z, mul_left_comm κ, ← mul_add]
  refine congrArg _ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem firstPoints_assemble_append {j k : ℕ} (p : Fin j → Spacetime) (q : Fin k → Spacetime) :
    firstPoints (assemble (Fin.append p q)) = assemble p := by
  apply (WithLp.equiv 2 (Fin (4 * j) → ℝ)).injective
  funext l
  rw [firstPoints_coord, assemble_coord, assemble_coord]
  have hl : (l : ℕ) / 4 < j := by omega
  have e : Fin.append p q ⟨(l : ℕ) / 4, by omega⟩ = p ⟨(l : ℕ) / 4, hl⟩ :=
    Fin.append_left p q ⟨(l : ℕ) / 4, hl⟩
  exact congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) e) _

theorem lastPoints_assemble_append {j k : ℕ} (p : Fin j → Spacetime) (q : Fin k → Spacetime) :
    lastPoints (assemble (Fin.append p q)) = assemble q := by
  apply (WithLp.equiv 2 (Fin (4 * k) → ℝ)).injective
  funext l
  rw [lastPoints_coord, assemble_coord, assemble_coord]
  have hl : (l : ℕ) / 4 < k := by omega
  have hi : (⟨(4 * j + (l : ℕ)) / 4, by omega⟩ : Fin (j + k)) = Fin.natAdd j ⟨(l : ℕ) / 4, hl⟩ :=
    Fin.ext (show (4 * j + (l : ℕ)) / 4 = j + (l : ℕ) / 4 by omega)
  have hm : (⟨(4 * j + (l : ℕ)) % 4, by omega⟩ : Fin 4) = ⟨(l : ℕ) % 4, by omega⟩ :=
    Fin.ext (show (4 * j + (l : ℕ)) % 4 = (l : ℕ) % 4 by omega)
  change WithLp.equiv 2 (Fin 4 → ℝ) (Fin.append p q ⟨(4 * j + (l : ℕ)) / 4, by omega⟩)
    ⟨(4 * j + (l : ℕ)) % 4, by omega⟩ = _
  rw [hi, hm, Fin.append_right]

theorem correlation_one_append (D : LatticeSequence ρ) (i : ℕ) {f g : Test 1} {h : Test (1 + 1)}
    (hh : IsReflectedProduct f g h) (Q : Window G → ℝ) :
    D.correlation i (Fin.append (fun _ : Fin 1 => fun _ => 1) (fun _ : Fin 1 => Q)) h =
      D.correlation i (fun _ : Fin 1 => fun _ => 1) (timeReflect f) *
        D.correlation i (fun _ : Fin 1 => Q) g := by
  have : NeZero (D.size i) := ⟨(D.size_pos i).ne'⟩
  have hpos : ∀ x y : Fin 1 → LatticeRectangle.Site 4 (D.size i),
      (fun k => latticePosition (D.spacing i) (Fin.append x y k)) =
        Fin.append (fun k => latticePosition (D.spacing i) (x k))
          (fun k => latticePosition (D.spacing i) (y k)) := fun x y => by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  unfold LatticeSequence.correlation
  rw [← Equiv.sum_comp (Fin.appendEquiv 1 1), Fintype.sum_prod_type, mul_mul_mul_comm,
    Finset.sum_mul_sum, ← pow_add]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  change h (assemble fun k => latticePosition (D.spacing i) (Fin.append x y k)) *
    D.expectation i (fun U => ∏ k, Fin.append (fun _ : Fin 1 => fun _ => 1) (fun _ : Fin 1 => Q) k
      (windowAt U (Fin.append x y k))) = _
  rw [hpos, hh, firstPoints_assemble_append, lastPoints_assemble_append, timeReflect_apply]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul,
    expectation_one, mul_one]
  ring

theorem not_connectedTwoPointAt_of_remainder {ι' : Type} (D : LatticeSequence ρ) {d : ℕ}
    {O : ℕ → ι' → Window G → ℝ} {S : Family ι'} {s : ι'} {P : Window G → ℝ} (hP : Continuous P)
    (hS : ∀ (n : ℕ) (α : Fin n → ι') (f : Test n), SeparatedSupport f →
      Tendsto (fun i => D.correlation i (fun k => O i (α k)) f) atTop (𝓝 (S n α f)))
    {z v w : ℕ → ℝ} {y : ℕ → ι' → ℝ} {K : ℝ} (hO : ∀ i V, O i s V = z i * (P V - v i))
    (hz : ∀ i, |z i| ≤ K * (D.spacing i ^ d)⁻¹)
    (hR : ∀ (n : ℕ) (α : Fin n → ι') (f : Test (1 + n)), SeparatedSupport f →
      Tendsto (fun i => (D.spacing i ^ d)⁻¹ * D.correlation i
        (Fin.append (fun _ => remainder (O i) ∅ (y i) (w i) P) fun k => O i (α k)) f)
          atTop (𝓝 0)) : ¬ ConnectedTwoPointAt S s := by
  rintro ⟨f, h, hf, hf0, hh, hne⟩
  let κ : ℕ → ℝ := fun i => z i * (w i - v i)
  have hOs : ∀ i V, O i s V = z i * remainder (O i) ∅ (y i) (w i) P V + κ i := fun i V => by
    change O i s V = z i * (P V - w i - ∑ β ∈ (∅ : Finset ι'), y i β * O i β V) +
      z i * (w i - v i)
    rw [hO, Finset.sum_empty]
    ring
  have hRc : ∀ i, Continuous (remainder (O i) ∅ (y i) (w i) P) := fun i => by
    unfold remainder
    simp only [Finset.sum_empty, sub_zero]
    exact hP.sub continuous_const
  have hOc : ∀ i, Continuous (O i s) := fun i => by
    rw [show O i s = fun V => z i * (P V - v i) from funext (hO i)]
    exact continuous_const.mul (hP.sub continuous_const)
  have hbound : ∀ c : ℕ → ℝ, Tendsto (fun i => (D.spacing i ^ d)⁻¹ * c i) atTop (𝓝 0) →
      Tendsto (fun i => z i * c i) atTop (𝓝 0) := fun c hc => by
    have h1 := hc.norm.const_mul K
    rw [norm_zero, mul_zero] at h1
    refine squeeze_zero_norm (fun i => ?_) h1
    have h2 : 0 ≤ (D.spacing i ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg (D.spacing_pos i).le d)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)
  have hsf : SeparatedSupport f :=
    ⟨hf, fun x _ j k hjk => absurd (Subsingleton.elim j k) hjk⟩
  have hsr : SeparatedSupport (timeReflect f) :=
    ⟨hf.comp_homeomorph (timeReflectCLE 1).toHomeomorph,
      fun x _ j k hjk => absurd (Subsingleton.elim j k) hjk⟩
  have hsh : SeparatedSupport h := separatedSupport_reflectedProduct hf hf hf0 hf0 hh
  have hword : ∀ i, Fin.append (fun _ : Fin 1 => remainder (O i) ∅ (y i) (w i) P)
      (fun k : Fin 0 => O i (Fin.elim0 k)) = fun _ => remainder (O i) ∅ (y i) (w i) P := fun i => by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => l.elim0) k
    rw [Fin.append_left]
  have h1 : Tendsto (fun i => κ i * D.correlation i (fun _ : Fin 1 => fun _ => 1) (timeReflect f))
      atTop (𝓝 (S 1 (fun _ => s) (timeReflect f))) := by
    have h2 := (hS 1 (fun _ => s) (timeReflect f) hsr).sub
      (hbound _ (hR 0 (fun k => k.elim0) (timeReflect f) hsr))
    rw [sub_zero] at h2
    refine h2.congr fun i => ?_
    rw [hword i, sub_eq_iff_eq_add']
    refine correlation_linear D i (z i) (κ i) (fun _ => hRc i) (fun _ => continuous_const)
      (fun V => ?_) (timeReflect f)
    simp only [Fin.prod_univ_one, mul_one]
    exact hOs i (V 0)
  have h3 : Tendsto (fun i => κ i * D.correlation i
      (Fin.append (fun _ : Fin 1 => fun _ => 1) (fun _ : Fin 1 => O i s)) h)
        atTop (𝓝 (S (1 + 1) (fun _ => s) h)) := by
    have h2 := (hS (1 + 1) (fun _ => s) h hsh).sub (hbound _ (hR 1 (fun _ => s) h hsh))
    rw [sub_zero] at h2
    refine h2.congr fun i => ?_
    rw [sub_eq_iff_eq_add']
    have hc : ∀ F : Window G → ℝ, Continuous F → ∀ k : Fin (1 + 1),
        Continuous (Fin.append (fun _ : Fin 1 => F) (fun _ : Fin 1 => O i s) k) := fun F hF k => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · rw [Fin.append_left]
        exact hF
      · rw [Fin.append_right]
        exact hOc i
    refine correlation_linear D i (z i) (κ i) (hc _ (hRc i)) (hc _ continuous_const)
      (fun V => ?_) h
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_one]
    rw [hOs i (V (Fin.castAdd 1 0))]
    ring
  refine hne (tendsto_nhds_unique h3 ((h1.mul (hS 1 (fun _ => s) f hsf)).congr fun i => ?_))
  rw [correlation_one_append D i hh, mul_assoc]

theorem not_isFieldFamily_of_empty_basis {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {D : LatticeSequence ρ} {d r : ℕ} {Δ K : ℝ} {T : TensorType ι'} {S : Family ι'}
    {O : ℕ → ι' → Window G → ℝ} {s : ι'} {θ : Fin 4 → Fin 4 → ι'} {P : Window G → ℝ}
    (hP : IsLocalObservable r P) (hmem : P ∈ linkPolynomials ρ) {z v : ℕ → ℝ}
    (hO : ∀ i V, O i s V = z i * (P V - v i)) (hz : ∀ i, |z i| ≤ K * (D.spacing i ^ d)⁻¹) :
    ¬ IsFieldFamily D d Δ T S O ∅ s θ := by
  intro h
  obtain ⟨y, w, hR, -⟩ := h.complete
  exact not_connectedTwoPointAt_of_remainder D hP.continuous h.tendsto hO hz (hR r P hP hmem)
    h.action_twoPoint

end emptyBasis

end PhysProof.WilsonContinuum

assert_pure_kernel PhysProof.WilsonContinuum.isAdjointCasimir_su2
assert_pure_kernel PhysProof.WilsonContinuum.bareCoupling_su2
assert_pure_kernel PhysProof.WilsonContinuum.nonempty_latticeSequence_su2
assert_pure_kernel PhysProof.WilsonContinuum.not_connectedFourPointAt_of_eq_zero
assert_pure_kernel PhysProof.WilsonContinuum.not_hasAsymptoticFreedomAt_of_scaling
assert_pure_kernel PhysProof.WilsonContinuum.not_independentFields_of_copy
assert_pure_kernel PhysProof.WilsonContinuum.independentFields_singleton
assert_pure_kernel PhysProof.WilsonContinuum.not_independentFields_of_rescaled
assert_pure_kernel PhysProof.WilsonContinuum.not_isFieldFamily_of_empty_basis
