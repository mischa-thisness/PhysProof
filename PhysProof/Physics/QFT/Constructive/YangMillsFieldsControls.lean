import PhysProof.Algebra.LieGroup.SpecialUnitaryAdjoint
import PhysProof.Physics.QFT.Axioms.SchwingerFamilyControls
import PhysProof.Physics.QFT.Constructive.YangMillsFields

/-! Yang-Mills Fields Controls — SU(2) has a lattice sequence; zero, copied, rescaled and scale-free fields each fail a clause. -/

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

end PhysProof.WilsonContinuum

assert_pure_kernel PhysProof.WilsonContinuum.isAdjointCasimir_su2
assert_pure_kernel PhysProof.WilsonContinuum.bareCoupling_su2
assert_pure_kernel PhysProof.WilsonContinuum.nonempty_latticeSequence_su2
assert_pure_kernel PhysProof.WilsonContinuum.not_connectedFourPointAt_of_eq_zero
assert_pure_kernel PhysProof.WilsonContinuum.not_hasAsymptoticFreedomAt_of_scaling
assert_pure_kernel PhysProof.WilsonContinuum.not_independentFields_of_copy
assert_pure_kernel PhysProof.WilsonContinuum.independentFields_singleton
assert_pure_kernel PhysProof.WilsonContinuum.not_independentFields_of_rescaled
