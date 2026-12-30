import PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Relative Entropy Continuity — Strong convergence of relative modular calculus and lower semicontinuity of Araki relative entropy for norm-convergent cyclic-separating vectors of one algebra; full continuity is not proved. -/

namespace PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity

open Filter Set Topology
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open scoped BigOperators Matrix ComplexConjugate ComplexOrder RealInnerProductSpace

noncomputable section

universe u

section ContinuityStatements

set_option backward.isDefEq.respectTransparency false

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def graphProjection (S : RelativeCyclicSeparatingData H) :
    HilbertPair H →L[ℝ] HilbertPair H :=
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  S.graph.starProjection

theorem graphProjection_apply_pair (S : RelativeCyclicSeparatingData H) (x y : H) :
    graphProjection S (HilbertPair.pair x y) =
      HilbertPair.pair (S.blockA x + S.blockB y) (S.blockC x + S.blockD y) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  exact S.projection_pair x y

theorem relative_graph_orth_iff_mem_commutant_closure
    (S : RelativeCyclicSeparatingData H) (u v : H) :
    (∀ p ∈ S.graph,
      (inner ℂ (WithLp.fstL 2 ℂ H H p) u + inner ℂ (WithLp.sndL 2 ℂ H H p) v).re = 0) ↔
    HilbertPair.pair u v ∈ closure {p : HilbertPair H |
      ∃ b : H →L[ℂ] H, b ∈ S.M.commutant ∧
        p = HilbertPair.pair (b S.phi) (-((star b) S.psi))} := by
  sorry

theorem graphProjection_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (p : HilbertPair H) :
    Tendsto (fun i => graphProjection (S i) p) l (𝓝 (graphProjection S₀ p)) := by
  sorry

theorem relative_blockA_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (x : H) :
    Tendsto (fun i => (S i).blockA x) l (𝓝 (S₀.blockA x)) := by
  sorry

theorem relative_A_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (x : H) :
    Tendsto (fun i => (S i).A x) l (𝓝 (S₀.A x)) := by
  sorry

theorem relative_intervalCalculus_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (g : C(UnitInterval, ℂ)) (x : H) :
    Tendsto (fun i => (S i).intervalCalculus g x) l (𝓝 (S₀.intervalCalculus g x)) := by
  sorry

theorem relative_modular_calculus_strong_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ) (x : H) :
    Tendsto (fun i => (S i).D.calculus F x) l (𝓝 (S₀.D.calculus F x)) := by
  sorry

theorem relative_modular_calculus_apply_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ)
    {x : ι → H} {x₀ : H} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => (S i).D.calculus F (x i)) l (𝓝 (S₀.D.calculus F x₀)) := by
  sorry

theorem relative_modular_calculus_inner_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun i => inner ℂ (S i).psi ((S i).D.calculus F (S i).psi))
      l (𝓝 (inner ℂ S₀.psi (S₀.D.calculus F S₀.psi))) := by
  sorry

theorem arakiApprox_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (M : ℕ) :
    Tendsto (fun i => arakiApprox (S i) M) l (𝓝 (arakiApprox S₀ M)) := by
  sorry

theorem arakiRelativeEntropy_le_liminf
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi)) :
    arakiRelativeEntropy S₀ ≤ Filter.liminf (fun i => arakiRelativeEntropy (S i)) l := by
  sorry

theorem relative_modular_calculus_inner_tendsto_seq
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun n => inner ℂ (S n).psi ((S n).D.calculus F (S n).psi))
      atTop (𝓝 (inner ℂ S₀.psi (S₀.D.calculus F S₀.psi))) := by
  sorry

theorem arakiApprox_tendsto_seq
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi))
    (M : ℕ) :
    Tendsto (fun n => arakiApprox (S n) M) atTop (𝓝 (arakiApprox S₀ M)) := by
  sorry

theorem arakiRelativeEntropy_le_liminf_seq
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi)) :
    arakiRelativeEntropy S₀ ≤ Filter.liminf (fun n => arakiRelativeEntropy (S n)) atTop := by
  sorry

end ContinuityStatements

section ConcreteWitnesses

private def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), (1 : ℂ); (1 : ℂ), (-1 : ℂ)]

private theorem hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardMat]

private theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    try rw [hs] <;>
    norm_num

private def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨hadamardMat, by
    rw [Matrix.mem_unitaryGroup_iff']
    change hadamardMatᴴ * hadamardMat = 1
    rw [hadamardMat_conjTranspose, hadamardMat_mul_self]⟩

private def diagPairHerm (p : ℝ) : HermitianMat (Fin 2) ℂ :=
  HermitianMat.diagonal ℂ ![p, 1 - p]

private theorem diagPairHerm_posDef {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (diagPairHerm p).mat.PosDef := by
  rw [diagPairHerm, HermitianMat.diagonal_mat, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact Complex.zero_lt_real.mpr hp0
  · exact Complex.zero_lt_real.mpr (sub_pos.mpr hp1)

private def qubitDiagOf (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : MState (Fin 2) where
  M := diagPairHerm p
  nonneg := HermitianMat.zero_le_iff.mpr (diagPairHerm_posDef hp0 hp1).posSemidef
  tr := by
    simp [diagPairHerm, HermitianMat.trace, HermitianMat.diagonal_mat, Matrix.trace,
      Fin.sum_univ_two]

private def qubitOffDiagOf (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : MState (Fin 2) where
  M := (diagPairHerm q).conj hadamardUnitary.val
  nonneg := HermitianMat.zero_le_iff.mpr
    (HermitianMat.conj_posDef (diagPairHerm_posDef hq0 hq1)
      (Unitary.isUnit_coe (U := hadamardUnitary))).posSemidef
  tr := by
    rw [HermitianMat.trace, HermitianMat.conj_apply_mat, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc]
    have hu : hadamardUnitary.valᴴ * hadamardUnitary.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hadamardUnitary.property)
    rw [hu, Matrix.one_mul]
    simp [diagPairHerm, HermitianMat.diagonal_mat, Matrix.trace, Fin.sum_univ_two]

private theorem qubitOffDiagOf_posDef {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (qubitOffDiagOf q hq0 hq1).M.mat.PosDef :=
  HermitianMat.conj_posDef (diagPairHerm_posDef hq0 hq1)
    (Unitary.isUnit_coe (U := hadamardUnitary))

private def diagSeqParam (n : ℕ) : ℝ := 1 / 4 + 1 / (8 * ((n : ℝ) + 1))

private def offDiagSeqParam (n : ℕ) : ℝ := 3 / 4 + 1 / (8 * ((n : ℝ) + 1))

private theorem diagSeqParam_pos (n : ℕ) : 0 < diagSeqParam n := by
  unfold diagSeqParam; positivity

private theorem diagSeqParam_lt_one (n : ℕ) : diagSeqParam n < 1 := by
  unfold diagSeqParam
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private theorem offDiagSeqParam_pos (n : ℕ) : 0 < offDiagSeqParam n := by
  unfold offDiagSeqParam; positivity

private theorem offDiagSeqParam_lt_one (n : ℕ) : offDiagSeqParam n < 1 := by
  unfold offDiagSeqParam
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private theorem diagSeqParam_tendsto :
    Tendsto diagSeqParam atTop (𝓝 (1 / 4 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (8 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((1 / 8 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h0' : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using ht
    exact h0'.congr (fun n => by ring)
  have h1 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) + 1 / (8 * ((n : ℝ) + 1))) atTop
      (𝓝 ((1 / 4 : ℝ) + 0)) := tendsto_const_nhds.add h0
  simpa only [add_zero] using h1

private theorem offDiagSeqParam_tendsto :
    Tendsto offDiagSeqParam atTop (𝓝 (3 / 4 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (8 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((1 / 8 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h0' : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using ht
    exact h0'.congr (fun n => by ring)
  have h1 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) + 1 / (8 * ((n : ℝ) + 1))) atTop
      (𝓝 ((3 / 4 : ℝ) + 0)) := tendsto_const_nhds.add h0
  simpa only [add_zero] using h1

def qubitPerturbedDiag (n : ℕ) : MState (Fin 2) :=
  qubitDiagOf (diagSeqParam n) (diagSeqParam_pos n) (diagSeqParam_lt_one n)

def qubitPerturbedOffDiag (n : ℕ) : MState (Fin 2) :=
  qubitOffDiagOf (offDiagSeqParam n) (offDiagSeqParam_pos n) (offDiagSeqParam_lt_one n)

private def qubitDiagLimit : MState (Fin 2) :=
  qubitDiagOf (1 / 4) (by norm_num) (by norm_num)

private def qubitOffDiagLimit : MState (Fin 2) :=
  qubitOffDiagOf (3 / 4) (by norm_num) (by norm_num)

private theorem qubitOffDiagLimit_mat :
    qubitOffDiagLimit.M.mat = !![(1 / 2 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 / 2 : ℂ)] := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change hadamardMat * (diagPairHerm (3 / 4)).mat * hadamardMatᴴ = _
  rw [hadamardMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagPairHerm, hadamardMat, HermitianMat.diagonal_mat, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;>
    try rw [hs] <;>
    norm_num

def qubitPsiSeqData (n : ℕ) : RelativeCyclicSeparatingData (HS (Fin 2)) :=
  finiteRelativeData (qubitPerturbedDiag n) qubitOffDiagLimit
    (diagPairHerm_posDef (diagSeqParam_pos n) (diagSeqParam_lt_one n))
    (qubitOffDiagOf_posDef (by norm_num) (by norm_num))

def qubitJointSeqData (n : ℕ) : RelativeCyclicSeparatingData (HS (Fin 2)) :=
  finiteRelativeData (qubitPerturbedDiag n) (qubitPerturbedOffDiag n)
    (diagPairHerm_posDef (diagSeqParam_pos n) (diagSeqParam_lt_one n))
    (qubitOffDiagOf_posDef (offDiagSeqParam_pos n) (offDiagSeqParam_lt_one n))

def qubitLimitData : RelativeCyclicSeparatingData (HS (Fin 2)) :=
  finiteRelativeData qubitDiagLimit qubitOffDiagLimit
    (diagPairHerm_posDef (by norm_num) (by norm_num))
    (qubitOffDiagOf_posDef (by norm_num) (by norm_num))

private theorem ofMat_continuous {d : Type*} [Fintype d] :
    Continuous (ofMat (n := d)) := by
  let L : Matrix d d ℂ →ₗ[ℂ] HS d :=
    { toFun := ofMat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

private def diagSqrtMat (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt p : ℝ) : ℂ), ((Real.sqrt (1 - p) : ℝ) : ℂ)]

private theorem diagPairHerm_sqrt_mat (p : ℝ) :
    (diagPairHerm p).sqrt.mat = diagSqrtMat p := by
  rw [diagPairHerm, HermitianMat.sqrt, HermitianMat.cfc_diagonal, HermitianMat.diagonal_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSqrtMat]

private theorem qubitOffDiagOf_sqrt_mat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (qubitOffDiagOf q hq0 hq1).M.sqrt.mat =
      hadamardMat * diagSqrtMat q * hadamardMatᴴ := by
  change ((diagPairHerm q).conj hadamardUnitary.val).sqrt.mat = _
  rw [HermitianMat.sqrt, HermitianMat.cfc_conj_unitary, HermitianMat.conj_apply_mat]
  change hadamardMat * (diagPairHerm q).sqrt.mat * hadamardMatᴴ = _
  rw [diagPairHerm_sqrt_mat]

private theorem qubitPerturbedDiag_sqrt_tendsto :
    Tendsto (fun n => ofMat (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 (ofMat qubitDiagLimit.M.sqrt.mat)) := by
  have hmat : Tendsto (fun n => (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 qubitDiagLimit.M.sqrt.mat) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hdiag : ∀ n, (qubitPerturbedDiag n).M.sqrt.mat i j = diagSqrtMat (diagSeqParam n) i j :=
      fun n => congrFun₂ (diagPairHerm_sqrt_mat (diagSeqParam n)) i j
    have hlim : qubitDiagLimit.M.sqrt.mat i j = diagSqrtMat (1 / 4) i j :=
      congrFun₂ (diagPairHerm_sqrt_mat (1 / 4)) i j
    simp_rw [hdiag, hlim]
    fin_cases i <;> fin_cases j
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        diagSeqParam_tendsto
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.head_cons]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        (tendsto_const_nhds.sub diagSeqParam_tendsto)
  exact (ofMat_continuous.tendsto _).comp hmat

private theorem qubitJointSeq_phi_tendsto :
    Tendsto (fun n => (qubitJointSeqData n).phi) atTop (𝓝 qubitLimitData.phi) := by
  change Tendsto (fun n => ofMat (qubitPerturbedOffDiag n).M.sqrt.mat) atTop
    (𝓝 (ofMat qubitOffDiagLimit.M.sqrt.mat))
  have hdiag_lim : Tendsto (fun n => diagSqrtMat (offDiagSeqParam n)) atTop
      (𝓝 (diagSqrtMat (3 / 4))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        offDiagSeqParam_tendsto
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.head_cons]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        (tendsto_const_nhds.sub offDiagSeqParam_tendsto)
  have hconj : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => hadamardMat * A * hadamardMatᴴ) := by
    let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun A => hadamardMat * A * hadamardMatᴴ
        map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    exact L.continuous_of_finiteDimensional
  have hmat : Tendsto (fun n => (qubitPerturbedOffDiag n).M.sqrt.mat) atTop
      (𝓝 qubitOffDiagLimit.M.sqrt.mat) := by
    have hfun : (fun n => (qubitPerturbedOffDiag n).M.sqrt.mat) =
        fun n => hadamardMat * diagSqrtMat (offDiagSeqParam n) * hadamardMatᴴ :=
      funext fun n => qubitOffDiagOf_sqrt_mat (offDiagSeqParam_pos n) (offDiagSeqParam_lt_one n)
    have hlim : qubitOffDiagLimit.M.sqrt.mat = hadamardMat * diagSqrtMat (3 / 4) * hadamardMatᴴ :=
      qubitOffDiagOf_sqrt_mat (by norm_num) (by norm_num)
    rw [hfun, hlim]
    exact (hconj.tendsto _).comp hdiag_lim
  exact (ofMat_continuous.tendsto _).comp hmat

private theorem qubitPerturbedDiag_sqrt_ne (n : ℕ) :
    ofMat (qubitPerturbedDiag n).M.sqrt.mat ≠ ofMat qubitDiagLimit.M.sqrt.mat := by
  intro h
  have h00 : (diagPairHerm (diagSeqParam n)).sqrt.mat 0 0 =
      (diagPairHerm (1 / 4)).sqrt.mat 0 0 :=
    congrFun₂ (congrArg toMat h) 0 0
  rw [diagPairHerm_sqrt_mat, diagPairHerm_sqrt_mat] at h00
  simp only [diagSqrtMat, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  have hr : Real.sqrt (diagSeqParam n) = Real.sqrt (1 / 4) := Complex.ofReal_injective h00
  have hsq : diagSeqParam n = 1 / 4 := by
    have := congrArg (fun x => x ^ 2) hr
    rw [Real.sq_sqrt (diagSeqParam_pos n).le, Real.sq_sqrt (by norm_num)] at this
    exact this
  have hpos : (0 : ℝ) < 1 / (8 * ((n : ℝ) + 1)) := by positivity
  unfold diagSeqParam at hsq
  linarith

private theorem qubitJointSeq_phi_ne (n : ℕ) :
    (qubitJointSeqData n).phi ≠ qubitLimitData.phi := by
  intro h
  have hm : (qubitPerturbedOffDiag n).M.sqrt.mat = qubitOffDiagLimit.M.sqrt.mat :=
    congrArg toMat h
  have hsq : (qubitPerturbedOffDiag n).M.mat = qubitOffDiagLimit.M.mat := by
    have h1 : (qubitPerturbedOffDiag n).M.sqrt.mat * (qubitPerturbedOffDiag n).M.sqrt.mat =
        (qubitPerturbedOffDiag n).M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq (qubitPerturbedOffDiag n).nonneg)
    have h2 : qubitOffDiagLimit.M.sqrt.mat * qubitOffDiagLimit.M.sqrt.mat =
        qubitOffDiagLimit.M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq qubitOffDiagLimit.nonneg)
    rw [← h1, ← h2, hm]
  have hdiag : (diagPairHerm (offDiagSeqParam n)).mat = (diagPairHerm (3 / 4)).mat := by
    have hconj := congrArg (fun A => hadamardMatᴴ * A * hadamardMat) hsq
    change hadamardMatᴴ * (hadamardMat * (diagPairHerm (offDiagSeqParam n)).mat * hadamardMatᴴ) *
        hadamardMat =
      hadamardMatᴴ * (hadamardMat * (diagPairHerm (3 / 4)).mat * hadamardMatᴴ) * hadamardMat at hconj
    rw [hadamardMat_conjTranspose] at hconj
    have hlhs : hadamardMat * (hadamardMat * (diagPairHerm (offDiagSeqParam n)).mat * hadamardMat) *
        hadamardMat = (diagPairHerm (offDiagSeqParam n)).mat := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc hadamardMat hadamardMat, hadamardMat_mul_self, Matrix.one_mul,
        hadamardMat_mul_self, Matrix.mul_one]
    have hrhs : hadamardMat * (hadamardMat * (diagPairHerm (3 / 4)).mat * hadamardMat) *
        hadamardMat = (diagPairHerm (3 / 4)).mat := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc hadamardMat hadamardMat, hadamardMat_mul_self, Matrix.one_mul,
        hadamardMat_mul_self, Matrix.mul_one]
    rw [hlhs, hrhs] at hconj
    exact hconj
  have h00 := congrFun₂ hdiag 0 0
  simp only [diagPairHerm, HermitianMat.diagonal_mat, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero] at h00
  have hr : offDiagSeqParam n = 3 / 4 := Complex.ofReal_injective h00
  have hpos : (0 : ℝ) < 1 / (8 * ((n : ℝ) + 1)) := by positivity
  unfold offDiagSeqParam at hr
  linarith

private theorem qubitLimit_noncomm_and_pos :
    qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat ∧
    0 < arakiRelativeEntropy qubitLimitData := by
  have hne : qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat := by
    intro hcomm
    have h01 := congrFun₂ hcomm 0 1
    rw [qubitOffDiagLimit_mat] at h01
    simp [qubitDiagLimit, qubitDiagOf, diagPairHerm, HermitianMat.diagonal_mat,
      Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hpos : 0 < arakiRelativeEntropy qubitLimitData := by
    rw [pos_iff_ne_zero]
    intro hz
    have hst := (arakiRelativeEntropy_eq_zero_iff _).mp hz
    let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (0 : Fin 2) 1
    have he := hst (leftMulOp e00) ((mem_leftMulVN_iff _).mpr ⟨e00, rfl⟩)
    change inner ℂ (ofMat qubitDiagLimit.M.sqrt.mat)
        (ofMat (e00 * qubitDiagLimit.M.sqrt.mat)) =
      inner ℂ (ofMat qubitOffDiagLimit.M.sqrt.mat)
        (ofMat (e00 * qubitOffDiagLimit.M.sqrt.mat)) at he
    have hsq1 : qubitDiagLimit.M.sqrt.mat * qubitDiagLimit.M.sqrt.mat = qubitDiagLimit.M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq qubitDiagLimit.nonneg)
    have hsq2 : qubitOffDiagLimit.M.sqrt.mat * qubitOffDiagLimit.M.sqrt.mat =
        qubitOffDiagLimit.M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq qubitOffDiagLimit.nonneg)
    rw [inner_ofMat, inner_ofMat, qubitDiagLimit.M.sqrt.H.eq, qubitOffDiagLimit.M.sqrt.H.eq] at he
    rw [Matrix.trace_mul_comm qubitDiagLimit.M.sqrt.mat, Matrix.mul_assoc, hsq1] at he
    rw [Matrix.trace_mul_comm qubitOffDiagLimit.M.sqrt.mat, Matrix.mul_assoc, hsq2] at he
    rw [qubitOffDiagLimit_mat] at he
    simp [e00, qubitDiagLimit, qubitDiagOf, diagPairHerm, HermitianMat.diagonal_mat,
      Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at he
  exact ⟨hne, hpos⟩

theorem noncommuting_qubit_psi_seq_hypotheses :
    (∀ n, (qubitPsiSeqData n).M = qubitLimitData.M) ∧
    (∀ n, (qubitPsiSeqData n).phi = qubitLimitData.phi) ∧
    Tendsto (fun n => (qubitPsiSeqData n).psi) atTop (𝓝 qubitLimitData.psi) ∧
    (∀ n, (qubitPsiSeqData n).psi ≠ qubitLimitData.psi) ∧
    qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat ∧
    0 < arakiRelativeEntropy qubitLimitData := by
  refine ⟨fun _ => ?_, fun _ => ?_, ?_, ?_,
    qubitLimit_noncomm_and_pos.1, qubitLimit_noncomm_and_pos.2⟩
  · change leftMulVN (Fin 2) = leftMulVN (Fin 2); rfl
  · change ofMat qubitOffDiagLimit.M.sqrt.mat = ofMat qubitOffDiagLimit.M.sqrt.mat; rfl
  · change Tendsto (fun n => ofMat (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 (ofMat qubitDiagLimit.M.sqrt.mat))
    exact qubitPerturbedDiag_sqrt_tendsto
  · intro n
    change ofMat (qubitPerturbedDiag n).M.sqrt.mat ≠ ofMat qubitDiagLimit.M.sqrt.mat
    exact qubitPerturbedDiag_sqrt_ne n

theorem noncommuting_qubit_joint_seq_hypotheses :
    (∀ n, (qubitJointSeqData n).M = qubitLimitData.M) ∧
    Tendsto (fun n => (qubitJointSeqData n).phi) atTop (𝓝 qubitLimitData.phi) ∧
    Tendsto (fun n => (qubitJointSeqData n).psi) atTop (𝓝 qubitLimitData.psi) ∧
    (∀ n, (qubitJointSeqData n).phi ≠ qubitLimitData.phi ∧
      (qubitJointSeqData n).psi ≠ qubitLimitData.psi) ∧
    qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat ∧
    0 < arakiRelativeEntropy qubitLimitData := by
  refine ⟨fun _ => ?_, qubitJointSeq_phi_tendsto, ?_, fun n => ⟨qubitJointSeq_phi_ne n, ?_⟩,
    qubitLimit_noncomm_and_pos.1, qubitLimit_noncomm_and_pos.2⟩
  · change leftMulVN (Fin 2) = leftMulVN (Fin 2); rfl
  · change Tendsto (fun n => ofMat (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 (ofMat qubitDiagLimit.M.sqrt.mat))
    exact qubitPerturbedDiag_sqrt_tendsto
  · change ofMat (qubitPerturbedDiag n).M.sqrt.mat ≠ ofMat qubitDiagLimit.M.sqrt.mat
    exact qubitPerturbedDiag_sqrt_ne n

theorem noncommuting_qubit_psi_seq_witness :
    (∀ F : BoundedContinuousFunction ℝ ℂ,
      Tendsto (fun n => inner ℂ (qubitPsiSeqData n).psi
          ((qubitPsiSeqData n).D.calculus F (qubitPsiSeqData n).psi))
        atTop (𝓝 (inner ℂ qubitLimitData.psi (qubitLimitData.D.calculus F qubitLimitData.psi)))) ∧
    (∀ M : ℕ,
      Tendsto (fun n => arakiApprox (qubitPsiSeqData n) M) atTop
        (𝓝 (arakiApprox qubitLimitData M))) ∧
    arakiRelativeEntropy qubitLimitData ≤
      Filter.liminf (fun n => arakiRelativeEntropy (qubitPsiSeqData n)) atTop := by
  obtain ⟨hM, hphi, hpsi, _, _, _⟩ := noncommuting_qubit_psi_seq_hypotheses
  exact ⟨fun F => relative_modular_calculus_inner_tendsto_seq qubitPsiSeqData qubitLimitData
      hM hphi hpsi F,
    fun M => arakiApprox_tendsto_seq qubitPsiSeqData qubitLimitData hM hphi hpsi M,
    arakiRelativeEntropy_le_liminf_seq qubitPsiSeqData qubitLimitData hM hphi hpsi⟩

theorem noncommuting_qubit_joint_seq_witness :
    (∀ F : BoundedContinuousFunction ℝ ℂ,
      Tendsto (fun n => inner ℂ (qubitJointSeqData n).psi
          ((qubitJointSeqData n).D.calculus F (qubitJointSeqData n).psi))
        atTop (𝓝 (inner ℂ qubitLimitData.psi (qubitLimitData.D.calculus F qubitLimitData.psi)))) ∧
    (∀ M : ℕ,
      Tendsto (fun n => arakiApprox (qubitJointSeqData n) M) atTop
        (𝓝 (arakiApprox qubitLimitData M))) ∧
    arakiRelativeEntropy qubitLimitData ≤
      Filter.liminf (fun n => arakiRelativeEntropy (qubitJointSeqData n)) atTop := by
  obtain ⟨hM, hphi, hpsi, _, _, _⟩ := noncommuting_qubit_joint_seq_hypotheses
  exact ⟨fun F => relative_modular_calculus_inner_tendsto qubitJointSeqData qubitLimitData
      hM hphi hpsi F,
    fun M => arakiApprox_tendsto qubitJointSeqData qubitLimitData hM hphi hpsi M,
    arakiRelativeEntropy_le_liminf qubitJointSeqData qubitLimitData hM hphi hpsi⟩

end ConcreteWitnesses

assert_pure_kernel graphProjection_apply_pair
assert_pure_kernel noncommuting_qubit_psi_seq_hypotheses
assert_pure_kernel noncommuting_qubit_joint_seq_hypotheses

assert_statement_coupled graphProjection_apply_pair
  [graphProjection, RelativeCyclicSeparatingData.blockA, RelativeCyclicSeparatingData.blockB,
   RelativeCyclicSeparatingData.blockC, RelativeCyclicSeparatingData.blockD]
assert_statement_coupled noncommuting_qubit_psi_seq_hypotheses
  [qubitPsiSeqData, qubitLimitData, arakiRelativeEntropy]
assert_statement_coupled noncommuting_qubit_joint_seq_hypotheses
  [qubitJointSeqData, qubitLimitData, arakiRelativeEntropy]

end

end PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
