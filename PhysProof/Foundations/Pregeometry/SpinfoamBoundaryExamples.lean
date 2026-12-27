import PhysProof.Foundations.Pregeometry.SpinfoamBoundaryGluing
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Spinfoam Boundary Examples — Concrete loop and non-abelian SU(2) theta spin-foam witnesses, orientation-flipped face dualization, mixed-orientation gluing, and non-intertwiner negative controls. -/

open scoped BigOperators

namespace PhysProof.Pregeometry.SpinfoamBoundary.Examples

open PhysProof.Pregeometry
open PhysProof.Pregeometry.SpinNetworkFunction
open PhysProof.Pregeometry.SpinfoamBoundary

def loopSpinNetwork {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ) : SpinNetworkData G where
  Vertex := Unit
  Edge := Unit
  src _ := ()
  tgt _ := ()
  dim _ := n
  rep _ := σ
  intertwiner := loopTensor n
  isIntertwiner := loopTensor_isIntertwiner n σ

theorem loopSpinNetwork_eval {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ) (h : Unit → G) :
    (loopSpinNetwork σ).eval h = (σ (h ())).trace :=
  spinNetworkFunction_loop n σ h

def loopCylinderFoam {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ) : LabelledSpinFoam G :=
  cylinderSpinFoam (loopSpinNetwork σ)

theorem loopCylinderFoam_source_eval {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : (loopCylinderFoam σ).sourceBoundary.Edge → G) :
    (loopCylinderFoam σ).sourceBoundary.eval h =
      (σ (h ⟨Sum.inl (Sum.inl ()), trivial⟩)).trace :=
  (cylinderSpinFoam_source_eval (loopSpinNetwork σ) h).trans (loopSpinNetwork_eval σ _)

theorem loopCylinderFoam_target_eval {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : (loopCylinderFoam σ).targetBoundary.Edge → G) :
    (loopCylinderFoam σ).targetBoundary.eval h =
      (σ (h ⟨Sum.inl (Sum.inr ()), trivial⟩)).trace :=
  (cylinderSpinFoam_target_eval (loopSpinNetwork σ) h).trans (loopSpinNetwork_eval σ _)

theorem loopCylinderFoam_unit_amplitude {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ) (L : Type) [Fintype L] [DecidableEq L]
    (a : (loopCylinderFoam σ).boundary.BdryEdge .source → L)
    (b : (loopCylinderFoam σ).boundary.BdryEdge .target → L) :
    (StateSumBridge.toUnitFoam (loopCylinderFoam σ).boundary L).amplitude a b =
      if a ⟨Sum.inl (Sum.inl ()), trivial⟩ = b ⟨Sum.inl (Sum.inr ()), trivial⟩ then 1 else 0 := by
  refine (StateSumBridge.cylinder_toUnitFoam_amplitude_eq_ite (loopSpinNetwork σ) L a b).trans ?_
  exact if_congr ⟨fun hf => congrFun hf (), fun h => funext fun () => h⟩ rfl rfl

private noncomputable def matchOfIsos {G : Type*} [Group G] {Ψ : SpinNetworkData G}
    {F₁ F₂ : LabelledSpinFoam G}
    (φ₁ : SpinNetworkIso Ψ F₁.targetBoundary)
    (φ₂ : SpinNetworkIso Ψ F₂.sourceBoundary) :
    BoundaryMatch F₁ F₂ :=
  BoundaryMatch.ofIso (φ₁.symm.trans φ₂)

private noncomputable def cylSelfMatch {G : Type*} [Group G] (Ψ : SpinNetworkData G) :
    BoundaryMatch (cylinderSpinFoam Ψ) (cylinderSpinFoam Ψ) :=
  matchOfIsos (cylinderSpinFoam_target_iso Ψ) (cylinderSpinFoam_source_iso Ψ)

noncomputable def loopGluedFoam {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ) : LabelledSpinFoam G :=
  (loopCylinderFoam σ).glue (cylSelfMatch (loopSpinNetwork σ))

theorem loopGluedFoam_source_eval {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : (loopGluedFoam σ).sourceBoundary.Edge → G) :
    (loopGluedFoam σ).sourceBoundary.eval h =
      (σ (h ⟨Sum.inl (Sum.inl (Sum.inl ())), trivial⟩)).trace :=
  (LabelledSpinFoam.glue_source_eval _ _ h).trans (loopCylinderFoam_source_eval σ _)

theorem loopGluedFoam_target_eval {G : Type*} [Group G] {n : ℕ}
    (σ : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : (loopGluedFoam σ).targetBoundary.Edge → G) :
    (loopGluedFoam σ).targetBoundary.eval h =
      (σ (h ⟨Sum.inr ⟨Sum.inl (Sum.inr ()), by intro hs; exact hs⟩, trivial⟩)).trace :=
  (LabelledSpinFoam.glue_target_eval _ _ h).trans (loopCylinderFoam_target_eval σ _)

abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

private lemma su2_inv_mul (g : SU2) : (g⁻¹).val * g.val = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

private lemma su2_mul_inv (g : SU2) : g.val * (g⁻¹).val = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

private lemma su2_inv_eq_conjTranspose (g : SU2) :
    (g⁻¹).val = Matrix.conjTranspose g.val := by
  have hU : Matrix.conjTranspose g.val * g.val = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp g.property.1
  calc
    (g⁻¹).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) * (g⁻¹).val := (one_mul _).symm
    _ = (Matrix.conjTranspose g.val * g.val) * (g⁻¹).val := by rw [hU]
    _ = Matrix.conjTranspose g.val * (g.val * (g⁻¹).val) := Matrix.mul_assoc _ _ _
    _ = Matrix.conjTranspose g.val * 1 := by rw [su2_mul_inv]
    _ = Matrix.conjTranspose g.val := Matrix.mul_one _

def su2RotJ : SU2 :=
  ⟨!![(0 : ℂ), -1; 1, 0],
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply]),
      by change Matrix.det !![(0 : ℂ), -1; 1, 0] = 1
         simp [Matrix.det_fin_two]⟩⟩

def su2DiagI : SU2 :=
  ⟨!![Complex.I, 0; 0, -Complex.I],
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply]),
      by change Matrix.det !![Complex.I, 0; 0, -Complex.I] = 1
         simp [Matrix.det_fin_two]⟩⟩

theorem su2_nonabelian : su2RotJ * su2DiagI ≠ su2DiagI * su2RotJ := by
  intro h
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp [su2RotJ, su2DiagI, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hI : (2 : ℂ) * Complex.I = 0 := by
    calc
      (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
      _ = -Complex.I + Complex.I := congrArg (· + Complex.I) h01
      _ = 0 := neg_add_cancel _
  rcases mul_eq_zero.mp hI with h2 | hI0
  · norm_num at h2
  · exact Complex.I_ne_zero hI0

def su2FundRep : SU2 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := g.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem su2FundRep_unitary (g : SU2) :
    su2FundRep g ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  g.property.1

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

private lemma pauli_trace_zero (k : Fin 3) : (pauli k).trace = 0 := by
  fin_cases k <;> simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma pauli_conjTranspose (k : Fin 3) : Matrix.conjTranspose (pauli k) = pauli k := by
  fin_cases k <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose_apply])

private lemma pauli_trace_mul (k l : Fin 3) :
    (1 / 2 : ℂ) * (pauli k * pauli l).trace = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma pauli_decomp (M : Matrix (Fin 2) (Fin 2) ℂ) (htr : M.trace = 0) :
    M = ∑ k : Fin 3, ((1 / 2 : ℂ) * (pauli k * M).trace) • pauli k := by
  have h11 : M 1 1 = -M 0 0 := by
    have h0 : M 0 0 + M 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    exact eq_neg_of_add_eq_zero_right h0
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Fin.sum_univ_three, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, h11]
    ring
  · simp [Fin.sum_univ_three, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, h11]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp [Fin.sum_univ_three, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, h11]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp [Fin.sum_univ_three, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, h11]
    ring

private lemma su2_coe_one : (1 : SU2).val = 1 := rfl

private lemma su2_coe_mul (g h : SU2) : (g * h).val = g.val * h.val := rfl

private lemma su2_coe_inv_one : ((1 : SU2)⁻¹).val = 1 := by simp [inv_one]

private lemma su2_coe_inv_mul (g h : SU2) : ((g * h)⁻¹).val = (h⁻¹).val * (g⁻¹).val := by
  rw [mul_inv_rev, su2_coe_mul]

private lemma su2_conj_trace_zero (g : SU2) (M : Matrix (Fin 2) (Fin 2) ℂ) (htr : M.trace = 0) :
    (g.val * M * (g⁻¹).val).trace = 0 := by
  rw [Matrix.trace_mul_cycle, su2_inv_mul, one_mul, htr]

noncomputable def su2AdjRep : SU2 →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun g := Matrix.of fun k l => (1 / 2 : ℂ) * (pauli k * (g.val * pauli l * (g⁻¹).val)).trace
  map_one' := by
    ext k l
    change (1 / 2 : ℂ) * (pauli k * ((1 : SU2).val * pauli l * ((1 : SU2)⁻¹).val)).trace =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) k l
    rw [su2_coe_one, su2_coe_inv_one, one_mul, mul_one, pauli_trace_mul, Matrix.one_apply]
  map_mul' g h := by
    ext k l
    change (1 / 2 : ℂ) * (pauli k * ((g * h).val * pauli l * ((g * h)⁻¹).val)).trace =
      ∑ m : Fin 3,
        ((1 / 2 : ℂ) * (pauli k * (g.val * pauli m * (g⁻¹).val)).trace) *
          ((1 / 2 : ℂ) * (pauli m * (h.val * pauli l * (h⁻¹).val)).trace)
    rw [su2_coe_mul, su2_coe_inv_mul]
    have hdec := pauli_decomp (h.val * pauli l * (h⁻¹).val)
      (su2_conj_trace_zero h (pauli l) (pauli_trace_zero l))
    have hprod : (g.val * h.val) * pauli l * ((h⁻¹).val * (g⁻¹).val) =
        g.val * (h.val * pauli l * (h⁻¹).val) * (g⁻¹).val := by
      simp only [Matrix.mul_assoc]
    conv_lhs =>
      rw [hprod, hdec, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring

private lemma su2_conj_pauli (g : SU2) (l : Fin 3) :
    g.val * pauli l * (g⁻¹).val = ∑ k : Fin 3, su2AdjRep g k l • pauli k :=
  pauli_decomp (g.val * pauli l * (g⁻¹).val) (su2_conj_trace_zero g (pauli l) (pauli_trace_zero l))

private lemma su2AdjRep_star_eq (g : SU2) (k l : Fin 3) :
    star (su2AdjRep g k l) = su2AdjRep g⁻¹ l k := by
  have h1 : star (su2AdjRep g k l) =
      (1 / 2 : ℂ) * (Matrix.conjTranspose (pauli k * (g.val * pauli l * (g⁻¹).val))).trace := by
    change star ((1 / 2 : ℂ) * (pauli k * (g.val * pauli l * (g⁻¹).val)).trace) = _
    rw [star_mul', ← Matrix.trace_conjTranspose]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf, mul_comm]
  rw [h1]
  have hct : Matrix.conjTranspose (pauli k * (g.val * pauli l * (g⁻¹).val)) =
      g.val * pauli l * (g⁻¹).val * pauli k := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      pauli_conjTranspose, pauli_conjTranspose, su2_inv_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← su2_inv_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hct]
  have htr : (g.val * pauli l * (g⁻¹).val * pauli k).trace =
      (pauli l * ((g⁻¹).val * pauli k * g.val)).trace := by
    calc
      (g.val * pauli l * (g⁻¹).val * pauli k).trace
        = (g.val * (pauli l * (g⁻¹).val * pauli k)).trace := by simp only [Matrix.mul_assoc]
      _ = ((pauli l * (g⁻¹).val * pauli k) * g.val).trace := Matrix.trace_mul_comm _ _
      _ = (pauli l * ((g⁻¹).val * pauli k * g.val)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  change (1 / 2 : ℂ) * (pauli l * ((g⁻¹).val * pauli k * g.val)).trace =
    (1 / 2 : ℂ) * (pauli l * ((g⁻¹).val * pauli k * ((g⁻¹)⁻¹).val)).trace
  rw [inv_inv]

theorem su2AdjRep_unitary (g : SU2) :
    su2AdjRep g ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hct : Matrix.conjTranspose (su2AdjRep g) = su2AdjRep g⁻¹ := by
    ext k l
    rw [Matrix.conjTranspose_apply, su2AdjRep_star_eq]
  rw [Matrix.star_eq_conjTranspose, hct, ← map_mul, inv_mul_cancel, map_one]

def thetaSrc : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

def thetaTgt : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true

def thetaDim : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

noncomputable def thetaRep : ∀ e : Fin 3, SU2 →* Matrix (Fin (thetaDim e)) (Fin (thetaDim e)) ℂ
  | ⟨0, _⟩ => su2FundRep
  | ⟨1, _⟩ => su2FundRep
  | ⟨2, _⟩ => su2AdjRep

noncomputable def thetaTensor : ∀ v : Bool, VertexTensor thetaSrc thetaTgt thetaDim v
  | false => fun a b => pauli (a ⟨2, rfl⟩) (b ⟨1, rfl⟩) (a ⟨0, rfl⟩)
  | true => fun a b => (1 / 2 : ℂ) * pauli (b ⟨2, rfl⟩) (b ⟨0, rfl⟩) (a ⟨1, rfl⟩)

private def thetaFalseOutEquiv :
    OutIndex thetaSrc thetaDim false ≃ Fin 2 × Fin 3 where
  toFun a := (a ⟨0, rfl⟩, a ⟨2, rfl⟩)
  invFun p
    | ⟨⟨0, _⟩, _⟩ => p.1
    | ⟨⟨1, _⟩, h⟩ => absurd h (by simp [thetaSrc])
    | ⟨⟨2, _⟩, _⟩ => p.2
  left_inv a := by
    funext ⟨e, he⟩
    fin_cases e
    · rfl
    · exact absurd he (by decide)
    · rfl
  right_inv _ := rfl

private def thetaFalseInEquiv :
    InIndex thetaTgt thetaDim false ≃ Fin 2 where
  toFun b := b ⟨1, rfl⟩
  invFun i
    | ⟨⟨0, _⟩, h⟩ => absurd h (by simp [thetaTgt])
    | ⟨⟨1, _⟩, _⟩ => i
    | ⟨⟨2, _⟩, h⟩ => absurd h (by simp [thetaTgt])
  left_inv b := by
    funext ⟨e, he⟩
    fin_cases e
    · exact absurd he (by decide)
    · rfl
    · exact absurd he (by decide)
  right_inv _ := rfl

private def thetaTrueOutEquiv :
    OutIndex thetaSrc thetaDim true ≃ Fin 2 where
  toFun a := a ⟨1, rfl⟩
  invFun i
    | ⟨⟨0, _⟩, h⟩ => absurd h (by simp [thetaSrc])
    | ⟨⟨1, _⟩, _⟩ => i
    | ⟨⟨2, _⟩, h⟩ => absurd h (by simp [thetaSrc])
  left_inv a := by
    funext ⟨e, he⟩
    fin_cases e
    · exact absurd he (by decide)
    · rfl
    · exact absurd he (by decide)
  right_inv _ := rfl

private def thetaTrueInEquiv :
    InIndex thetaTgt thetaDim true ≃ Fin 2 × Fin 3 where
  toFun b := (b ⟨0, rfl⟩, b ⟨2, rfl⟩)
  invFun p
    | ⟨⟨0, _⟩, _⟩ => p.1
    | ⟨⟨1, _⟩, h⟩ => absurd h (by simp [thetaTgt])
    | ⟨⟨2, _⟩, _⟩ => p.2
  left_inv b := by
    funext ⟨e, he⟩
    fin_cases e
    · rfl
    · exact absurd he (by decide)
    · rfl
  right_inv _ := rfl

private lemma thetaFalse_out_prod (f : {e : Fin 3 // thetaSrc e = false} → ℂ) :
    (∏ e : {e : Fin 3 // thetaSrc e = false}, f e) = f ⟨0, rfl⟩ * f ⟨2, rfl⟩ := by
  let eEquiv : {e : Fin 3 // thetaSrc e = false} ≃ Bool :=
    { toFun := fun ⟨e, _⟩ => if e = 0 then true else false
      invFun := fun b => if b then ⟨0, rfl⟩ else ⟨2, rfl⟩
      left_inv := fun ⟨e, he⟩ => by
        fin_cases e
        · rfl
        · exact absurd he (by decide)
        · rfl
      right_inv := fun b => by cases b <;> rfl }
  rw [Fintype.prod_equiv eEquiv f (fun b => if b then f ⟨0, rfl⟩ else f ⟨2, rfl⟩) (by
    rintro ⟨e, he⟩
    fin_cases e
    · rfl
    · exact absurd he (by decide)
    · rfl), Fintype.prod_bool]
  simp

private lemma thetaFalse_in_prod (f : {e : Fin 3 // thetaTgt e = false} → ℂ) :
    (∏ e : {e : Fin 3 // thetaTgt e = false}, f e) = f ⟨1, rfl⟩ := by
  rw [Finset.prod_eq_single ⟨1, rfl⟩]
  · intro ⟨e, he⟩ _ hne
    fin_cases e
    · exact absurd he (by decide)
    · exact absurd rfl hne
    · exact absurd he (by decide)
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma thetaTrue_out_prod (f : {e : Fin 3 // thetaSrc e = true} → ℂ) :
    (∏ e : {e : Fin 3 // thetaSrc e = true}, f e) = f ⟨1, rfl⟩ := by
  rw [Finset.prod_eq_single ⟨1, rfl⟩]
  · intro ⟨e, he⟩ _ hne
    fin_cases e
    · exact absurd he (by decide)
    · exact absurd rfl hne
    · exact absurd he (by decide)
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma thetaTrue_in_prod (f : {e : Fin 3 // thetaTgt e = true} → ℂ) :
    (∏ e : {e : Fin 3 // thetaTgt e = true}, f e) = f ⟨0, rfl⟩ * f ⟨2, rfl⟩ := by
  let eEquiv : {e : Fin 3 // thetaTgt e = true} ≃ Bool :=
    { toFun := fun ⟨e, _⟩ => if e = 0 then true else false
      invFun := fun b => if b then ⟨0, rfl⟩ else ⟨2, rfl⟩
      left_inv := fun ⟨e, he⟩ => by
        fin_cases e
        · rfl
        · exact absurd he (by decide)
        · rfl
      right_inv := fun b => by cases b <;> rfl }
  rw [Fintype.prod_equiv eEquiv f (fun b => if b then f ⟨0, rfl⟩ else f ⟨2, rfl⟩) (by
    rintro ⟨e, he⟩
    fin_cases e
    · rfl
    · exact absurd he (by decide)
    · rfl), Fintype.prod_bool]
  simp

private lemma conj_pauli_sum_eq (g : SU2) (k' : Fin 3) (i j : Fin 2) :
    ∑ k : Fin 3, su2AdjRep g k k' * ((g⁻¹).val * pauli k * g.val) i j = pauli k' i j := by
  have h1 : (g⁻¹).val * (g.val * pauli k' * (g⁻¹).val) * g.val = pauli k' := by
    calc
      (g⁻¹).val * (g.val * pauli k' * (g⁻¹).val) * g.val
        = ((g⁻¹).val * g.val) * pauli k' * ((g⁻¹).val * g.val) := by simp only [Matrix.mul_assoc]
      _ = 1 * pauli k' * 1 := by rw [su2_inv_mul]
      _ = pauli k' := by rw [one_mul, mul_one]
  have h2 := su2_conj_pauli g k'
  rw [h2, Matrix.mul_sum, Matrix.sum_mul] at h1
  have h3 := congrFun (congrFun h1 i) j
  simpa [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul] using h3

private lemma thetaTensor_isIntertwiner (v : Bool) :
    IsIntertwiner thetaSrc thetaTgt thetaDim thetaRep v (thetaTensor v) := by
  cases v
  · intro g a' b'
    have hsum :
        (∑ a : OutIndex thetaSrc thetaDim false, ∑ b : InIndex thetaTgt thetaDim false,
          (∏ e : {e : Fin 3 // thetaSrc e = false}, thetaRep e.val g (a e) (a' e)) *
            (∏ e : {e : Fin 3 // thetaTgt e = false}, thetaRep e.val g⁻¹ (b' e) (b e)) *
            thetaTensor false a b) =
        ∑ p : Fin 2 × Fin 3, ∑ b₁ : Fin 2,
          (g.val p.1 (a' ⟨0, rfl⟩) * su2AdjRep g p.2 (a' ⟨2, rfl⟩)) *
            (g⁻¹).val (b' ⟨1, rfl⟩) b₁ * pauli p.2 b₁ p.1 := by
      refine Fintype.sum_equiv thetaFalseOutEquiv _ _ fun a => ?_
      refine Fintype.sum_equiv thetaFalseInEquiv _ _ fun b => ?_
      rw [thetaFalse_out_prod, thetaFalse_in_prod]
      rfl
    rw [hsum, Fintype.sum_prod_type_right]
    have hinner : ∀ k : Fin 3,
        (∑ a₀ : Fin 2, ∑ b₁ : Fin 2,
          (g.val a₀ (a' ⟨0, rfl⟩) * su2AdjRep g k (a' ⟨2, rfl⟩)) *
            (g⁻¹).val (b' ⟨1, rfl⟩) b₁ * pauli k b₁ a₀) =
        su2AdjRep g k (a' ⟨2, rfl⟩) * ((g⁻¹).val * pauli k * g.val) (b' ⟨1, rfl⟩) (a' ⟨0, rfl⟩) := by
      intro k
      calc
        ∑ a₀ : Fin 2, ∑ b₁ : Fin 2,
            (g.val a₀ (a' ⟨0, rfl⟩) * su2AdjRep g k (a' ⟨2, rfl⟩)) *
              (g⁻¹).val (b' ⟨1, rfl⟩) b₁ * pauli k b₁ a₀
          = ∑ a₀ : Fin 2, su2AdjRep g k (a' ⟨2, rfl⟩) *
              ((∑ b₁ : Fin 2, (g⁻¹).val (b' ⟨1, rfl⟩) b₁ * pauli k b₁ a₀) * g.val a₀ (a' ⟨0, rfl⟩)) := by
            refine Finset.sum_congr rfl fun a₀ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₁ _ => by ring
        _ = su2AdjRep g k (a' ⟨2, rfl⟩) *
              ∑ a₀ : Fin 2, ((g⁻¹).val * pauli k) (b' ⟨1, rfl⟩) a₀ * g.val a₀ (a' ⟨0, rfl⟩) := by
            rw [← Finset.mul_sum]
            rfl
        _ = su2AdjRep g k (a' ⟨2, rfl⟩) *
              ((g⁻¹).val * pauli k * g.val) (b' ⟨1, rfl⟩) (a' ⟨0, rfl⟩) := rfl
    simp_rw [hinner]
    exact conj_pauli_sum_eq g (a' ⟨2, rfl⟩) (b' ⟨1, rfl⟩) (a' ⟨0, rfl⟩)
  · intro g a' b'
    have hsum :
        (∑ a : OutIndex thetaSrc thetaDim true, ∑ b : InIndex thetaTgt thetaDim true,
          (∏ e : {e : Fin 3 // thetaSrc e = true}, thetaRep e.val g (a e) (a' e)) *
            (∏ e : {e : Fin 3 // thetaTgt e = true}, thetaRep e.val g⁻¹ (b' e) (b e)) *
            thetaTensor true a b) =
        ∑ a₁ : Fin 2, ∑ p : Fin 2 × Fin 3,
          g.val a₁ (a' ⟨1, rfl⟩) *
            ((g⁻¹).val (b' ⟨0, rfl⟩) p.1 * su2AdjRep g⁻¹ (b' ⟨2, rfl⟩) p.2) *
            ((1 / 2 : ℂ) * pauli p.2 p.1 a₁) := by
      refine Fintype.sum_equiv thetaTrueOutEquiv _ _ fun a => ?_
      refine Fintype.sum_equiv thetaTrueInEquiv _ _ fun b => ?_
      rw [thetaTrue_out_prod, thetaTrue_in_prod]
      rfl
    rw [hsum]
    have hrearr :
        (∑ a₁ : Fin 2, ∑ p : Fin 2 × Fin 3,
          g.val a₁ (a' ⟨1, rfl⟩) *
            ((g⁻¹).val (b' ⟨0, rfl⟩) p.1 * su2AdjRep g⁻¹ (b' ⟨2, rfl⟩) p.2) *
            ((1 / 2 : ℂ) * pauli p.2 p.1 a₁)) =
        (1 / 2 : ℂ) * ∑ k : Fin 3,
          su2AdjRep g⁻¹ (b' ⟨2, rfl⟩) k *
            ((g⁻¹).val * pauli k * g.val) (b' ⟨0, rfl⟩) (a' ⟨1, rfl⟩) := by
      simp_rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        ∑ a₁ : Fin 2, ∑ b₀ : Fin 2,
            g.val a₁ (a' ⟨1, rfl⟩) *
              ((g⁻¹).val (b' ⟨0, rfl⟩) b₀ * su2AdjRep g⁻¹ (b' ⟨2, rfl⟩) k) *
              ((1 / 2 : ℂ) * pauli k b₀ a₁)
          = (1 / 2 : ℂ) * (su2AdjRep g⁻¹ (b' ⟨2, rfl⟩) k *
              ∑ a₁ : Fin 2, ((∑ b₀ : Fin 2, (g⁻¹).val (b' ⟨0, rfl⟩) b₀ * pauli k b₀ a₁) *
                g.val a₁ (a' ⟨1, rfl⟩))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₀ _ => by ring
        _ = (1 / 2 : ℂ) * (su2AdjRep g⁻¹ (b' ⟨2, rfl⟩) k *
              ((g⁻¹).val * pauli k * g.val) (b' ⟨0, rfl⟩) (a' ⟨1, rfl⟩)) := rfl
    rw [hrearr]
    have hsym : ∀ k : Fin 3, su2AdjRep g⁻¹ (b' ⟨2, rfl⟩) k = su2AdjRep g k (b' ⟨2, rfl⟩) := by
      intro k
      have h4 : (pauli (b' ⟨2, rfl⟩) * ((g⁻¹).val * pauli k * g.val)).trace =
          (pauli k * (g.val * pauli (b' ⟨2, rfl⟩) * (g⁻¹).val)).trace := by
        calc
          (pauli (b' ⟨2, rfl⟩) * ((g⁻¹).val * pauli k * g.val)).trace
            = ((pauli (b' ⟨2, rfl⟩) * (g⁻¹).val) * (pauli k * g.val)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((pauli k * g.val) * (pauli (b' ⟨2, rfl⟩) * (g⁻¹).val)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (pauli k * (g.val * pauli (b' ⟨2, rfl⟩) * (g⁻¹).val)).trace := by
              simp only [Matrix.mul_assoc]
      change (1 / 2 : ℂ) * (pauli (b' ⟨2, rfl⟩) * ((g⁻¹).val * pauli k * ((g⁻¹)⁻¹).val)).trace =
        (1 / 2 : ℂ) * (pauli k * (g.val * pauli (b' ⟨2, rfl⟩) * (g⁻¹).val)).trace
      rw [inv_inv, h4]
    simp_rw [hsym]
    rw [conj_pauli_sum_eq g (b' ⟨2, rfl⟩) (b' ⟨0, rfl⟩) (a' ⟨1, rfl⟩)]
    rfl

noncomputable def thetaSpinNetwork : SpinNetworkData SU2 where
  Vertex := Bool
  Edge := Fin 3
  src := thetaSrc
  tgt := thetaTgt
  dim := thetaDim
  rep := thetaRep
  intertwiner := thetaTensor
  isIntertwiner := thetaTensor_isIntertwiner

theorem thetaSpinNetwork_unitary (e : thetaSpinNetwork.Edge) (g : SU2) :
    thetaSpinNetwork.rep e g ∈ Matrix.unitaryGroup (Fin (thetaSpinNetwork.dim e)) ℂ := by
  fin_cases e
  · exact su2FundRep_unitary g
  · exact su2FundRep_unitary g
  · exact su2AdjRep_unitary g

private def thetaIdxEquiv :
    (∀ e : Fin 3, Fin (thetaDim e)) ≃ Fin 2 × Fin 2 × Fin 3 where
  toFun a := (a 0, a 1, a 2)
  invFun p
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  left_inv a := by
    funext e
    fin_cases e <;> rfl
  right_inv _ := rfl

theorem thetaSpinNetwork_eval_one :
    thetaSpinNetwork.eval (fun _ => 1) = 3 := by
  unfold SpinNetworkData.eval spinNetworkFunction
  have hsum :
      (∑ a : ∀ e : Fin 3, Fin (thetaDim e), ∑ b : ∀ e : Fin 3, Fin (thetaDim e),
        (∏ e : Fin 3, thetaRep e 1 (a e) (b e)) *
          (∏ v : Bool, thetaTensor v (fun e => a e.val) (fun e => b e.val))) =
      ∑ p : Fin 2 × Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 2 × Fin 3,
        ((if p.1 = q.1 then (1 : ℂ) else 0) * (if p.2.1 = q.2.1 then (1 : ℂ) else 0) *
          (if p.2.2 = q.2.2 then (1 : ℂ) else 0)) *
          (((1 / 2 : ℂ) * pauli q.2.2 q.1 p.2.1) * pauli p.2.2 q.2.1 p.1) := by
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun a => ?_
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun b => ?_
    rw [Fin.prod_univ_three, Fintype.prod_bool]
    simp only [map_one, Matrix.one_apply, thetaIdxEquiv, Equiv.coe_fn_mk, thetaTensor]
    rfl
  have hcollapse :
      (∑ p : Fin 2 × Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 2 × Fin 3,
        ((if p.1 = q.1 then (1 : ℂ) else 0) * (if p.2.1 = q.2.1 then (1 : ℂ) else 0) *
          (if p.2.2 = q.2.2 then (1 : ℂ) else 0)) *
          (((1 / 2 : ℂ) * pauli q.2.2 q.1 p.2.1) * pauli p.2.2 q.2.1 p.1)) =
      ∑ k : Fin 3, (1 / 2 : ℂ) * (pauli k * pauli k).trace := by
    have hdiag : ∀ p : Fin 2 × Fin 2 × Fin 3,
        (∑ q : Fin 2 × Fin 2 × Fin 3,
          ((if p.1 = q.1 then (1 : ℂ) else 0) * (if p.2.1 = q.2.1 then (1 : ℂ) else 0) *
            (if p.2.2 = q.2.2 then (1 : ℂ) else 0)) *
            (((1 / 2 : ℂ) * pauli q.2.2 q.1 p.2.1) * pauli p.2.2 q.2.1 p.1)) =
        (1 / 2 : ℂ) * (pauli p.2.2 p.1 p.2.1 * pauli p.2.2 p.2.1 p.1) := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp [mul_assoc]
      · intro q _ hne
        by_cases h1 : p.1 = q.1
        · by_cases h2 : p.2.1 = q.2.1
          · have h3 : p.2.2 ≠ q.2.2 := fun h3 =>
              hne (Prod.ext h1 (Prod.ext h2 h3)).symm
            simp [h3]
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ p) h
    simp_rw [hdiag]
    have hprod :
        (∑ p : Fin 2 × Fin 2 × Fin 3,
          (1 / 2 : ℂ) * (pauli p.2.2 p.1 p.2.1 * pauli p.2.2 p.2.1 p.1)) =
        ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ k : Fin 3,
          (1 / 2 : ℂ) * (pauli k a₀ a₁ * pauli k a₁ a₀) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₀ _ => Fintype.sum_prod_type _
    have hswap :
        (∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ k : Fin 3,
          (1 / 2 : ℂ) * (pauli k a₀ a₁ * pauli k a₁ a₀)) =
        ∑ k : Fin 3, ∑ a₀ : Fin 2, ∑ a₁ : Fin 2,
          (1 / 2 : ℂ) * (pauli k a₀ a₁ * pauli k a₁ a₀) := by
      calc
        ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ k : Fin 3, (1 / 2 : ℂ) * (pauli k a₀ a₁ * pauli k a₁ a₀)
          = ∑ a₀ : Fin 2, ∑ k : Fin 3, ∑ a₁ : Fin 2, (1 / 2 : ℂ) * (pauli k a₀ a₁ * pauli k a₁ a₀) :=
            Finset.sum_congr rfl fun a₀ _ => Finset.sum_comm
        _ = ∑ k : Fin 3, ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, (1 / 2 : ℂ) * (pauli k a₀ a₁ * pauli k a₁ a₀) :=
            Finset.sum_comm
    refine hprod.trans (hswap.trans (Finset.sum_congr rfl fun k _ => ?_))
    simp_rw [← Finset.mul_sum]
    rfl
  refine hsum.trans (hcollapse.trans ?_)
  rw [Fin.sum_univ_three, pauli_trace_mul, pauli_trace_mul, pauli_trace_mul]
  norm_num

def thetaDiagHolonomy : Fin 3 → SU2
  | ⟨0, _⟩ => su2DiagI
  | ⟨1, _⟩ => su2DiagI
  | ⟨2, _⟩ => 1

theorem thetaSpinNetwork_eval_diag :
    thetaSpinNetwork.eval thetaDiagHolonomy = 1 := by
  unfold SpinNetworkData.eval spinNetworkFunction
  have hsum :
      (∑ a : ∀ e : Fin 3, Fin (thetaDim e), ∑ b : ∀ e : Fin 3, Fin (thetaDim e),
        (∏ e : Fin 3, thetaRep e (thetaDiagHolonomy e) (a e) (b e)) *
          (∏ v : Bool, thetaTensor v (fun e => a e.val) (fun e => b e.val))) =
      ∑ p : Fin 2 × Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 2 × Fin 3,
        (su2DiagI.val p.1 q.1 * su2DiagI.val p.2.1 q.2.1 *
          (if p.2.2 = q.2.2 then (1 : ℂ) else 0)) *
          (((1 / 2 : ℂ) * pauli q.2.2 q.1 p.2.1) * pauli p.2.2 q.2.1 p.1) := by
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun a => ?_
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun b => ?_
    rw [Fin.prod_univ_three, Fintype.prod_bool]
    simp only [thetaDiagHolonomy, map_one, Matrix.one_apply, thetaIdxEquiv, Equiv.coe_fn_mk, thetaTensor]
    rfl
  have hdiag : ∀ p : Fin 2 × Fin 2 × Fin 3,
      (∑ q : Fin 2 × Fin 2 × Fin 3,
        (su2DiagI.val p.1 q.1 * su2DiagI.val p.2.1 q.2.1 *
          (if p.2.2 = q.2.2 then (1 : ℂ) else 0)) *
          (((1 / 2 : ℂ) * pauli q.2.2 q.1 p.2.1) * pauli p.2.2 q.2.1 p.1)) =
      (su2DiagI.val p.1 p.1 * su2DiagI.val p.2.1 p.2.1) *
        (((1 / 2 : ℂ) * pauli p.2.2 p.1 p.2.1) * pauli p.2.2 p.2.1 p.1) := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hne
      by_cases h1 : p.1 = q.1
      · by_cases h2 : p.2.1 = q.2.1
        · have h3 : p.2.2 ≠ q.2.2 := fun h3 => hne (Prod.ext h1 (Prod.ext h2 h3)).symm
          simp [h3]
        · rcases p with ⟨p1, p2, p3⟩
          rcases q with ⟨q1, q2, q3⟩
          fin_cases p2 <;> fin_cases q2 <;>
            first | exact absurd rfl h2 | simp [su2DiagI]
      · rcases p with ⟨p1, p2, p3⟩
        rcases q with ⟨q1, q2, q3⟩
        fin_cases p1 <;> fin_cases q1 <;>
          first | exact absurd rfl h1 | simp [su2DiagI]
    · intro hm
      exact absurd (Finset.mem_univ p) hm
  refine hsum.trans ?_
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.sum_univ_three, su2DiagI, pauli]
  ring_nf
  simp only [Complex.I_sq]
  ring

noncomputable def thetaCylinderFoam : LabelledSpinFoam SU2 :=
  cylinderSpinFoam thetaSpinNetwork

theorem thetaCylinderFoam_source_eval_one :
    thetaCylinderFoam.sourceBoundary.eval (fun _ => 1) = 3 :=
  (cylinderSpinFoam_source_eval thetaSpinNetwork _).trans thetaSpinNetwork_eval_one

theorem thetaCylinderFoam_source_eval_diag_gaugeTransform
    (g : thetaCylinderFoam.sourceBoundary.Vertex → SU2)
    (h : thetaCylinderFoam.sourceBoundary.Edge → SU2)
    (hh : ∀ e : Fin 3, h ⟨Sum.inl (Sum.inl e), trivial⟩ = thetaDiagHolonomy e) :
    thetaCylinderFoam.sourceBoundary.eval
        (gaugeTransform thetaCylinderFoam.sourceBoundary.src
          thetaCylinderFoam.sourceBoundary.tgt g h) = 1 :=
  (thetaCylinderFoam.sourceBoundary.eval_gaugeTransform g h).trans
    ((cylinderSpinFoam_source_eval thetaSpinNetwork h).trans
      ((congrArg thetaSpinNetwork.eval (funext hh)).trans thetaSpinNetwork_eval_diag))

theorem thetaCylinderFoam_target_eval_one :
    thetaCylinderFoam.targetBoundary.eval (fun _ => 1) = 3 :=
  (cylinderSpinFoam_target_eval thetaSpinNetwork _).trans thetaSpinNetwork_eval_one

theorem thetaCylinderFoam_full_eval_one :
    (thetaCylinderFoam.fullOrientedBoundary thetaSpinNetwork_unitary).eval (fun _ => 1) = 9 := by
  have h1 : (fun _ : (thetaCylinderFoam.fullOrientedBoundary thetaSpinNetwork_unitary).Edge => (1 : SU2)) =
      Sum.elim (fun _ => 1) (fun _ => 1) := by
    funext e
    cases e <;> rfl
  rw [h1]
  refine (LabelledSpinFoam.fullOrientedBoundary_eval thetaCylinderFoam thetaSpinNetwork_unitary
    (fun _ => 1) (fun _ => 1)).trans ?_
  rw [thetaCylinderFoam_source_eval_one, thetaCylinderFoam_target_eval_one]
  norm_num

noncomputable def thetaGluedFoam : LabelledSpinFoam SU2 :=
  thetaCylinderFoam.glue (cylSelfMatch thetaSpinNetwork)

theorem thetaGluedFoam_face_count :
    Fintype.card thetaGluedFoam.complex.Face = 6 := by
  change Fintype.card (Fin 3 ⊕ Fin 3) = 6
  decide

theorem thetaGluedFoam_source_eval_one :
    thetaGluedFoam.sourceBoundary.eval (fun _ => 1) = 3 :=
  (LabelledSpinFoam.glue_source_eval _ _ _).trans thetaCylinderFoam_source_eval_one

theorem thetaGluedFoam_target_eval_one :
    thetaGluedFoam.targetBoundary.eval (fun _ => 1) = 3 :=
  (LabelledSpinFoam.glue_target_eval _ _ _).trans thetaCylinderFoam_target_eval_one

private def flipFaceEdge : Fin 3 → Fin 4 → (Fin 3 ⊕ Fin 3) ⊕ Bool
  | ⟨0, _⟩, ⟨0, _⟩ => Sum.inl (Sum.inl 0)
  | ⟨0, _⟩, ⟨1, _⟩ => Sum.inr false
  | ⟨0, _⟩, ⟨2, _⟩ => Sum.inl (Sum.inr 0)
  | ⟨0, _⟩, ⟨3, _⟩ => Sum.inr true
  | ⟨1, _⟩, ⟨0, _⟩ => Sum.inl (Sum.inl 1)
  | ⟨1, _⟩, ⟨1, _⟩ => Sum.inr false
  | ⟨1, _⟩, ⟨2, _⟩ => Sum.inl (Sum.inr 1)
  | ⟨1, _⟩, ⟨3, _⟩ => Sum.inr true
  | ⟨2, _⟩, ⟨0, _⟩ => Sum.inl (Sum.inl 2)
  | ⟨2, _⟩, ⟨1, _⟩ => Sum.inr true
  | ⟨2, _⟩, ⟨2, _⟩ => Sum.inl (Sum.inr 2)
  | ⟨2, _⟩, ⟨3, _⟩ => Sum.inr false

private def flipFaceVert : Fin 3 → Fin 4 → Bool ⊕ Bool
  | ⟨0, _⟩, ⟨0, _⟩ => Sum.inl true
  | ⟨0, _⟩, ⟨1, _⟩ => Sum.inl false
  | ⟨0, _⟩, ⟨2, _⟩ => Sum.inr false
  | ⟨0, _⟩, ⟨3, _⟩ => Sum.inr true
  | ⟨1, _⟩, ⟨0, _⟩ => Sum.inl true
  | ⟨1, _⟩, ⟨1, _⟩ => Sum.inl false
  | ⟨1, _⟩, ⟨2, _⟩ => Sum.inr false
  | ⟨1, _⟩, ⟨3, _⟩ => Sum.inr true
  | ⟨2, _⟩, ⟨0, _⟩ => Sum.inl false
  | ⟨2, _⟩, ⟨1, _⟩ => Sum.inl true
  | ⟨2, _⟩, ⟨2, _⟩ => Sum.inr true
  | ⟨2, _⟩, ⟨3, _⟩ => Sum.inr false

private def flipFaceOrient : Fin 3 → Fin 4 → Orient
  | ⟨0, _⟩, ⟨0, _⟩ => .outgoing
  | ⟨0, _⟩, ⟨1, _⟩ => .incoming
  | ⟨0, _⟩, ⟨2, _⟩ => .incoming
  | ⟨0, _⟩, ⟨3, _⟩ => .outgoing
  | ⟨1, _⟩, ⟨0, _⟩ => .incoming
  | ⟨1, _⟩, ⟨1, _⟩ => .incoming
  | ⟨1, _⟩, ⟨2, _⟩ => .outgoing
  | ⟨1, _⟩, ⟨3, _⟩ => .outgoing
  | ⟨2, _⟩, ⟨0, _⟩ => .incoming
  | ⟨2, _⟩, ⟨1, _⟩ => .incoming
  | ⟨2, _⟩, ⟨2, _⟩ => .outgoing
  | ⟨2, _⟩, ⟨3, _⟩ => .outgoing

def thetaFlippedComplex : OrientedTwoComplex where
  Vertex := Bool ⊕ Bool
  Edge := (Fin 3 ⊕ Fin 3) ⊕ Bool
  Face := Fin 3
  edgeSrc
    | Sum.inl (Sum.inl e) => Sum.inl (thetaSrc e)
    | Sum.inl (Sum.inr e) => Sum.inr (thetaSrc e)
    | Sum.inr v => Sum.inl v
  edgeTgt
    | Sum.inl (Sum.inl e) => Sum.inl (thetaTgt e)
    | Sum.inl (Sum.inr e) => Sum.inr (thetaTgt e)
    | Sum.inr v => Sum.inr v
  faceLen _ := 4
  faceLen_pos _ := by decide
  faceEdge := flipFaceEdge
  faceVert := flipFaceVert
  faceOrient := flipFaceOrient
  face_boundary_consistent f i := by
    fin_cases f <;> fin_cases i <;> exact ⟨rfl, rfl⟩

instance instDecFlipSideEdge (s : thetaFlippedComplex.FaceSide) (e : (Fin 3 ⊕ Fin 3) ⊕ Bool) :
    Decidable (thetaFlippedComplex.sideEdge s = e) :=
  thetaFlippedComplex.decE _ e

private def flipIsSourceEdge : (Fin 3 ⊕ Fin 3) ⊕ Bool → Prop
  | Sum.inl (Sum.inl _) => True
  | _ => False

private def flipIsTargetEdge : (Fin 3 ⊕ Fin 3) ⊕ Bool → Prop
  | Sum.inl (Sum.inr _) => True
  | _ => False

private def flipIsSourceVert : Bool ⊕ Bool → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

private def flipIsTargetVert : Bool ⊕ Bool → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

@[instance_reducible]
private def decFlipSourceEdge : DecidablePred flipIsSourceEdge
  | Sum.inl (Sum.inl _) => isTrue trivial
  | Sum.inl (Sum.inr _) => isFalse id
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decFlipTargetEdge : DecidablePred flipIsTargetEdge
  | Sum.inl (Sum.inl _) => isFalse id
  | Sum.inl (Sum.inr _) => isTrue trivial
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decFlipSourceVert : DecidablePred flipIsSourceVert
  | Sum.inl _ => isTrue trivial
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decFlipTargetVert : DecidablePred flipIsTargetVert
  | Sum.inl _ => isFalse id
  | Sum.inr _ => isTrue trivial

def thetaFlippedBoundary : CollaredBoundary thetaFlippedComplex where
  isSourceEdge := flipIsSourceEdge
  isTargetEdge := flipIsTargetEdge
  isSourceVert := flipIsSourceVert
  isTargetVert := flipIsTargetVert
  decSourceEdge := decFlipSourceEdge
  decTargetEdge := decFlipTargetEdge
  decSourceVert := decFlipSourceVert
  decTargetVert := decFlipTargetVert
  edges_disjoint e := by
    rcases e with (e | e) | v
    · exact fun ⟨_, h⟩ => h
    · exact fun ⟨h, _⟩ => h
    · exact fun ⟨h, _⟩ => h
  verts_disjoint v := by
    cases v
    · exact fun ⟨_, h⟩ => h
    · exact fun ⟨h, _⟩ => h
  source_edges_in_verts e he := by
    rcases e with (e | e) | v
    · exact ⟨trivial, trivial⟩
    · exact False.elim he
    · exact False.elim he
  target_edges_in_verts e he := by
    rcases e with (e | e) | v
    · exact False.elim he
    · exact ⟨trivial, trivial⟩
    · exact False.elim he
  free_unique_side e he := by
    rcases e with (e | e) | v
    · refine ⟨⟨e, (0 : Fin 4)⟩, by fin_cases e <;> rfl, ?_⟩
      rintro ⟨f, i⟩ hf
      fin_cases e <;> fin_cases f <;> fin_cases i <;>
        first | rfl | exact absurd hf (by decide)
    · refine ⟨⟨e, (2 : Fin 4)⟩, by fin_cases e <;> rfl, ?_⟩
      rintro ⟨f, i⟩ hf
      fin_cases e <;> fin_cases f <;> fin_cases i <;>
        first | rfl | exact absurd hf (by decide)
    · exact False.elim (he.elim id id)
  source_unique_collar v hv := by
    cases v with
    | inl v =>
      refine ⟨Sum.inr v, ⟨fun h => h.elim id id, Or.inl rfl⟩, ?_⟩
      rintro ((e | e) | w) ⟨hnf, hinc⟩
      · exact False.elim (hnf (Or.inl trivial))
      · exact False.elim (hnf (Or.inr trivial))
      · rcases hinc with h | h
        · exact congrArg Sum.inr (Sum.inl.inj h)
        · exact absurd h (by simp [thetaFlippedComplex])
    | inr _ => exact False.elim hv
  target_unique_collar v hv := by
    cases v with
    | inl _ => exact False.elim hv
    | inr v =>
      refine ⟨Sum.inr v, ⟨fun h => h.elim id id, Or.inr rfl⟩, ?_⟩
      rintro ((e | e) | w) ⟨hnf, hinc⟩
      · exact False.elim (hnf (Or.inl trivial))
      · exact False.elim (hnf (Or.inr trivial))
      · rcases hinc with h | h
        · exact absurd h (by simp [thetaFlippedComplex])
        · exact congrArg Sum.inr (Sum.inr.inj h)
  source_collar_dir v hv e hnf hinc := by
    cases v with
    | inl v =>
      rcases e with (e | e) | w
      · exact False.elim (hnf (Or.inl trivial))
      · exact False.elim (hnf (Or.inr trivial))
      · rcases hinc with h | h
        · exact ⟨h, by simp [thetaFlippedComplex]⟩
        · exact absurd h (by simp [thetaFlippedComplex])
    | inr _ => exact False.elim hv
  target_collar_dir v hv e hnf hinc := by
    cases v with
    | inl _ => exact False.elim hv
    | inr v =>
      rcases e with (e | e) | w
      · exact False.elim (hnf (Or.inl trivial))
      · exact False.elim (hnf (Or.inr trivial))
      · rcases hinc with h | h
        · exact absurd h (by simp [thetaFlippedComplex])
        · exact ⟨h, by simp [thetaFlippedComplex]⟩
  free_side_neighbors_nonfree s hs := by
    rcases s with ⟨f, i⟩
    fin_cases f <;> fin_cases i <;>
      first
      | exact ⟨fun h => h.elim id id, fun h => h.elim id id⟩
      | exact False.elim (hs.elim id id)
  collar_side_neighbor_free v hv t ht := by
    rcases t with ⟨f, i⟩
    constructor
    · intro hst
      fin_cases f <;> fin_cases i <;>
        first
        | exact Or.inl trivial
        | exact Or.inr trivial
        | exact False.elim (ht (Or.inl trivial))
        | exact False.elim (ht (Or.inr trivial))
    · intro hend
      fin_cases f <;> fin_cases i <;>
        first
        | exact Or.inl trivial
        | exact Or.inr trivial
        | exact False.elim (ht (Or.inl trivial))
        | exact False.elim (ht (Or.inr trivial))

private noncomputable def thetaFlippedRep :
    ∀ f : Fin 3, SU2 →* Matrix (Fin (thetaDim f)) (Fin (thetaDim f)) ℂ
  | ⟨0, _⟩ => dualRep su2FundRep
  | ⟨1, _⟩ => su2FundRep
  | ⟨2, _⟩ => su2AdjRep

private lemma flipFalse_out_unique (s : thetaFlippedComplex.OutSide (Sum.inr false)) :
    s = ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
  rcases s with ⟨⟨f, i⟩, h1, h2⟩
  fin_cases f <;> fin_cases i <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma flipFalse_in_cases (s : thetaFlippedComplex.InSide (Sum.inr false)) :
    s = ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ ∨ s = ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ := by
  rcases s with ⟨⟨f, i⟩, h1, h2⟩
  fin_cases f <;> fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma flipTrue_out_cases (s : thetaFlippedComplex.OutSide (Sum.inr true)) :
    s = ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ ∨ s = ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
  rcases s with ⟨⟨f, i⟩, h1, h2⟩
  fin_cases f <;> fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma flipTrue_in_unique (s : thetaFlippedComplex.InSide (Sum.inr true)) :
    s = ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ := by
  rcases s with ⟨⟨f, i⟩, h1, h2⟩
  fin_cases f <;> fin_cases i <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private def flipFalseOutEquiv :
    thetaFlippedComplex.EdgeOutIndex thetaDim (Sum.inr false) ≃ Fin 3 where
  toFun x := x ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩
  invFun k s := (flipFalse_out_unique s).symm ▸ k
  left_inv x := by
    funext s
    rw [flipFalse_out_unique s]
  right_inv _ := rfl

private def flipFalseInEquiv :
    thetaFlippedComplex.EdgeInIndex thetaDim (Sum.inr false) ≃ Fin 2 × Fin 2 where
  toFun y := (y ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩, y ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
  invFun p s :=
    if h : s = ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ then h ▸ p.1
    else ((flipFalse_in_cases s).resolve_left h).symm ▸ p.2
  left_inv y := by
    funext s
    rcases flipFalse_in_cases s with rfl | rfl
    · simp
    · have hne : (⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ : thetaFlippedComplex.InSide (Sum.inr false)) ≠
          ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ := by
        intro h
        have := congrArg (fun t => t.val.fst) h
        exact absurd this (by decide)
      simp [hne]
  right_inv p := by
    have hne : (⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ : thetaFlippedComplex.InSide (Sum.inr false)) ≠
        ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ := by
      intro h
      have := congrArg (fun t => t.val.fst) h
      exact absurd this (by decide)
    ext
    · simp
    · simp [hne]

private def flipTrueOutEquiv :
    thetaFlippedComplex.EdgeOutIndex thetaDim (Sum.inr true) ≃ Fin 2 × Fin 2 where
  toFun x := (x ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩, x ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
  invFun p s :=
    if h : s = ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ then h ▸ p.1
    else ((flipTrue_out_cases s).resolve_left h).symm ▸ p.2
  left_inv x := by
    funext s
    rcases flipTrue_out_cases s with rfl | rfl
    · simp
    · have hne : (⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ : thetaFlippedComplex.OutSide (Sum.inr true)) ≠
          ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
        intro h
        have := congrArg (fun t => t.val.fst) h
        exact absurd this (by decide)
      simp [hne]
  right_inv p := by
    have hne : (⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ : thetaFlippedComplex.OutSide (Sum.inr true)) ≠
        ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
      intro h
      have := congrArg (fun t => t.val.fst) h
      exact absurd this (by decide)
    ext
    · simp
    · simp [hne]

private def flipTrueInEquiv :
    thetaFlippedComplex.EdgeInIndex thetaDim (Sum.inr true) ≃ Fin 3 where
  toFun y := y ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩
  invFun k s := (flipTrue_in_unique s).symm ▸ k
  left_inv y := by
    funext s
    rw [flipTrue_in_unique s]
  right_inv _ := rfl

private lemma flipFalse_out_prod (f : thetaFlippedComplex.OutSide (Sum.inr false) → ℂ) :
    (∏ s : thetaFlippedComplex.OutSide (Sum.inr false), f s) =
      f ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
  rw [Finset.prod_eq_single ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩]
  · rintro ⟨⟨f, i⟩, h1, h2⟩ _ hne
    fin_cases f <;> fin_cases i <;>
      first | exact absurd rfl hne | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma flipFalse_in_prod (f : thetaFlippedComplex.InSide (Sum.inr false) → ℂ) :
    (∏ s : thetaFlippedComplex.InSide (Sum.inr false), f s) =
      f ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ * f ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ := by
  have hne : (⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ : thetaFlippedComplex.InSide (Sum.inr false)) ≠
      ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ :=
    fun h => absurd (congrArg (fun t => t.val.fst) h) (by decide)
  let sEquiv : thetaFlippedComplex.InSide (Sum.inr false) ≃ Bool :=
    { toFun := fun s => if s = ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ then true else false
      invFun := fun b => if b then ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩
        else ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩
      left_inv := fun s => by
        rcases flipFalse_in_cases s with rfl | rfl
        · simp
        · simp [hne]
      right_inv := fun b => by cases b <;> simp [hne] }
  rw [Fintype.prod_equiv sEquiv f
    (fun b => if b then f ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩
      else f ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) (fun s => by
    rcases flipFalse_in_cases s with rfl | rfl
    · simp [sEquiv]
    · simp [sEquiv, hne]), Fintype.prod_bool]
  simp

private lemma flipTrue_out_prod (f : thetaFlippedComplex.OutSide (Sum.inr true) → ℂ) :
    (∏ s : thetaFlippedComplex.OutSide (Sum.inr true), f s) =
      f ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ * f ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
  have hne : (⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ : thetaFlippedComplex.OutSide (Sum.inr true)) ≠
      ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ :=
    fun h => absurd (congrArg (fun t => t.val.fst) h) (by decide)
  let sEquiv : thetaFlippedComplex.OutSide (Sum.inr true) ≃ Bool :=
    { toFun := fun s => if s = ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ then true else false
      invFun := fun b => if b then ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩
        else ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩
      left_inv := fun s => by
        rcases flipTrue_out_cases s with rfl | rfl
        · simp
        · simp [hne]
      right_inv := fun b => by cases b <;> simp [hne] }
  rw [Fintype.prod_equiv sEquiv f
    (fun b => if b then f ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩
      else f ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) (fun s => by
    rcases flipTrue_out_cases s with rfl | rfl
    · simp [sEquiv]
    · simp [sEquiv, hne]), Fintype.prod_bool]
  simp

private lemma flipTrue_in_prod (f : thetaFlippedComplex.InSide (Sum.inr true) → ℂ) :
    (∏ s : thetaFlippedComplex.InSide (Sum.inr true), f s) =
      f ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ := by
  rw [Finset.prod_eq_single ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩]
  · rintro ⟨⟨f, i⟩, h1, h2⟩ _ hne
    fin_cases f <;> fin_cases i <;>
      first | exact absurd rfl hne | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · intro h
    exact absurd (Finset.mem_univ _) h

noncomputable def thetaFlippedFaceFoam : LabelledSpinFoam SU2 where
  complex := thetaFlippedComplex
  boundary := thetaFlippedBoundary
  faceDim := thetaDim
  faceRep := thetaFlippedRep
  edgeTensor e he :=
    match e, he with
    | Sum.inl (Sum.inl _), he => absurd (Or.inl trivial) he
    | Sum.inl (Sum.inr _), he => absurd (Or.inr trivial) he
    | Sum.inr false, _ => fun x y =>
        pauli (x ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
          (y ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
          (y ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
    | Sum.inr true, _ => fun x y =>
        (1 / 2 : ℂ) * pauli (y ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
          (x ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
          (x ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
  edgeIntertwiner e he := by
    rcases e with (e | e) | v
    · exact absurd (Or.inl trivial) he
    · exact absurd (Or.inr trivial) he
    · cases v
      · intro g x' y'
        have hsum :
            (∑ x : thetaFlippedComplex.EdgeOutIndex thetaDim (Sum.inr false),
              ∑ y : thetaFlippedComplex.EdgeInIndex thetaDim (Sum.inr false),
                (∏ s : thetaFlippedComplex.OutSide (Sum.inr false),
                    thetaFlippedRep s.val.fst g (x s) (x' s)) *
                  (∏ s : thetaFlippedComplex.InSide (Sum.inr false),
                    thetaFlippedRep s.val.fst g⁻¹ (y' s) (y s)) *
                  pauli (x ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) (y ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) (y ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)) =
            ∑ k : Fin 3, ∑ p : Fin 2 × Fin 2,
              su2AdjRep g k (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) *
                (g.val p.1 (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) p.2) *
                pauli k p.2 p.1 := by
          refine Fintype.sum_equiv flipFalseOutEquiv _ _ fun x => ?_
          refine Fintype.sum_equiv flipFalseInEquiv _ _ fun y => ?_
          rw [flipFalse_out_prod, flipFalse_in_prod]
          exact congrArg (· * pauli (x ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
              (y ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) (y ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩))
            (congrArg (su2AdjRep g (x ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
                (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) * ·)
              (congrArg (· * (g⁻¹).val (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
                  (y ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩))
                (dualRep_inv_apply su2FundRep g
                  (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
                  (y ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩))))
        rw [hsum]
        have hinner : ∀ k : Fin 3,
            (∑ p : Fin 2 × Fin 2,
              su2AdjRep g k (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) *
                (g.val p.1 (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) p.2) *
                pauli k p.2 p.1) =
            su2AdjRep g k (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) *
              ((g⁻¹).val * pauli k * g.val) (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) := by
          intro k
          rw [Fintype.sum_prod_type]
          calc
            ∑ a₀ : Fin 2, ∑ b₁ : Fin 2,
                su2AdjRep g k (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) *
                  (g.val a₀ (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) b₁) *
                  pauli k b₁ a₀
              = su2AdjRep g k (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) *
                  ∑ a₀ : Fin 2,
                    ((∑ b₁ : Fin 2, (g⁻¹).val (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) b₁ * pauli k b₁ a₀) *
                      g.val a₀ (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₀ _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b₁ _ => by ring
            _ = su2AdjRep g k (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) *
                  ((g⁻¹).val * pauli k * g.val) (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) := rfl
        simp_rw [hinner]
        exact conj_pauli_sum_eq g (x' ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
          (y' ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) (y' ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
      · intro g x' y'
        have hsum :
            (∑ x : thetaFlippedComplex.EdgeOutIndex thetaDim (Sum.inr true),
              ∑ y : thetaFlippedComplex.EdgeInIndex thetaDim (Sum.inr true),
                (∏ s : thetaFlippedComplex.OutSide (Sum.inr true),
                    thetaFlippedRep s.val.fst g (x s) (x' s)) *
                  (∏ s : thetaFlippedComplex.InSide (Sum.inr true),
                    thetaFlippedRep s.val.fst g⁻¹ (y' s) (y s)) *
                  ((1 / 2 : ℂ) * pauli (y ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
                    (x ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) (x ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩))) =
            ∑ p : Fin 2 × Fin 2, ∑ k : Fin 3,
              ((g⁻¹).val (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) p.1 * g.val p.2 (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)) *
                su2AdjRep g⁻¹ (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) k *
                ((1 / 2 : ℂ) * pauli k p.1 p.2) := by
          refine Fintype.sum_equiv flipTrueOutEquiv _ _ fun x => ?_
          refine Fintype.sum_equiv flipTrueInEquiv _ _ fun y => ?_
          rw [flipTrue_out_prod, flipTrue_in_prod]
          exact congrArg (· * ((1 / 2 : ℂ) * pauli (y ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
              (x ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) (x ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)))
            (congrArg (· * su2AdjRep g⁻¹ (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
                (y ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩))
              (congrArg (· * g.val (x ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
                  (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩))
                (dualRep_apply su2FundRep g
                  (x ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)
                  (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩))))
        rw [hsum, Finset.sum_comm]
        have hinner : ∀ k : Fin 3,
            (∑ p : Fin 2 × Fin 2,
              ((g⁻¹).val (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) p.1 * g.val p.2 (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)) *
                su2AdjRep g⁻¹ (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) k *
                ((1 / 2 : ℂ) * pauli k p.1 p.2)) =
            (1 / 2 : ℂ) * (su2AdjRep g k (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) *
              ((g⁻¹).val * pauli k * g.val) (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)) := by
          intro k
          have hsym : su2AdjRep g⁻¹ (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) k =
              su2AdjRep g k (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) := by
            have h4 : (pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * ((g⁻¹).val * pauli k * g.val)).trace =
                (pauli k * (g.val * pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val)).trace := by
              calc
                (pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * ((g⁻¹).val * pauli k * g.val)).trace
                  = ((pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val) * (pauli k * g.val)).trace := by
                    simp only [Matrix.mul_assoc]
                _ = ((pauli k * g.val) * (pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val)).trace :=
                    Matrix.trace_mul_comm _ _
                _ = (pauli k * (g.val * pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val)).trace := by
                    simp only [Matrix.mul_assoc]
            change (1 / 2 : ℂ) * (pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * ((g⁻¹).val * pauli k * ((g⁻¹)⁻¹).val)).trace =
              (1 / 2 : ℂ) * (pauli k * (g.val * pauli (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) * (g⁻¹).val)).trace
            rw [inv_inv, h4]
          rw [hsym, Fintype.sum_prod_type_right]
          calc
            ∑ a₁ : Fin 2, ∑ b₀ : Fin 2,
                ((g⁻¹).val (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) b₀ * g.val a₁ (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)) *
                  su2AdjRep g k (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) *
                  ((1 / 2 : ℂ) * pauli k b₀ a₁)
              = (1 / 2 : ℂ) * (su2AdjRep g k (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) *
                  ∑ a₁ : Fin 2,
                    ((∑ b₀ : Fin 2, (g⁻¹).val (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) b₀ * pauli k b₀ a₁) *
                      g.val a₁ (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩))) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₁ _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b₀ _ => by ring
            _ = (1 / 2 : ℂ) * (su2AdjRep g k (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩) *
                  ((g⁻¹).val * pauli k * g.val) (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)) := rfl
        simp_rw [hinner, ← Finset.mul_sum]
        rw [conj_pauli_sum_eq g (y' ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩)
          (x' ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩) (x' ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩)]

private theorem flip_uniqueFaceSide_source (e : Fin 3) :
    thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl e)) (Or.inl trivial) = ⟨e, (0 : Fin 4)⟩ :=
  (thetaFlippedBoundary.uniqueFaceSide_eq (e := Sum.inl (Sum.inl e)) (Or.inl trivial)
    (s := ⟨e, (0 : Fin 4)⟩) (by fin_cases e <;> rfl)).symm

private theorem flip_uniqueFaceSide_target (e : Fin 3) :
    thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr e)) (Or.inr trivial) = ⟨e, (2 : Fin 4)⟩ :=
  (thetaFlippedBoundary.uniqueFaceSide_eq (e := Sum.inl (Sum.inr e)) (Or.inr trivial)
    (s := ⟨e, (2 : Fin 4)⟩) (by fin_cases e <;> rfl)).symm

private theorem flip_collarEdge_source (v : Bool) :
    thetaFlippedBoundary.collarEdge .source ⟨Sum.inl v, trivial⟩ = Sum.inr v :=
  (thetaFlippedBoundary.collarEdge_unique (side := .source) (v := ⟨Sum.inl v, trivial⟩)
    (fun h => h.elim id id) (Or.inl rfl)).symm

private theorem flip_collarEdge_target (v : Bool) :
    thetaFlippedBoundary.collarEdge .target ⟨Sum.inr v, trivial⟩ = Sum.inr v :=
  (thetaFlippedBoundary.collarEdge_unique (side := .target) (v := ⟨Sum.inr v, trivial⟩)
    (fun h => h.elim id id) (Or.inr rfl)).symm

theorem thetaFlippedFaceFoam_source_flipped :
    ¬thetaFlippedFaceFoam.boundary.matchesSide .source ⟨Sum.inl (Sum.inl 0), trivial⟩ := by
  unfold CollaredBoundary.matchesSide
  change thetaFlippedComplex.sideOrient
      (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 0)) (Or.inl trivial)) ≠ .incoming
  rw [flip_uniqueFaceSide_source 0]
  decide

theorem thetaFlippedFaceFoam_target_flipped :
    ¬thetaFlippedFaceFoam.boundary.matchesSide .target ⟨Sum.inl (Sum.inr 0), trivial⟩ := by
  unfold CollaredBoundary.matchesSide
  change thetaFlippedComplex.sideOrient
      (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 0)) (Or.inr trivial)) ≠ .outgoing
  rw [flip_uniqueFaceSide_target 0]
  decide

private lemma flip_rep_cast_apply {f₁ f₂ : Fin 3} (h : f₁ = f₂)
    (ρ : ∀ f : Fin 3, SU2 →* Matrix (Fin (thetaDim f)) (Fin (thetaDim f)) ℂ)
    (g : SU2) (i j : Fin (thetaDim f₂)) :
    ρ f₁ g (Fin.cast (congrArg thetaDim h).symm i) (Fin.cast (congrArg thetaDim h).symm j) =
      ρ f₂ g i j := by
  subst h
  rfl

private lemma flip_edgeTensor_cast (v : Bool) (c : thetaFlippedComplex.Edge) (hc : c = Sum.inr v)
    (hnf : ¬thetaFlippedBoundary.isFree c)
    (x₁ : thetaFlippedComplex.EdgeOutIndex thetaDim c)
    (y₁ : thetaFlippedComplex.EdgeInIndex thetaDim c)
    (x₂ : thetaFlippedComplex.EdgeOutIndex thetaDim (Sum.inr v))
    (y₂ : thetaFlippedComplex.EdgeInIndex thetaDim (Sum.inr v))
    (hx : ∀ s : thetaFlippedComplex.OutSide (Sum.inr v),
      (x₁ ⟨s.val, hc.symm ▸ s.property.1, s.property.2⟩).val = (x₂ s).val)
    (hy : ∀ s : thetaFlippedComplex.InSide (Sum.inr v),
      (y₁ ⟨s.val, hc.symm ▸ s.property.1, s.property.2⟩).val = (y₂ s).val) :
    thetaFlippedFaceFoam.edgeTensor c hnf x₁ y₁ =
      thetaFlippedFaceFoam.edgeTensor (Sum.inr v) (fun h => h.elim id id) x₂ y₂ := by
  subst hc
  congr 1
  · funext s
    exact Fin.ext (hx s)
  · funext s
    exact Fin.ext (hy s)

noncomputable def thetaFlippedFaceFoam_source_iso :
    SpinNetworkIso thetaSpinNetwork thetaFlippedFaceFoam.sourceBoundary where
  eV :=
    { toFun := fun v => ⟨Sum.inl v, trivial⟩
      invFun := fun ⟨v, hv⟩ => match v, hv with | Sum.inl v, _ => v | Sum.inr _, h => False.elim h
      left_inv := fun _ => rfl
      right_inv := fun ⟨v, hv⟩ => by cases v with | inl _ => rfl | inr _ => exact False.elim hv }
  eE :=
    { toFun := fun e => ⟨Sum.inl (Sum.inl e), trivial⟩
      invFun := fun ⟨e, he⟩ =>
        match e, he with | Sum.inl (Sum.inl e), _ => e | Sum.inl (Sum.inr _), h => False.elim h | Sum.inr _, h => False.elim h
      left_inv := fun _ => rfl
      right_inv := fun ⟨e, he⟩ => by
        rcases e with (e | e) | v
        · rfl
        · exact False.elim he
        · exact False.elim he }
  map_src _ := rfl
  map_tgt _ := rfl
  map_dim e := congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_source e))
  map_rep e g i j := by
    have hside := flip_uniqueFaceSide_source e
    have hf : thetaFlippedBoundary.uniqueFace (Sum.inl (Sum.inl e)) (Or.inl trivial) = e :=
      congrArg Sigma.fst hside
    change thetaFlippedBoundary.bdryRep thetaDim thetaFlippedRep .source
      ⟨Sum.inl (Sum.inl e), trivial⟩ g _ _ = thetaRep e g i j
    unfold CollaredBoundary.bdryRep
    fin_cases e
    · have hnm : ¬thetaFlippedBoundary.matchesSide .source ⟨Sum.inl (Sum.inl 0), trivial⟩ :=
        thetaFlippedFaceFoam_source_flipped
      exact (congrArg (fun f : SU2 →* Matrix (Fin _) (Fin _) ℂ => f g (Fin.cast _ i) (Fin.cast _ j))
          (ite_eq_right hnm)).trans
        ((flip_rep_cast_apply hf (fun f => dualRep (thetaFlippedRep f)) g i j).trans
          (by change dualRep (dualRep su2FundRep) g i j = su2FundRep g i j; rw [dualRep_dualRep]))
    · have hm : thetaFlippedBoundary.matchesSide .source ⟨Sum.inl (Sum.inl 1), trivial⟩ := by
        change thetaFlippedComplex.sideOrient
          (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 1)) (Or.inl trivial)) = .incoming
        rw [flip_uniqueFaceSide_source 1]; rfl
      exact (congrArg (fun f : SU2 →* Matrix (Fin _) (Fin _) ℂ => f g (Fin.cast _ i) (Fin.cast _ j))
          (ite_eq_left hm)).trans
        (flip_rep_cast_apply hf thetaFlippedRep g i j)
    · have hm : thetaFlippedBoundary.matchesSide .source ⟨Sum.inl (Sum.inl 2), trivial⟩ := by
        change thetaFlippedComplex.sideOrient
          (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 2)) (Or.inl trivial)) = .incoming
        rw [flip_uniqueFaceSide_source 2]; rfl
      exact (congrArg (fun f : SU2 →* Matrix (Fin _) (Fin _) ℂ => f g (Fin.cast _ i) (Fin.cast _ j))
          (ite_eq_left hm)).trans
        (flip_rep_cast_apply hf thetaFlippedRep g i j)
  map_intertwiner v a b := by
    let v' : thetaFlippedBoundary.BdryVert .source := ⟨Sum.inl v, trivial⟩
    have hc : thetaFlippedBoundary.collarEdge .source v' = Sum.inr v := flip_collarEdge_source v
    have hli := (thetaFlippedBoundary.boundaryIndexEquiv thetaDim .source v').left_inv (a, b)
    cases v
    · refine flip_edgeTensor_cast false (thetaFlippedBoundary.collarEdge .source v') hc
        (thetaFlippedBoundary.collarEdge_nonfree .source v') _ _
        (flipFalseOutEquiv.symm (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_source 2)))
          (a ⟨⟨Sum.inl (Sum.inl 2), trivial⟩, rfl⟩)))
        (flipFalseInEquiv.symm
          (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_source 0)))
            (a ⟨⟨Sum.inl (Sum.inl 0), trivial⟩, rfl⟩),
           Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_source 1)))
            (b ⟨⟨Sum.inl (Sum.inl 1), trivial⟩, rfl⟩))) ?_ ?_
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        let e2 : {e : thetaFlippedBoundary.BdryEdge .source // thetaFlippedBoundary.bdrySrc .source e = v'} :=
          ⟨⟨Sum.inl (Sum.inl 2), trivial⟩, rfl⟩
        have hm2 : thetaFlippedBoundary.matchesSide .source e2.val := by
          unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_source 2]; rfl
        have hts : (thetaFlippedBoundary.outSideEquiv .source v').symm (Sum.inl ⟨e2, hm2⟩) =
            ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
          apply Subtype.ext
          change thetaFlippedComplex.prevSide
            (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 2)) (Or.inl trivial)) = ⟨(2 : Fin 3), (3 : Fin 4)⟩
          rw [flip_uniqueFaceSide_source 2]; rfl
        have ha2 := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e2)
        simp only [CollaredBoundary.boundaryIndexEquiv, hm2, ↓reduceDIte, Fin.val_cast] at ha2
        rw [hts] at ha2
        exact ha2
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        · let e0 : {e : thetaFlippedBoundary.BdryEdge .source // thetaFlippedBoundary.bdrySrc .source e = v'} :=
            ⟨⟨Sum.inl (Sum.inl 0), trivial⟩, rfl⟩
          have hnm0 : ¬thetaFlippedBoundary.matchesSide .source e0.val := thetaFlippedFaceFoam_source_flipped
          have hts : (thetaFlippedBoundary.inSideEquiv .source v').symm (Sum.inr ⟨e0, hnm0⟩) =
              ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.nextSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 0)) (Or.inl trivial)) = ⟨(0 : Fin 3), (1 : Fin 4)⟩
            rw [flip_uniqueFaceSide_source 0]; rfl
          have ha0 := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e0)
          simp only [CollaredBoundary.boundaryIndexEquiv, hnm0, ↓reduceDIte, Fin.val_cast] at ha0
          rw [hts] at ha0
          exact ha0
        · let e1 : {e : thetaFlippedBoundary.BdryEdge .source // thetaFlippedBoundary.bdryTgt .source e = v'} :=
            ⟨⟨Sum.inl (Sum.inl 1), trivial⟩, rfl⟩
          have hm1 : thetaFlippedBoundary.matchesSide .source e1.val := by
            unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_source 1]; rfl
          have hts : (thetaFlippedBoundary.inSideEquiv .source v').symm (Sum.inl ⟨e1, hm1⟩) =
              ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.nextSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 1)) (Or.inl trivial)) = ⟨(1 : Fin 3), (1 : Fin 4)⟩
            rw [flip_uniqueFaceSide_source 1]; rfl
          have hb1 := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e1)
          simp only [CollaredBoundary.boundaryIndexEquiv, hm1, ↓reduceDIte, Fin.val_cast] at hb1
          rw [hts] at hb1
          exact hb1
    · refine flip_edgeTensor_cast true (thetaFlippedBoundary.collarEdge .source v') hc
        (thetaFlippedBoundary.collarEdge_nonfree .source v') _ _
        (flipTrueOutEquiv.symm
          (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_source 0)))
            (b ⟨⟨Sum.inl (Sum.inl 0), trivial⟩, rfl⟩),
           Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_source 1)))
            (a ⟨⟨Sum.inl (Sum.inl 1), trivial⟩, rfl⟩)))
        (flipTrueInEquiv.symm (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_source 2)))
          (b ⟨⟨Sum.inl (Sum.inl 2), trivial⟩, rfl⟩))) ?_ ?_
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        · let e0 : {e : thetaFlippedBoundary.BdryEdge .source // thetaFlippedBoundary.bdryTgt .source e = v'} :=
            ⟨⟨Sum.inl (Sum.inl 0), trivial⟩, rfl⟩
          have hnm0 : ¬thetaFlippedBoundary.matchesSide .source e0.val := thetaFlippedFaceFoam_source_flipped
          have hts : (thetaFlippedBoundary.outSideEquiv .source v').symm (Sum.inr ⟨e0, hnm0⟩) =
              ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.prevSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 0)) (Or.inl trivial)) = ⟨(0 : Fin 3), (3 : Fin 4)⟩
            rw [flip_uniqueFaceSide_source 0]; rfl
          have hb0 := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e0)
          simp only [CollaredBoundary.boundaryIndexEquiv, hnm0, ↓reduceDIte, Fin.val_cast] at hb0
          rw [hts] at hb0
          exact hb0
        · let e1 : {e : thetaFlippedBoundary.BdryEdge .source // thetaFlippedBoundary.bdrySrc .source e = v'} :=
            ⟨⟨Sum.inl (Sum.inl 1), trivial⟩, rfl⟩
          have hm1 : thetaFlippedBoundary.matchesSide .source e1.val := by
            unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_source 1]; rfl
          have hts : (thetaFlippedBoundary.outSideEquiv .source v').symm (Sum.inl ⟨e1, hm1⟩) =
              ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.prevSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 1)) (Or.inl trivial)) = ⟨(1 : Fin 3), (3 : Fin 4)⟩
            rw [flip_uniqueFaceSide_source 1]; rfl
          have ha1 := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e1)
          simp only [CollaredBoundary.boundaryIndexEquiv, hm1, ↓reduceDIte, Fin.val_cast] at ha1
          rw [hts] at ha1
          exact ha1
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        let e2 : {e : thetaFlippedBoundary.BdryEdge .source // thetaFlippedBoundary.bdryTgt .source e = v'} :=
          ⟨⟨Sum.inl (Sum.inl 2), trivial⟩, rfl⟩
        have hm2 : thetaFlippedBoundary.matchesSide .source e2.val := by
          unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_source 2]; rfl
        have hts : (thetaFlippedBoundary.inSideEquiv .source v').symm (Sum.inl ⟨e2, hm2⟩) =
            ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
          apply Subtype.ext
          change thetaFlippedComplex.nextSide
            (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inl 2)) (Or.inl trivial)) = ⟨(2 : Fin 3), (1 : Fin 4)⟩
          rw [flip_uniqueFaceSide_source 2]; rfl
        have hb2 := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e2)
        simp only [CollaredBoundary.boundaryIndexEquiv, hm2, ↓reduceDIte, Fin.val_cast] at hb2
        rw [hts] at hb2
        exact hb2

noncomputable def thetaFlippedFaceFoam_target_iso :
    SpinNetworkIso thetaSpinNetwork thetaFlippedFaceFoam.targetBoundary where
  eV :=
    { toFun := fun v => ⟨Sum.inr v, trivial⟩
      invFun := fun ⟨v, hv⟩ => match v, hv with | Sum.inr v, _ => v | Sum.inl _, h => False.elim h
      left_inv := fun _ => rfl
      right_inv := fun ⟨v, hv⟩ => by cases v with | inl _ => exact False.elim hv | inr _ => rfl }
  eE :=
    { toFun := fun e => ⟨Sum.inl (Sum.inr e), trivial⟩
      invFun := fun ⟨e, he⟩ =>
        match e, he with | Sum.inl (Sum.inr e), _ => e | Sum.inl (Sum.inl _), h => False.elim h | Sum.inr _, h => False.elim h
      left_inv := fun _ => rfl
      right_inv := fun ⟨e, he⟩ => by
        rcases e with (e | e) | v
        · exact False.elim he
        · rfl
        · exact False.elim he }
  map_src _ := rfl
  map_tgt _ := rfl
  map_dim e := congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_target e))
  map_rep e g i j := by
    have hside := flip_uniqueFaceSide_target e
    have hf : thetaFlippedBoundary.uniqueFace (Sum.inl (Sum.inr e)) (Or.inr trivial) = e :=
      congrArg Sigma.fst hside
    change thetaFlippedBoundary.bdryRep thetaDim thetaFlippedRep .target
      ⟨Sum.inl (Sum.inr e), trivial⟩ g _ _ = thetaRep e g i j
    unfold CollaredBoundary.bdryRep
    fin_cases e
    · have hnm : ¬thetaFlippedBoundary.matchesSide .target ⟨Sum.inl (Sum.inr 0), trivial⟩ :=
        thetaFlippedFaceFoam_target_flipped
      exact (congrArg (fun f : SU2 →* Matrix (Fin _) (Fin _) ℂ => f g (Fin.cast _ i) (Fin.cast _ j))
          (ite_eq_right hnm)).trans
        ((flip_rep_cast_apply hf (fun f => dualRep (thetaFlippedRep f)) g i j).trans
          (by change dualRep (dualRep su2FundRep) g i j = su2FundRep g i j; rw [dualRep_dualRep]))
    · have hm : thetaFlippedBoundary.matchesSide .target ⟨Sum.inl (Sum.inr 1), trivial⟩ := by
        change thetaFlippedComplex.sideOrient
          (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 1)) (Or.inr trivial)) = .outgoing
        rw [flip_uniqueFaceSide_target 1]; rfl
      exact (congrArg (fun f : SU2 →* Matrix (Fin _) (Fin _) ℂ => f g (Fin.cast _ i) (Fin.cast _ j))
          (ite_eq_left hm)).trans
        (flip_rep_cast_apply hf thetaFlippedRep g i j)
    · have hm : thetaFlippedBoundary.matchesSide .target ⟨Sum.inl (Sum.inr 2), trivial⟩ := by
        change thetaFlippedComplex.sideOrient
          (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 2)) (Or.inr trivial)) = .outgoing
        rw [flip_uniqueFaceSide_target 2]; rfl
      exact (congrArg (fun f : SU2 →* Matrix (Fin _) (Fin _) ℂ => f g (Fin.cast _ i) (Fin.cast _ j))
          (ite_eq_left hm)).trans
        (flip_rep_cast_apply hf thetaFlippedRep g i j)
  map_intertwiner v a b := by
    let v' : thetaFlippedBoundary.BdryVert .target := ⟨Sum.inr v, trivial⟩
    have hc : thetaFlippedBoundary.collarEdge .target v' = Sum.inr v := flip_collarEdge_target v
    have hli := (thetaFlippedBoundary.boundaryIndexEquiv thetaDim .target v').left_inv (a, b)
    cases v
    · refine flip_edgeTensor_cast false (thetaFlippedBoundary.collarEdge .target v') hc
        (thetaFlippedBoundary.collarEdge_nonfree .target v') _ _
        (flipFalseOutEquiv.symm (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_target 2)))
          (a ⟨⟨Sum.inl (Sum.inr 2), trivial⟩, rfl⟩)))
        (flipFalseInEquiv.symm
          (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_target 0)))
            (a ⟨⟨Sum.inl (Sum.inr 0), trivial⟩, rfl⟩),
           Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_target 1)))
            (b ⟨⟨Sum.inl (Sum.inr 1), trivial⟩, rfl⟩))) ?_ ?_
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        let e2 : {e : thetaFlippedBoundary.BdryEdge .target // thetaFlippedBoundary.bdrySrc .target e = v'} :=
          ⟨⟨Sum.inl (Sum.inr 2), trivial⟩, rfl⟩
        have hm2 : thetaFlippedBoundary.matchesSide .target e2.val := by
          unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_target 2]; rfl
        have hts : (thetaFlippedBoundary.outSideEquiv .target v').symm (Sum.inl ⟨e2, hm2⟩) =
            ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
          apply Subtype.ext
          change thetaFlippedComplex.nextSide
            (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 2)) (Or.inr trivial)) = ⟨(2 : Fin 3), (3 : Fin 4)⟩
          rw [flip_uniqueFaceSide_target 2]; rfl
        have ha2 := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e2)
        simp only [CollaredBoundary.boundaryIndexEquiv, hm2, ↓reduceDIte, Fin.val_cast] at ha2
        rw [hts] at ha2
        exact ha2
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        · let e0 : {e : thetaFlippedBoundary.BdryEdge .target // thetaFlippedBoundary.bdrySrc .target e = v'} :=
            ⟨⟨Sum.inl (Sum.inr 0), trivial⟩, rfl⟩
          have hnm0 : ¬thetaFlippedBoundary.matchesSide .target e0.val := thetaFlippedFaceFoam_target_flipped
          have hts : (thetaFlippedBoundary.inSideEquiv .target v').symm (Sum.inr ⟨e0, hnm0⟩) =
              ⟨⟨(0 : Fin 3), (1 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.prevSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 0)) (Or.inr trivial)) = ⟨(0 : Fin 3), (1 : Fin 4)⟩
            rw [flip_uniqueFaceSide_target 0]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by decide)))
          have ha0 := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e0)
          simp only [CollaredBoundary.boundaryIndexEquiv, hnm0, ↓reduceDIte, Fin.val_cast] at ha0
          rw [hts] at ha0
          exact ha0
        · let e1 : {e : thetaFlippedBoundary.BdryEdge .target // thetaFlippedBoundary.bdryTgt .target e = v'} :=
            ⟨⟨Sum.inl (Sum.inr 1), trivial⟩, rfl⟩
          have hm1 : thetaFlippedBoundary.matchesSide .target e1.val := by
            unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_target 1]; rfl
          have hts : (thetaFlippedBoundary.inSideEquiv .target v').symm (Sum.inl ⟨e1, hm1⟩) =
              ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.prevSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 1)) (Or.inr trivial)) = ⟨(1 : Fin 3), (1 : Fin 4)⟩
            rw [flip_uniqueFaceSide_target 1]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by decide)))
          have hb1 := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e1)
          simp only [CollaredBoundary.boundaryIndexEquiv, hm1, ↓reduceDIte, Fin.val_cast] at hb1
          rw [hts] at hb1
          exact hb1
    · refine flip_edgeTensor_cast true (thetaFlippedBoundary.collarEdge .target v') hc
        (thetaFlippedBoundary.collarEdge_nonfree .target v') _ _
        (flipTrueOutEquiv.symm
          (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_target 0)))
            (b ⟨⟨Sum.inl (Sum.inr 0), trivial⟩, rfl⟩),
           Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_target 1)))
            (a ⟨⟨Sum.inl (Sum.inr 1), trivial⟩, rfl⟩)))
        (flipTrueInEquiv.symm (Fin.cast (congrArg thetaDim (congrArg Sigma.fst (flip_uniqueFaceSide_target 2)))
          (b ⟨⟨Sum.inl (Sum.inr 2), trivial⟩, rfl⟩))) ?_ ?_
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        · let e0 : {e : thetaFlippedBoundary.BdryEdge .target // thetaFlippedBoundary.bdryTgt .target e = v'} :=
            ⟨⟨Sum.inl (Sum.inr 0), trivial⟩, rfl⟩
          have hnm0 : ¬thetaFlippedBoundary.matchesSide .target e0.val := thetaFlippedFaceFoam_target_flipped
          have hts : (thetaFlippedBoundary.outSideEquiv .target v').symm (Sum.inr ⟨e0, hnm0⟩) =
              ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.nextSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 0)) (Or.inr trivial)) = ⟨(0 : Fin 3), (3 : Fin 4)⟩
            rw [flip_uniqueFaceSide_target 0]; rfl
          have hb0 := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e0)
          simp only [CollaredBoundary.boundaryIndexEquiv, hnm0, ↓reduceDIte, Fin.val_cast] at hb0
          rw [hts] at hb0
          exact hb0
        · let e1 : {e : thetaFlippedBoundary.BdryEdge .target // thetaFlippedBoundary.bdrySrc .target e = v'} :=
            ⟨⟨Sum.inl (Sum.inr 1), trivial⟩, rfl⟩
          have hm1 : thetaFlippedBoundary.matchesSide .target e1.val := by
            unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_target 1]; rfl
          have hts : (thetaFlippedBoundary.outSideEquiv .target v').symm (Sum.inl ⟨e1, hm1⟩) =
              ⟨⟨(1 : Fin 3), (3 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
            apply Subtype.ext
            change thetaFlippedComplex.nextSide
              (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 1)) (Or.inr trivial)) = ⟨(1 : Fin 3), (3 : Fin 4)⟩
            rw [flip_uniqueFaceSide_target 1]; rfl
          have ha1 := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e1)
          simp only [CollaredBoundary.boundaryIndexEquiv, hm1, ↓reduceDIte, Fin.val_cast] at ha1
          rw [hts] at ha1
          exact ha1
      · intro s
        rcases s with ⟨⟨f, i⟩, h1, h2⟩
        fin_cases f <;> fin_cases i <;>
        try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        let e2 : {e : thetaFlippedBoundary.BdryEdge .target // thetaFlippedBoundary.bdryTgt .target e = v'} :=
          ⟨⟨Sum.inl (Sum.inr 2), trivial⟩, rfl⟩
        have hm2 : thetaFlippedBoundary.matchesSide .target e2.val := by
          unfold CollaredBoundary.matchesSide; rw [flip_uniqueFaceSide_target 2]; rfl
        have hts : (thetaFlippedBoundary.inSideEquiv .target v').symm (Sum.inl ⟨e2, hm2⟩) =
            ⟨⟨(2 : Fin 3), (1 : Fin 4)⟩, hc.symm ▸ rfl, rfl⟩ := by
          apply Subtype.ext
          change thetaFlippedComplex.prevSide
            (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 2)) (Or.inr trivial)) = ⟨(2 : Fin 3), (1 : Fin 4)⟩
          rw [flip_uniqueFaceSide_target 2]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by decide)))
        have hb2 := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e2)
        simp only [CollaredBoundary.boundaryIndexEquiv, hm2, ↓reduceDIte, Fin.val_cast] at hb2
        rw [hts] at hb2
        exact hb2

theorem thetaFlippedFaceFoam_source_eval_one :
    thetaFlippedFaceFoam.sourceBoundary.eval (fun _ => 1) = 3 :=
  (thetaFlippedFaceFoam_source_iso.eval_eq _).trans thetaSpinNetwork_eval_one

theorem thetaFlippedFaceFoam_target_eval_one :
    thetaFlippedFaceFoam.targetBoundary.eval (fun _ => 1) = 3 :=
  (thetaFlippedFaceFoam_target_iso.eval_eq _).trans thetaSpinNetwork_eval_one

noncomputable def thetaFlippedToCylinderMatch :
    BoundaryMatch thetaFlippedFaceFoam thetaCylinderFoam :=
  matchOfIsos thetaFlippedFaceFoam_target_iso (cylinderSpinFoam_source_iso thetaSpinNetwork)

noncomputable def thetaMixedGluedFoam : LabelledSpinFoam SU2 :=
  thetaFlippedFaceFoam.glue thetaFlippedToCylinderMatch

theorem thetaMixedGluedFoam_source_eval_one :
    thetaMixedGluedFoam.sourceBoundary.eval (fun _ => 1) = 3 :=
  (LabelledSpinFoam.glue_source_eval _ _ _).trans thetaFlippedFaceFoam_source_eval_one

theorem thetaMixedGluedFoam_target_eval_one :
    thetaMixedGluedFoam.targetBoundary.eval (fun _ => 1) = 3 :=
  (LabelledSpinFoam.glue_target_eval _ _ _).trans thetaCylinderFoam_target_eval_one

theorem thetaMixedGluedFoam_seam0_same_orient :
    let e₀ : thetaFlippedFaceFoam.boundary.BdryEdge .target := ⟨Sum.inl (Sum.inr 0), trivial⟩
    thetaMixedGluedFoam.complex.sideOrient (Gluing.seamSide1 thetaFlippedToCylinderMatch e₀) = .incoming ∧
      thetaMixedGluedFoam.complex.sideOrient (Gluing.seamSide2 thetaFlippedToCylinderMatch e₀) = .incoming := by
  constructor
  · change thetaFlippedComplex.sideOrient
      (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 0)) (Or.inr trivial)) = .incoming
    rw [flip_uniqueFaceSide_target 0]
    rfl
  · change (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).sideOrient
      ((cylinderBoundary Bool (Fin 3) thetaSrc thetaTgt).uniqueFaceSide
        (Sum.inl (Sum.inl 0)) (Or.inl trivial)) = .incoming
    have hs : (cylinderBoundary Bool (Fin 3) thetaSrc thetaTgt).uniqueFaceSide
        (Sum.inl (Sum.inl 0)) (Or.inl trivial) = ⟨(0 : Fin 3), (0 : Fin 4)⟩ :=
      ((cylinderBoundary Bool (Fin 3) thetaSrc thetaTgt).uniqueFaceSide_eq
        (e := Sum.inl (Sum.inl 0)) (Or.inl trivial) (s := ⟨(0 : Fin 3), (0 : Fin 4)⟩) rfl).symm
    rw [hs]
    rfl

theorem thetaMixedGluedFoam_seam1_opp_orient :
    let e₁ : thetaFlippedFaceFoam.boundary.BdryEdge .target := ⟨Sum.inl (Sum.inr 1), trivial⟩
    thetaMixedGluedFoam.complex.sideOrient (Gluing.seamSide1 thetaFlippedToCylinderMatch e₁) = .outgoing ∧
      thetaMixedGluedFoam.complex.sideOrient (Gluing.seamSide2 thetaFlippedToCylinderMatch e₁) = .incoming := by
  constructor
  · change thetaFlippedComplex.sideOrient
      (thetaFlippedBoundary.uniqueFaceSide (Sum.inl (Sum.inr 1)) (Or.inr trivial)) = .outgoing
    rw [flip_uniqueFaceSide_target 1]
    rfl
  · change (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).sideOrient
      ((cylinderBoundary Bool (Fin 3) thetaSrc thetaTgt).uniqueFaceSide
        (Sum.inl (Sum.inl 1)) (Or.inl trivial)) = .incoming
    have hs : (cylinderBoundary Bool (Fin 3) thetaSrc thetaTgt).uniqueFaceSide
        (Sum.inl (Sum.inl 1)) (Or.inl trivial) = ⟨(1 : Fin 3), (0 : Fin 4)⟩ :=
      ((cylinderBoundary Bool (Fin 3) thetaSrc thetaTgt).uniqueFaceSide_eq
        (e := Sum.inl (Sum.inl 1)) (Or.inl trivial) (s := ⟨(1 : Fin 3), (0 : Fin 4)⟩) rfl).symm
    rw [hs]
    rfl

noncomputable def badThetaBdryTensor : ∀ v : Bool, VertexTensor thetaSrc thetaTgt thetaDim v
  | false => fun a b =>
      if (a ⟨0, rfl⟩).val = 0 ∧ (b ⟨1, rfl⟩).val = 0 ∧ (a ⟨2, rfl⟩).val = 2 then 1 else 0
  | true => thetaTensor true

private lemma su2AdjRep_su2RotJ (k : Fin 3) :
    su2AdjRep su2RotJ 2 k = if k = 2 then -1 else 0 := by
  have hinv : (su2RotJ⁻¹).val = !![(0 : ℂ), 1; -1, 0] := by
    rw [su2_inv_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2RotJ, Matrix.conjTranspose_apply]
  fin_cases k
  · change (1 / 2 : ℂ) * (pauli 2 * (su2RotJ.val * pauli 0 * (su2RotJ⁻¹).val)).trace = _
    rw [hinv]
    simp [pauli, su2RotJ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · change (1 / 2 : ℂ) * (pauli 2 * (su2RotJ.val * pauli 1 * (su2RotJ⁻¹).val)).trace = _
    rw [hinv]
    simp [pauli, su2RotJ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · change (1 / 2 : ℂ) * (pauli 2 * (su2RotJ.val * pauli 2 * (su2RotJ⁻¹).val)).trace = _
    rw [hinv]
    simp [pauli, su2RotJ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

theorem badThetaBdryTensor_not_isIntertwiner :
    ¬IsIntertwiner thetaSrc thetaTgt thetaDim thetaRep false (badThetaBdryTensor false) := by
  intro hint
  let a' : OutIndex thetaSrc thetaDim false := thetaFalseOutEquiv.symm (1, 2)
  let b' : InIndex thetaTgt thetaDim false := thetaFalseInEquiv.symm 1
  have h := hint su2RotJ a' b'
  have hsum :
      (∑ a : OutIndex thetaSrc thetaDim false, ∑ b : InIndex thetaTgt thetaDim false,
        (∏ e : {e : Fin 3 // thetaSrc e = false}, thetaRep e.val su2RotJ (a e) (a' e)) *
          (∏ e : {e : Fin 3 // thetaTgt e = false}, thetaRep e.val su2RotJ⁻¹ (b' e) (b e)) *
          badThetaBdryTensor false a b) =
      ∑ p : Fin 2 × Fin 3, ∑ b₁ : Fin 2,
        (su2RotJ.val p.1 1 * su2AdjRep su2RotJ p.2 2) *
          (su2RotJ⁻¹).val 1 b₁ * (if p.1.val = 0 ∧ b₁.val = 0 ∧ p.2.val = 2 then (1 : ℂ) else 0) := by
    refine Fintype.sum_equiv thetaFalseOutEquiv _ _ fun a => ?_
    refine Fintype.sum_equiv thetaFalseInEquiv _ _ fun b => ?_
    rw [thetaFalse_out_prod, thetaFalse_in_prod]
    rfl
  rw [hsum] at h
  have h1 :
      (∑ p : Fin 2 × Fin 3, ∑ b₁ : Fin 2,
        (su2RotJ.val p.1 1 * su2AdjRep su2RotJ p.2 2) *
          (su2RotJ⁻¹).val 1 b₁ * (if p.1.val = 0 ∧ b₁.val = 0 ∧ p.2.val = 2 then (1 : ℂ) else 0)) =
      (su2RotJ.val 0 1 * su2AdjRep su2RotJ 2 2) * (su2RotJ⁻¹).val 1 0 := by
    rw [Finset.sum_eq_single ((0 : Fin 2), (2 : Fin 3))]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp
      · intro b₁ _ hb1
        have hb1' : b₁.val ≠ 0 := fun hv => hb1 (Fin.ext hv)
        simp [hb1']
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · intro p _ hp
      refine Finset.sum_eq_zero fun b₁ _ => ?_
      by_cases hp1 : p.1.val = 0
      · have hp2 : p.2.val ≠ 2 := fun hp2 => hp (Prod.ext (Fin.ext hp1) (Fin.ext hp2))
        simp [hp2]
      · simp [hp1]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [h1] at h
  have hinv10 : (su2RotJ⁻¹).val 1 0 = -1 := by
    rw [su2_inv_eq_conjTranspose, Matrix.conjTranspose_apply]
    simp [su2RotJ]
  have hJ01 : su2RotJ.val 0 1 = -1 := by simp [su2RotJ]
  have hadj : su2AdjRep su2RotJ 2 2 = -1 := by simp [su2AdjRep_su2RotJ]
  have hrhs : badThetaBdryTensor false a' b' = 0 := by
    change (if (1 : Fin 2).val = 0 ∧ (1 : Fin 2).val = 0 ∧ (2 : Fin 3).val = 2 then (1 : ℂ) else 0) = 0
    simp
  rw [hJ01, hadj, hinv10, hrhs] at h
  norm_num at h

private lemma thetaCylFalse_out_cases
    (s : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).OutSide (Sum.inr false)) :
    s = ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ ∨ s = ⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
  rcases s with ⟨⟨f, i⟩, h1, h2⟩
  fin_cases f <;> fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma thetaCylFalse_in_unique
    (s : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).InSide (Sum.inr false)) :
    s = ⟨⟨(1 : Fin 3), (1 : Fin 4)⟩, rfl, rfl⟩ := by
  rcases s with ⟨⟨f, i⟩, h1, h2⟩
  fin_cases f <;> fin_cases i <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private def thetaCylFalseOutEquiv :
    (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).EdgeOutIndex thetaDim (Sum.inr false) ≃
      OutIndex thetaSrc thetaDim false where
  toFun x e := x ⟨⟨e.val, (3 : Fin 4)⟩, congrArg Sum.inr e.property, rfl⟩
  invFun a s :=
    if h : s = ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ then h ▸ a ⟨0, rfl⟩
    else ((thetaCylFalse_out_cases s).resolve_left h).symm ▸ a ⟨2, rfl⟩
  left_inv x := by
    funext s
    rcases thetaCylFalse_out_cases s with rfl | rfl
    · simp
    · have hne : (⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ :
          (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).OutSide (Sum.inr false)) ≠
          ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
        intro h
        have := congrArg (fun t => t.val.fst) h
        exact absurd this (by decide)
      simp [hne]
  right_inv a := by
    funext ⟨e, he⟩
    have hne : (⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ :
        (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).OutSide (Sum.inr false)) ≠
        ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ := by
      intro h
      have := congrArg (fun t => t.val.fst) h
      exact absurd this (by decide)
    fin_cases e
    · simp
    · exact absurd he (by decide)
    · simp [hne]

private def thetaCylFalseInEquiv :
    (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).EdgeInIndex thetaDim (Sum.inr false) ≃
      InIndex thetaTgt thetaDim false where
  toFun y e := y ⟨⟨e.val, (1 : Fin 4)⟩, congrArg Sum.inr e.property, rfl⟩
  invFun b s := (thetaCylFalse_in_unique s).symm ▸ b ⟨1, rfl⟩
  left_inv y := by
    funext s
    rw [thetaCylFalse_in_unique s]
  right_inv b := by
    funext ⟨e, he⟩
    fin_cases e
    · exact absurd he (by decide)
    · rfl
    · exact absurd he (by decide)

noncomputable def badThetaEdgeTensor :
    (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).EdgeTensor thetaDim (Sum.inr false) :=
  fun x y =>
    badThetaBdryTensor false (thetaCylFalseOutEquiv x) (thetaCylFalseInEquiv y)

theorem badThetaEdgeTensor_not_isEdgeIntertwiner :
    ¬(cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).IsEdgeIntertwiner
        thetaDim thetaRep (Sum.inr false) badThetaEdgeTensor := by
  intro hint
  apply badThetaBdryTensor_not_isIntertwiner
  intro g a' b'
  have h := hint g (thetaCylFalseOutEquiv.symm a') (thetaCylFalseInEquiv.symm b')
  have hsum :
      (∑ x : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).EdgeOutIndex thetaDim (Sum.inr false),
        ∑ y : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).EdgeInIndex thetaDim (Sum.inr false),
          (∏ s : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).OutSide (Sum.inr false),
              thetaRep s.val.fst g (x s) (thetaCylFalseOutEquiv.symm a' s)) *
            (∏ s : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).InSide (Sum.inr false),
              thetaRep s.val.fst g⁻¹ (thetaCylFalseInEquiv.symm b' s) (y s)) *
            badThetaEdgeTensor x y) =
      ∑ a : OutIndex thetaSrc thetaDim false, ∑ b : InIndex thetaTgt thetaDim false,
        (∏ e : {e : Fin 3 // thetaSrc e = false}, thetaRep e.val g (a e) (a' e)) *
          (∏ e : {e : Fin 3 // thetaTgt e = false}, thetaRep e.val g⁻¹ (b' e) (b e)) *
          badThetaBdryTensor false a b := by
    refine Fintype.sum_equiv thetaCylFalseOutEquiv _ _ fun x => ?_
    refine Fintype.sum_equiv thetaCylFalseInEquiv _ _ fun y => ?_
    let outE : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).OutSide (Sum.inr false) ≃
        {e : Fin 3 // thetaSrc e = false} :=
      { toFun := fun s => ⟨s.val.fst, by
          rcases thetaCylFalse_out_cases s with rfl | rfl <;> rfl⟩
        invFun := fun e => ⟨⟨e.val, (3 : Fin 4)⟩, congrArg Sum.inr e.property, rfl⟩
        left_inv := fun s => by
          rcases thetaCylFalse_out_cases s with rfl | rfl <;> rfl
        right_inv := fun _ => rfl }
    let inE : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).InSide (Sum.inr false) ≃
        {e : Fin 3 // thetaTgt e = false} :=
      { toFun := fun s => ⟨s.val.fst, by
          rw [thetaCylFalse_in_unique s]; rfl⟩
        invFun := fun e => ⟨⟨e.val, (1 : Fin 4)⟩, congrArg Sum.inr e.property, rfl⟩
        left_inv := fun s => by
          rw [thetaCylFalse_in_unique s]
        right_inv := fun _ => rfl }
    have h1 :
        (∏ s : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).OutSide (Sum.inr false),
            thetaRep s.val.fst g (x s) (thetaCylFalseOutEquiv.symm a' s)) =
        ∏ e : {e : Fin 3 // thetaSrc e = false},
            thetaRep e.val g (thetaCylFalseOutEquiv x e) (a' e) := by
      refine Fintype.prod_equiv outE _ _ fun s => ?_
      have hne : (⟨⟨(2 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ :
          (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).OutSide (Sum.inr false)) ≠
          ⟨⟨(0 : Fin 3), (3 : Fin 4)⟩, rfl, rfl⟩ :=
        fun h => absurd (congrArg (fun t => t.val.fst) h) (by decide)
      rcases thetaCylFalse_out_cases s with rfl | rfl
      · simp [outE, thetaCylFalseOutEquiv]
      · simp [outE, thetaCylFalseOutEquiv, hne]
    have h2 :
        (∏ s : (cylinderComplex Bool (Fin 3) thetaSrc thetaTgt).InSide (Sum.inr false),
            thetaRep s.val.fst g⁻¹ (thetaCylFalseInEquiv.symm b' s) (y s)) =
        ∏ e : {e : Fin 3 // thetaTgt e = false},
            thetaRep e.val g⁻¹ (b' e) (thetaCylFalseInEquiv y e) := by
      refine Fintype.prod_equiv inE _ _ fun s => ?_
      rw [thetaCylFalse_in_unique s]
      rfl
    rw [h1, h2]
    rfl
  rw [hsum] at h
  have hrhs : badThetaEdgeTensor (thetaCylFalseOutEquiv.symm a')
      (thetaCylFalseInEquiv.symm b') = badThetaBdryTensor false a' b' := by
    unfold badThetaEdgeTensor
    rw [thetaCylFalseOutEquiv.apply_symm_apply, thetaCylFalseInEquiv.apply_symm_apply]
  exact h.trans hrhs

private lemma edgeIntertwiner_of_cast {K : OrientedTwoComplex} {G : Type*} [Group G]
    {d : K.Face → ℕ} {ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ}
    {e₁ e₂ : K.Edge} (h : e₁ = e₂) (ι : K.EdgeTensor d e₂)
    (hE : K.IsEdgeIntertwiner d ρ e₁ (h.symm ▸ ι)) :
    K.IsEdgeIntertwiner d ρ e₂ ι := by
  subst h
  exact hE

theorem badThetaEdgeTensor_inducedBdry_not_isIntertwiner :
    let B := cylinderBoundary Bool (Fin 3) thetaSrc thetaTgt
    let v : B.BdryVert .source := ⟨Sum.inl false, trivial⟩
    let hc : B.collarEdge .source v = Sum.inr false :=
      (B.collarEdge_unique (side := .source) (v := v) (fun h => h.elim id id) (Or.inl rfl)).symm
    ¬IsIntertwiner (B.bdrySrc .source) (B.bdryTgt .source) (B.bdryDim thetaDim .source)
        (B.bdryRep thetaDim thetaRep .source) v
        (B.inducedBdryTensor thetaDim .source v (hc.symm ▸ badThetaEdgeTensor)) := by
  intro B v hc hint
  have hE := (B.inducedBdryTensor_isIntertwiner_iff thetaDim thetaRep .source v
    (hc.symm ▸ badThetaEdgeTensor)).mp hint
  exact badThetaEdgeTensor_not_isEdgeIntertwiner (edgeIntertwiner_of_cast hc badThetaEdgeTensor hE)

def badThetaHolonomy : Fin 3 → SU2
  | ⟨0, _⟩ => su2DiagI
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

def badThetaGauge : Bool → SU2
  | false => su2RotJ
  | true => 1

theorem badTheta_eval_holonomy :
    spinNetworkFunction thetaSrc thetaTgt thetaDim thetaRep badThetaBdryTensor badThetaHolonomy =
      Complex.I / 2 := by
  unfold spinNetworkFunction
  have hsum :
      (∑ a : ∀ e : Fin 3, Fin (thetaDim e), ∑ b : ∀ e : Fin 3, Fin (thetaDim e),
        (∏ e : Fin 3, thetaRep e (badThetaHolonomy e) (a e) (b e)) *
          (∏ v : Bool, badThetaBdryTensor v (fun e => a e.val) (fun e => b e.val))) =
      ∑ p : Fin 2 × Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 2 × Fin 3,
        (su2DiagI.val p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2.1 q.2.1 *
          (1 : Matrix (Fin 3) (Fin 3) ℂ) p.2.2 q.2.2) *
          (((1 / 2 : ℂ) * pauli q.2.2 q.1 p.2.1) *
            (if p.1.val = 0 ∧ q.2.1.val = 0 ∧ p.2.2.val = 2 then (1 : ℂ) else 0)) := by
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun a => ?_
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun b => ?_
    rw [Fin.prod_univ_three, Fintype.prod_bool]
    simp only [badThetaHolonomy, map_one]
    rfl
  rw [hsum]
  rw [Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2), (2 : Fin 3))]
  · rw [Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2), (2 : Fin 3))]
    · simp [su2DiagI, pauli]
      ring
    · intro q _ hne
      rcases q with ⟨q1, q2, q3⟩
      fin_cases q1 <;> fin_cases q2 <;> fin_cases q3 <;>
        first | exact absurd rfl hne | simp [su2DiagI, Matrix.one_apply]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro p _ hne
    refine Finset.sum_eq_zero fun q _ => ?_
    rcases p with ⟨p1, p2, p3⟩
    rcases q with ⟨q1, q2, q3⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases p3 <;>
      first | exact absurd rfl hne | (fin_cases q2 <;> simp [Matrix.one_apply])
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem badTheta_eval_gaugeTransform :
    spinNetworkFunction thetaSrc thetaTgt thetaDim thetaRep badThetaBdryTensor
        (gaugeTransform thetaSrc thetaTgt badThetaGauge badThetaHolonomy) =
      -(Complex.I / 2) := by
  unfold spinNetworkFunction
  have hg0 : gaugeTransform thetaSrc thetaTgt badThetaGauge badThetaHolonomy 0 =
      su2RotJ * su2DiagI := by
    simp [gaugeTransform, thetaSrc, thetaTgt, badThetaGauge, badThetaHolonomy]
  have hg1 : gaugeTransform thetaSrc thetaTgt badThetaGauge badThetaHolonomy 1 =
      su2RotJ⁻¹ := by
    simp [gaugeTransform, thetaSrc, thetaTgt, badThetaGauge, badThetaHolonomy]
  have hg2 : gaugeTransform thetaSrc thetaTgt badThetaGauge badThetaHolonomy 2 =
      su2RotJ := by
    simp [gaugeTransform, thetaSrc, thetaTgt, badThetaGauge, badThetaHolonomy]
  have hsum :
      (∑ a : ∀ e : Fin 3, Fin (thetaDim e), ∑ b : ∀ e : Fin 3, Fin (thetaDim e),
        (∏ e : Fin 3, thetaRep e (gaugeTransform thetaSrc thetaTgt badThetaGauge badThetaHolonomy e)
            (a e) (b e)) *
          (∏ v : Bool, badThetaBdryTensor v (fun e => a e.val) (fun e => b e.val))) =
      ∑ p : Fin 2 × Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 2 × Fin 3,
        ((su2RotJ * su2DiagI).val p.1 q.1 * (su2RotJ⁻¹).val p.2.1 q.2.1 *
          su2AdjRep su2RotJ p.2.2 q.2.2) *
          (((1 / 2 : ℂ) * pauli q.2.2 q.1 p.2.1) *
            (if p.1.val = 0 ∧ q.2.1.val = 0 ∧ p.2.2.val = 2 then (1 : ℂ) else 0)) := by
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun a => ?_
    refine Fintype.sum_equiv thetaIdxEquiv _ _ fun b => ?_
    rw [Fin.prod_univ_three, Fintype.prod_bool, hg0, hg1, hg2]
    rfl
  rw [hsum]
  have hJinv : (su2RotJ⁻¹).val = !![(0 : ℂ), 1; -1, 0] := by
    rw [su2_inv_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2RotJ, Matrix.conjTranspose_apply]
  have hJI : (su2RotJ * su2DiagI).val = !![(0 : ℂ), Complex.I; Complex.I, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2RotJ, su2DiagI, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Finset.sum_eq_single ((0 : Fin 2), (1 : Fin 2), (2 : Fin 3))]
  · rw [Finset.sum_eq_single ((1 : Fin 2), (0 : Fin 2), (2 : Fin 3))]
    · rw [hJI, hJinv, su2AdjRep_su2RotJ]
      simp [pauli]
      ring
    · intro q _ hne
      rcases q with ⟨q1, q2, q3⟩
      fin_cases q1 <;> fin_cases q2 <;> fin_cases q3 <;>
        first
        | exact absurd rfl hne
        | (rw [hJI, hJinv, su2AdjRep_su2RotJ]; simp)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro p _ hne
    refine Finset.sum_eq_zero fun q _ => ?_
    rcases p with ⟨p1, p2, p3⟩
    rcases q with ⟨q1, q2, q3⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases p3 <;>
      first
      | exact absurd rfl hne
      | (fin_cases q2 <;> (rw [hJinv]; simp))
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem badTheta_breaks_gaugeInvariance :
    spinNetworkFunction thetaSrc thetaTgt thetaDim thetaRep badThetaBdryTensor
        (gaugeTransform thetaSrc thetaTgt badThetaGauge badThetaHolonomy) ≠
      spinNetworkFunction thetaSrc thetaTgt thetaDim thetaRep badThetaBdryTensor
        badThetaHolonomy := by
  rw [badTheta_eval_gaugeTransform, badTheta_eval_holonomy]
  intro h
  have hI : Complex.I = 0 := by
    have h2 : Complex.I / 2 + Complex.I / 2 = 0 := by
      calc
        Complex.I / 2 + Complex.I / 2 = -(Complex.I / 2) + Complex.I / 2 :=
          congrArg (· + Complex.I / 2) h.symm
        _ = 0 := neg_add_cancel _
    calc
      Complex.I = Complex.I / 2 + Complex.I / 2 := by ring
      _ = 0 := h2
  exact Complex.I_ne_zero hI

assert_pure_kernel loopSpinNetwork_eval
assert_pure_kernel loopCylinderFoam_source_eval
assert_pure_kernel loopCylinderFoam_target_eval
assert_pure_kernel loopCylinderFoam_unit_amplitude
assert_pure_kernel loopGluedFoam_source_eval
assert_pure_kernel loopGluedFoam_target_eval
assert_pure_kernel su2_nonabelian
assert_pure_kernel su2FundRep_unitary
assert_pure_kernel su2AdjRep_unitary
assert_pure_kernel thetaSpinNetwork_eval_one
assert_pure_kernel thetaSpinNetwork_eval_diag
assert_pure_kernel thetaCylinderFoam_source_eval_one
assert_pure_kernel thetaCylinderFoam_source_eval_diag_gaugeTransform
assert_pure_kernel thetaCylinderFoam_target_eval_one
assert_pure_kernel thetaCylinderFoam_full_eval_one
assert_pure_kernel thetaGluedFoam_face_count
assert_pure_kernel thetaGluedFoam_source_eval_one
assert_pure_kernel thetaGluedFoam_target_eval_one
assert_pure_kernel thetaFlippedFaceFoam_source_flipped
assert_pure_kernel thetaFlippedFaceFoam_target_flipped
assert_pure_kernel thetaFlippedFaceFoam_source_eval_one
assert_pure_kernel thetaFlippedFaceFoam_target_eval_one
assert_pure_kernel thetaMixedGluedFoam_source_eval_one
assert_pure_kernel thetaMixedGluedFoam_target_eval_one
assert_pure_kernel thetaMixedGluedFoam_seam0_same_orient
assert_pure_kernel thetaMixedGluedFoam_seam1_opp_orient
assert_pure_kernel badThetaBdryTensor_not_isIntertwiner
assert_pure_kernel badThetaEdgeTensor_not_isEdgeIntertwiner
assert_pure_kernel badThetaEdgeTensor_inducedBdry_not_isIntertwiner
assert_pure_kernel badTheta_eval_holonomy
assert_pure_kernel badTheta_eval_gaugeTransform
assert_pure_kernel badTheta_breaks_gaugeInvariance
assert_no_sorry loopCylinderFoam_source_eval
assert_no_sorry thetaSpinNetwork_eval_one
assert_no_sorry thetaSpinNetwork_eval_diag
assert_no_sorry thetaCylinderFoam_source_eval_diag_gaugeTransform
assert_no_sorry thetaCylinderFoam_full_eval_one
assert_no_sorry thetaFlippedFaceFoam_source_eval_one
assert_no_sorry thetaMixedGluedFoam_source_eval_one
assert_no_sorry thetaMixedGluedFoam_seam0_same_orient
assert_no_sorry badThetaBdryTensor_not_isIntertwiner
assert_no_sorry badThetaEdgeTensor_not_isEdgeIntertwiner
assert_no_sorry badThetaEdgeTensor_inducedBdry_not_isIntertwiner
assert_no_sorry badTheta_breaks_gaugeInvariance

end PhysProof.Pregeometry.SpinfoamBoundary.Examples
