import PhysProof.Targets.Grid.GridThreeBoxClusterOperatorAccess
import PhysProof.Physics.Quantum.GridLocalOperator
import PhysProof.Util.AssertPureKernel

/-! Regional Knill–Laflamme conditions on the coherent cluster code — For the actual two-dimensional code spanned by the coherent plus and minus vectors on the 3×3 grid. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState

private abbrev p := threeBoxClusterCoherentPlus
private abbrev m := threeBoxClusterCoherentMinus

def threeBoxClusterCodeSpace : Submodule ℂ (State 3 2) :=
  Submodule.span ℂ {threeBoxClusterCoherentPlus, threeBoxClusterCoherentMinus}

def threeBoxClusterKnillLaflamme {ι : Type*} (K : ι → Operator 3 2) : Prop :=
  ∃ c : ι → ι → ℂ, ∀ i j,
    threeBoxClusterCodeCompression ((K i)ᴴ * K j) = c i j • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private theorem inner_pm : inner ℂ p m = 0 := threeBoxClusterCoherent_norm_orthogonal.2.2
private theorem inner_mp : inner ℂ m p = 0 := by
  rw [← inner_conj_symm, inner_pm]
  simp
private theorem inner_pp : inner ℂ p p = 1 := by
  simp [inner_self_eq_norm_sq_to_K, p, threeBoxClusterCoherent_norm_orthogonal.1]
private theorem inner_mm : inner ℂ m m = 1 := by
  simp [inner_self_eq_norm_sq_to_K, m, threeBoxClusterCoherent_norm_orthogonal.2.1]

theorem threeBoxClusterCodeCompression_eq_smul_one_iff (T : Operator 3 2) (c : ℂ) :
    threeBoxClusterCodeCompression T = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) ↔
      ∀ φ ∈ threeBoxClusterCodeSpace, ∀ ψ ∈ threeBoxClusterCodeSpace,
        inner ℂ φ (asMap T ψ) = c * inner ℂ φ ψ := by
  constructor
  · intro h φ hφ ψ hψ
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hφ
    obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.mp hψ
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    simp [threeBoxClusterCodeCompression] at e00 e01 e10 e11
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, e00, e01, e10, e11, inner_pm, inner_mp, inner_pp, inner_mm]
    ring
  · intro h
    have hp : p ∈ threeBoxClusterCodeSpace := Submodule.subset_span (by simp)
    have hm : m ∈ threeBoxClusterCodeSpace := Submodule.subset_span (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeBoxClusterCodeCompression, h _ hp _ hp, h _ hp _ hm, h _ hm _ hp,
        h _ hm _ hm, inner_pm, inner_mp, threeBoxClusterCoherent_norm_orthogonal.1,
        threeBoxClusterCoherent_norm_orthogonal.2.1]

theorem threeBoxClusterKnillLaflamme_iff_codeSpace {ι : Type*} (K : ι → Operator 3 2) :
    threeBoxClusterKnillLaflamme K ↔ ∃ c : ι → ι → ℂ, ∀ i j,
      ∀ φ ∈ threeBoxClusterCodeSpace, ∀ ψ ∈ threeBoxClusterCodeSpace,
        inner ℂ φ (asMap ((K i)ᴴ * K j) ψ) = c i j * inner ℂ φ ψ := by
  simp only [threeBoxClusterKnillLaflamme, threeBoxClusterCodeCompression_eq_smul_one_iff]

theorem threeBoxCluster_compression_scalar_of_not_eligible {T : Operator 3 2}
    {A : Finset (Vertex 3)} (hT : SupportedOn T A)
    (hA : ¬ ((1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A))) :
    threeBoxClusterCodeCompression T =
      threeBoxClusterCodeCompression T 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hc := threeBoxCluster_supported_compression_constraints hT
  obtain ⟨h01, h10⟩ := hc.1 fun h => hA (Or.inl h.1)
  have hd := hc.2 hA
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simpa using h01
  · simpa using h10
  · simpa using hd.symm

theorem threeBoxCluster_kl_scalar_of_not_eligible {ι : Type*} {A : Finset (Vertex 3)}
    (K : ι → Operator 3 2) (hK : ∀ i, SupportedOn (K i) A)
    (hA : ¬ ((1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A))) (i j : ι) :
    threeBoxClusterCodeCompression ((K i)ᴴ * K j) =
      threeBoxClusterCodeCompression ((K i)ᴴ * K j) 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  threeBoxCluster_compression_scalar_of_not_eligible ((hK i).conjTranspose.mul (hK j)) hA

theorem threeBoxCluster_knillLaflamme_of_not_eligible {ι : Type*} {A : Finset (Vertex 3)}
    (K : ι → Operator 3 2) (hK : ∀ i, SupportedOn (K i) A)
    (hA : ¬ ((1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A))) :
    threeBoxClusterKnillLaflamme K :=
  ⟨fun i j => threeBoxClusterCodeCompression ((K i)ᴴ * K j) 0 0,
    threeBoxCluster_kl_scalar_of_not_eligible K hK hA⟩

private theorem op_smul (z : ℂ) (T : Operator 3 2) (ψ : State 3 2) :
    asMap (z • T) ψ = z • asMap T ψ := by simp [asMap]
private theorem op_one (ψ : State 3 2) : asMap (1 : Operator 3 2) ψ = ψ := by simp [asMap]

private theorem compression_one : threeBoxClusterCodeCompression 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [threeBoxClusterCodeCompression, op_one, inner_pm, inner_mp,
      threeBoxClusterCoherent_norm_orthogonal.1, threeBoxClusterCoherent_norm_orthogonal.2.1]

private theorem gate_unitary (g : LocalGate 3 2) :
    (liftLocal g.support g.unitary.val)ᴴ * liftLocal g.support g.unitary.val = 1 := by
  rw [← liftLocal_conjTranspose, ← liftLocal_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp g.unitary.2, liftLocal_one]

private theorem gate_supported (g : LocalGate 3 2) :
    SupportedOn (liftLocal g.support g.unitary.val) g.support := ⟨_, rfl⟩

private theorem supported_scalar (A : Finset (Vertex 3)) (z : ℂ) :
    SupportedOn (z • (1 : Operator 3 2)) A :=
  ⟨z • 1, by rw [liftLocal_smul, liftLocal_one]⟩

private theorem supported_smul {T : Operator 3 2} {A : Finset (Vertex 3)}
    (hT : SupportedOn T A) (z : ℂ) : SupportedOn (z • T) A := by
  obtain ⟨a, rfl⟩ := hT
  exact ⟨z • a, (liftLocal_smul A z a).symm⟩

private def r : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

private theorem r_mul_star_r : r * star r = 1 / 2 := by
  change r * (starRingEnd ℂ) r = 1 / 2
  rw [r, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

def threeBoxClusterDephasingKraus (g : LocalGate 3 2) : Fin 2 → Operator 3 2 :=
  ![(Real.sqrt (1 / 2 : ℝ) : ℂ) • 1,
    (Real.sqrt (1 / 2 : ℝ) : ℂ) • liftLocal g.support g.unitary.val]

private theorem kraus_zero (g : LocalGate 3 2) :
    threeBoxClusterDephasingKraus g 0 = r • 1 := rfl
private theorem kraus_one (g : LocalGate 3 2) :
    threeBoxClusterDephasingKraus g 1 = r • liftLocal g.support g.unitary.val := rfl

theorem threeBoxClusterDephasingKraus_tracePreserving (g : LocalGate 3 2) :
    ∑ i, (threeBoxClusterDephasingKraus g i)ᴴ * threeBoxClusterDephasingKraus g i = 1 := by
  rw [Fin.sum_univ_two, kraus_zero, kraus_one]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, gate_unitary, r_mul_star_r]
  rw [← add_smul]
  norm_num

theorem threeBoxClusterDephasingKraus_supported (g : LocalGate 3 2) {A : Finset (Vertex 3)}
    (hA : g.support ⊆ A) (i : Fin 2) : SupportedOn (threeBoxClusterDephasingKraus g i) A := by
  fin_cases i
  · exact supported_scalar A r
  · exact supported_smul ((gate_supported g).mono hA) r

private theorem cross_eq (g : LocalGate 3 2) :
    (threeBoxClusterDephasingKraus g 0)ᴴ * threeBoxClusterDephasingKraus g 1 =
      (1 / 2 : ℂ) • liftLocal g.support g.unitary.val := by
  rw [kraus_zero, kraus_one]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, r_mul_star_r]

theorem threeBoxClusterDephasingKraus_not_knillLaflamme (g : LocalGate 3 2)
    (hp : g.apply threeBoxClusterCoherentPlus = threeBoxClusterCoherentPlus)
    (hm : g.apply threeBoxClusterCoherentMinus = -threeBoxClusterCoherentMinus) :
    ¬ threeBoxClusterKnillLaflamme (threeBoxClusterDephasingKraus g) := by
  rintro ⟨c, hc⟩
  have h := hc 0 1
  rw [cross_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  change asMap (liftLocal g.support g.unitary.val) p = p at hp
  change asMap (liftLocal g.support g.unitary.val) m = -m at hm
  simp only [threeBoxClusterCodeCompression, op_smul, hp, hm, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, inner_smul_right, inner_neg_right, inner_pp, inner_mm] at h00 h11
  rw [← h00] at h11
  norm_num at h11

theorem threeBoxCluster_not_knillLaflamme_of_eligible {A : Finset (Vertex 3)}
    (hA : (1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A)) :
    ∃ K : Fin 2 → Operator 3 2, (∀ i, SupportedOn (K i) A) ∧
      ∑ i, (K i)ᴴ * K i = 1 ∧ ¬ threeBoxClusterKnillLaflamme K := by
  obtain ⟨g, hgA, hp, hm⟩ := (threeBoxClusterLogicalZGate_exists_iff A).mpr hA
  exact ⟨threeBoxClusterDephasingKraus g, threeBoxClusterDephasingKraus_supported g hgA,
    threeBoxClusterDephasingKraus_tracePreserving g,
    threeBoxClusterDephasingKraus_not_knillLaflamme g hp hm⟩

theorem threeBoxCluster_region_kl_iff (A : Finset (Vertex 3)) :
    (∀ (ι : Type) [Fintype ι] (K : ι → Operator 3 2), (∀ i, SupportedOn (K i) A) →
      ∑ i, (K i)ᴴ * K i = 1 → threeBoxClusterKnillLaflamme K) ↔
    ¬ ((1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A)) := by
  constructor
  · intro h hA
    obtain ⟨K, hK, htp, hnot⟩ := threeBoxCluster_not_knillLaflamme_of_eligible hA
    exact hnot (h (Fin 2) K hK htp)
  · intro hA ι _ K hK _
    exact threeBoxCluster_knillLaflamme_of_not_eligible K hK hA

private abbrev H : Finset (Vertex 3) := {(0, 1)}

private def hPhase : RegionConfiguration 2 H → ℂ :=
  fun x => if x ⟨(0, 1), by decide⟩ = 0 then 1 else -1

private theorem hPhase_unitary : Matrix.diagonal hPhase ∈
    Matrix.unitaryGroup (RegionConfiguration 2 H) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases hx : x ⟨(0, 1), by decide⟩ = 0 <;> simp [hPhase, hx]
  · simp [hxy]

private def hGate : LocalGate 3 2 where
  support := {(0, 1)}
  unitary := ⟨Matrix.diagonal hPhase, hPhase_unitary⟩

private def idGate : LocalGate 3 2 where
  support := ∅
  unitary := 1

example : (∀ i, SupportedOn (threeBoxClusterDephasingKraus hGate i) {(0, 1)}) ∧
    ∑ i, (threeBoxClusterDephasingKraus hGate i)ᴴ * threeBoxClusterDephasingKraus hGate i = 1 ∧
    threeBoxClusterKnillLaflamme (threeBoxClusterDephasingKraus hGate) :=
  ⟨threeBoxClusterDephasingKraus_supported hGate le_rfl,
    threeBoxClusterDephasingKraus_tracePreserving hGate,
    threeBoxCluster_knillLaflamme_of_not_eligible _
      (threeBoxClusterDephasingKraus_supported hGate le_rfl) (by decide)⟩

example : ∀ t ∈ ({(0, 1), (0, 0)} : Finset (Vertex 3)),
    ({(1, 2), (1, 1), t}ᶜ : Finset (Vertex 3)).card = 6 ∧
    ∀ (ι : Type) [Fintype ι] (K : ι → Operator 3 2),
      (∀ i, SupportedOn (K i) ({(1, 2), (1, 1), t}ᶜ)) →
      ∑ i, (K i)ᴴ * K i = 1 → threeBoxClusterKnillLaflamme K := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact ⟨by decide, (threeBoxCluster_region_kl_iff _).mpr (by decide)⟩
  · exact ⟨by decide, (threeBoxCluster_region_kl_iff _).mpr (by decide)⟩

example : ∃ K : Fin 2 → Operator 3 2, (∀ i, SupportedOn (K i) {(0, 1), (0, 0)}) ∧
    ∑ i, (K i)ᴴ * K i = 1 ∧ ¬ threeBoxClusterKnillLaflamme K :=
  threeBoxCluster_not_knillLaflamme_of_eligible (by decide)

example : (1, 2) ∈ ({(1, 2)} : Finset (Vertex 3)) ∧
    (∀ i, SupportedOn (![liftLocal threeBoxClusterPhaseGate.support
      threeBoxClusterPhaseGate.unitary.val] i) {(1, 2)}) ∧
    threeBoxClusterKnillLaflamme ![liftLocal threeBoxClusterPhaseGate.support
      threeBoxClusterPhaseGate.unitary.val] := by
  refine ⟨by decide, fun i => ?_, fun _ _ => 1, fun i j => ?_⟩
  · fin_cases i
    exact gate_supported threeBoxClusterPhaseGate
  · fin_cases i; fin_cases j
    simp [gate_unitary, compression_one]

example : ¬ ∀ A : Finset (Vertex 3),
    (∀ (ι : Type) [Fintype ι] (K : ι → Operator 3 2), (∀ i, SupportedOn (K i) A) →
      ∑ i, (K i)ᴴ * K i = 1 → threeBoxClusterKnillLaflamme K) ↔
    ¬ ((1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A)) := by
  intro h
  exact (threeBoxCluster_region_kl_iff {(1, 2)}).mp ((h {(1, 2)}).mpr (by decide)) (by decide)

example : idGate.apply threeBoxClusterCoherentPlus = threeBoxClusterCoherentPlus ∧
    threeBoxClusterKnillLaflamme (threeBoxClusterDephasingKraus idGate) :=
  ⟨by simp [idGate, LocalGate.apply, op_one],
    threeBoxCluster_knillLaflamme_of_not_eligible _
      (threeBoxClusterDephasingKraus_supported idGate le_rfl) (by decide)⟩

example (g : LocalGate 3 2)
    (hp : g.apply threeBoxClusterCoherentPlus = threeBoxClusterCoherentPlus)
    (hm : g.apply threeBoxClusterCoherentMinus = -threeBoxClusterCoherentMinus) :
    threeBoxClusterCodeCompression
      ((threeBoxClusterDephasingKraus g 0)ᴴ * threeBoxClusterDephasingKraus g 1) =
      !![(1 / 2 : ℂ), 0; 0, -(1 / 2)] := by
  rw [cross_eq]
  change asMap (liftLocal g.support g.unitary.val) p = p at hp
  change asMap (liftLocal g.support g.unitary.val) m = -m at hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [threeBoxClusterCodeCompression, op_smul, hp, hm, inner_smul_right, inner_pm, inner_mp,
      threeBoxClusterCoherent_norm_orthogonal.1, threeBoxClusterCoherent_norm_orthogonal.2.1]

private theorem op_add' (T U : Operator 3 2) (ψ : State 3 2) :
    asMap (T + U) ψ = asMap T ψ + asMap U ψ := by simp [asMap]
private theorem op_sub' (T U : Operator 3 2) (ψ : State 3 2) :
    asMap (T - U) ψ = asMap T ψ - asMap U ψ := by simp [asMap]
private theorem op_mul' (T U : Operator 3 2) (ψ : State 3 2) :
    asMap (T * U) ψ = asMap T (asMap U ψ) := by simp [asMap]

private def projKraus (Z : Operator 3 2) : Fin 2 → Operator 3 2 :=
  ![(1 / 2 : ℂ) • (1 + Z), (1 / 2 : ℂ) • (1 - Z)]

private theorem projKraus_violates (g : LocalGate 3 2)
    (hp : g.apply threeBoxClusterCoherentPlus = threeBoxClusterCoherentPlus)
    (hm : g.apply threeBoxClusterCoherentMinus = -threeBoxClusterCoherentMinus) :
    let Z := liftLocal g.support g.unitary.val
    (∀ i, SupportedOn (projKraus Z i) g.support) ∧
    ∑ i, (projKraus Z i)ᴴ * projKraus Z i = 1 ∧
    threeBoxClusterCodeCompression ((projKraus Z 0)ᴴ * projKraus Z 1) = 0 ∧
    ¬ threeBoxClusterKnillLaflamme (projKraus Z) := by
  intro Z
  have hU : Zᴴ * Z = 1 := gate_unitary g
  have hZ : SupportedOn Z g.support := gate_supported g
  change asMap Z p = p at hp
  change asMap Z m = -m at hm
  have hsp : asMap Zᴴ p = p := by
    conv_lhs => rw [← hp]
    rw [← op_mul', hU, op_one]
  have hsm : asMap Zᴴ m = -m := by
    have h := (op_mul' Zᴴ Z m).symm
    rw [hU, op_one, hm, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have h1 : SupportedOn (1 : Operator 3 2) g.support := by
    simpa using supported_scalar g.support 1
  have hst : star (1 / 2 : ℂ) = 1 / 2 := by simp
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · show SupportedOn ((1 / 2 : ℂ) • (1 + Z)) g.support
      exact supported_smul (h1.add hZ) _
    · show SupportedOn ((1 / 2 : ℂ) • (1 - Z)) g.support
      rw [sub_eq_add_neg, ← neg_one_smul ℂ Z]
      exact supported_smul (h1.add (supported_smul hZ _)) _
  · rw [Fin.sum_univ_two]
    show ((1 / 2 : ℂ) • (1 + Z))ᴴ * ((1 / 2 : ℂ) • (1 + Z)) +
      ((1 / 2 : ℂ) • (1 - Z))ᴴ * ((1 / 2 : ℂ) • (1 - Z)) = 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← smul_add]
    have hexp : (1 + Z)ᴴ * (1 + Z) + (1 - Z)ᴴ * (1 - Z) =
        (2 : ℂ) • (1 : Operator 3 2) + (2 : ℂ) • (Zᴴ * Z) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, two_smul]
      abel
    rw [hexp, hU, ← add_smul, smul_smul, hst]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeBoxClusterCodeCompression, projKraus, op_mul', op_smul, op_add', op_sub', op_one,
        hp, hm, hsm, inner_add_right, inner_sub_right, inner_smul_right,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_add]
  · rintro ⟨c, hc⟩
    have h := hc 0 0
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [threeBoxClusterCodeCompression, projKraus, op_mul', op_smul, op_add', op_one,
        hp, hm, hsp, inner_add_right, inner_smul_right,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        threeBoxClusterCoherent_norm_orthogonal.1] at h00 h11
    rw [← h11] at h00
    norm_num at h00

example : ¬ ∀ K : Fin 2 → Operator 3 2, (∀ i, SupportedOn (K i) {(1, 2)}) →
    ∑ i, (K i)ᴴ * K i = 1 →
    (∃ c : ℂ, threeBoxClusterCodeCompression ((K 0)ᴴ * K 1) = c • 1) →
    threeBoxClusterKnillLaflamme K := by
  intro h
  obtain ⟨g, hgA, hp, hm⟩ := (threeBoxClusterLogicalZGate_exists_iff {(1, 2)}).mpr (by decide)
  obtain ⟨hsupp, htp, hcross, hnot⟩ := projKraus_violates g hp hm
  exact hnot (h _ (fun i => (hsupp i).mono hgA) htp ⟨0, by rw [hcross, zero_smul]⟩)

assert_pure_kernel threeBoxClusterCodeSpace
assert_pure_kernel threeBoxClusterKnillLaflamme
assert_pure_kernel threeBoxClusterCodeCompression_eq_smul_one_iff
assert_pure_kernel threeBoxClusterKnillLaflamme_iff_codeSpace
assert_pure_kernel threeBoxCluster_compression_scalar_of_not_eligible
assert_pure_kernel threeBoxCluster_kl_scalar_of_not_eligible
assert_pure_kernel threeBoxCluster_knillLaflamme_of_not_eligible
assert_pure_kernel threeBoxClusterDephasingKraus
assert_pure_kernel threeBoxClusterDephasingKraus_tracePreserving
assert_pure_kernel threeBoxClusterDephasingKraus_supported
assert_pure_kernel threeBoxClusterDephasingKraus_not_knillLaflamme
assert_pure_kernel threeBoxCluster_not_knillLaflamme_of_eligible
assert_pure_kernel threeBoxCluster_region_kl_iff
end PhysProof.GridAreaLaw
