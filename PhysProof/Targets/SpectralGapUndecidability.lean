import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import PhysProof.Foundations.Computability.BlindSpot
import PhysProof.Foundations.ItFromBit.TuringComplete
import PhysProof.Foundations.ItFromBit.ItFromBit
import Mathlib.Computability.Halting
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Rat.Denumerable
import Mathlib.Computability.Primrec.List
import PhysProof.Foundations.ComputableAnalysis.FiniteMatrixGap
import PhysProof.Analysis.Hermitian.PositiveScaling
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.List.GetD
import PhysProof.Targets.SpectralGap.GadgetEncoding

/-! Spectral Gap Undecidability — Undecidability of the spectral gap on periodic grids with growing local dimension (Cubitt-Perez-Garcia-Wolf 2015, remark on periodic boundaries after Corollary 7). -/

namespace PhysProof

def isValidLHDData (p : ℕ × List (ℚ × ℚ)) : Prop :=
  2 ≤ p.1 ∧ p.2.length = (p.1 * p.1) * (p.1 * p.1)

instance : DecidablePred isValidLHDData := fun p => by
  unfold isValidLHDData; exact instDecidableAnd

private theorem isValidLHDData_primrec : PrimrecPred isValidLHDData :=
  PrimrecPred.and
    (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst)
    ((Primrec.eq (α := ℕ)).comp
      (Primrec.list_length.comp Primrec.snd)
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst)))

private instance : Primcodable {p : ℕ × List (ℚ × ℚ) // isValidLHDData p} :=
  Primcodable.subtype isValidLHDData_primrec

structure LatticeHamiltonianDesc where
  localDim : ℕ
  localDim_ge : 2 ≤ localDim
  interactionData : List (ℚ × ℚ)
  interactionData_length :
    interactionData.length = (localDim * localDim) * (localDim * localDim)

def LatticeHamiltonianDesc.equivSubtype :
    LatticeHamiltonianDesc ≃ {p : ℕ × List (ℚ × ℚ) // isValidLHDData p} where
  toFun desc := ⟨(desc.localDim, desc.interactionData),
    desc.localDim_ge, desc.interactionData_length⟩
  invFun p := ⟨p.val.1, p.prop.1, p.val.2, p.prop.2⟩
  left_inv desc := by cases desc; rfl
  right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl

instance : Primcodable LatticeHamiltonianDesc :=
  Primcodable.ofEquiv _ LatticeHamiltonianDesc.equivSubtype

noncomputable def LatticeHamiltonianDesc.interaction
    (desc : LatticeHamiltonianDesc) :
    Matrix (Fin (desc.localDim * desc.localDim))
           (Fin (desc.localDim * desc.localDim)) ℂ :=
  fun i j =>
    let d2 := desc.localDim * desc.localDim
    let idx := i.val * d2 + j.val
    let entry := desc.interactionData.getD idx (0, 0)
    ⟨↑entry.1, ↑entry.2⟩

private def siteValue (d : ℕ) (n : ℕ) (k : ℕ) : ℕ := (n / d ^ k) % d

private theorem siteValue_lt {d : ℕ} (hd : 0 < d) (n k : ℕ) : siteValue d n k < d :=
  Nat.mod_lt _ hd

private def combinedSiteIdx (d : ℕ) (hd : 0 < d) (n : ℕ) (site1 site2 : ℕ) :
    Fin (d * d) :=
  ⟨siteValue d n site1 * d + siteValue d n site2, by
    have h1 := siteValue_lt hd n site1
    have h2 := siteValue_lt hd n site2
    nlinarith⟩

noncomputable def embedBondInteraction (d L : ℕ)
    (site1 site2 : Fin (L * L))
    (h : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    Matrix (Fin (d ^ (L * L))) (Fin (d ^ (L * L))) ℂ :=
  if hd : d = 0 then 0
  else
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    Matrix.of fun s t =>
      if (∀ k : Fin (L * L), k ≠ site1 → k ≠ site2 →
            siteValue d s.val k.val = siteValue d t.val k.val) then
        h (combinedSiteIdx d hd_pos s.val site1.val site2.val)
          (combinedSiteIdx d hd_pos t.val site1.val site2.val)
      else
        0

theorem embedBondInteraction_isHermitian (d L : ℕ)
    (site1 site2 : Fin (L * L))
    (h : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) (hh : h.IsHermitian) :
    (embedBondInteraction d L site1 site2 h).IsHermitian := by
  unfold embedBondInteraction
  split
  case isTrue hd => exact Matrix.isHermitian_zero
  case isFalse hd =>
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply]
    by_cases hagree : ∀ k : Fin (L * L), k ≠ site1 → k ≠ site2 →
        siteValue d j.val k.val = siteValue d i.val k.val
    ·
      have hagree' : ∀ k : Fin (L * L), k ≠ site1 → k ≠ site2 →
          siteValue d i.val k.val = siteValue d j.val k.val :=
        fun k hk1 hk2 => (hagree k hk1 hk2).symm
      rw [if_pos hagree, if_pos hagree']
      exact hh.apply _ _
    ·
      have hagree' : ¬ (∀ k : Fin (L * L), k ≠ site1 → k ≠ site2 →
          siteValue d i.val k.val = siteValue d j.val k.val) := by
        intro hc
        exact hagree (fun k hk1 hk2 => (hc k hk1 hk2).symm)
      rw [if_neg hagree, if_neg hagree']
      exact star_zero _

def latticeBonds (L : ℕ) : Finset (Fin (L * L) × Fin (L * L)) :=
  if hL : L = 0 then ∅
  else
    let sites := Finset.univ (α := Fin L × Fin L)
    have hLpos : 0 < L := Nat.pos_of_ne_zero hL
    let toIdx : Fin L × Fin L → Fin (L * L) := fun ⟨x, y⟩ =>
      ⟨x.val * L + y.val, by
        have hx := x.isLt
        have hy := y.isLt
        nlinarith⟩
    let hBonds := sites.image fun ⟨x, y⟩ =>
      (toIdx ⟨x, y⟩, toIdx ⟨x, ⟨(y.val + 1) % L, Nat.mod_lt _ hLpos⟩⟩)
    let vBonds := sites.image fun ⟨x, y⟩ =>
      (toIdx ⟨⟨(x.val + 1) % L, Nat.mod_lt _ hLpos⟩, y⟩, toIdx ⟨x, y⟩)
    hBonds ∪ vBonds

noncomputable def LatticeHamiltonianDesc.finiteVolumeHamiltonian
    (desc : LatticeHamiltonianDesc) (L : ℕ) :
    Matrix (Fin (desc.localDim ^ (L * L))) (Fin (desc.localDim ^ (L * L))) ℂ :=
  (latticeBonds L).sum fun bond =>
    embedBondInteraction desc.localDim L bond.1 bond.2 desc.interaction

theorem LatticeHamiltonianDesc.finiteVolumeHamiltonian_isHermitian
    (desc : LatticeHamiltonianDesc) (L : ℕ)
    (hHerm : desc.interaction.IsHermitian) :
    (desc.finiteVolumeHamiltonian L).IsHermitian := by
  unfold LatticeHamiltonianDesc.finiteVolumeHamiltonian
  exact isSelfAdjoint_sum _ fun bond _ =>
    embedBondInteraction_isHermitian desc.localDim L bond.1 bond.2
      desc.interaction hHerm

noncomputable def LatticeHamiltonianDesc.finiteVolumeGap
    (desc : LatticeHamiltonianDesc) (L : ℕ) : ℝ :=
  let N := desc.localDim ^ (L * L)
  if hN : N < 2 then
    0
  else if hHerm : (desc.finiteVolumeHamiltonian L).IsHermitian then
    let evals := hHerm.eigenvalues₀
    have hN₂ : 2 ≤ N := Nat.not_lt.mp hN
    have _hNpos : 0 < N := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hN₂
    have _hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
    let iE₀ : Fin (Fintype.card (Fin N)) := ⟨N - 1, by omega⟩
    let iE₁ : Fin (Fintype.card (Fin N)) := ⟨N - 2, by omega⟩
    evals iE₁ - evals iE₀
  else
    0

def LatticeHamiltonianDesc.hasSpectralGap (desc : LatticeHamiltonianDesc) : Prop :=
  ∃ (Δ : ℝ), 0 < Δ ∧ ∃ (L₀ : ℕ), ∀ (L : ℕ), L₀ ≤ L → desc.finiteVolumeGap L ≥ Δ

def LatticeHamiltonianDesc.isGapless (desc : LatticeHamiltonianDesc) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ L₀ : ℕ, ∃ L, L₀ ≤ L ∧ ∃ E₀ : ℝ,
    IsLeast (spectrum ℝ (desc.finiteVolumeHamiltonian L)) E₀ ∧
      ∀ x ∈ Set.Icc E₀ (E₀ + c),
        ∃ μ ∈ spectrum ℝ (desc.finiteVolumeHamiltonian L), |μ - x| ≤ ε

open scoped ComplexOrder in
def LatticeHamiltonianDesc.isFrustrationFree (desc : LatticeHamiltonianDesc) : Prop :=
  desc.interaction.PosSemidef ∧
    ∀ L, 2 ≤ L → IsLeast (spectrum ℝ (desc.finiteVolumeHamiltonian L)) 0

theorem LatticeHamiltonianDesc.isGapless.not_hasSpectralGap {desc : LatticeHamiltonianDesc}
    (h : desc.isGapless) : ¬ desc.hasSpectralGap := by
  rintro ⟨Δ, hΔ, L₀, hgap⟩
  obtain ⟨c, hc, hdense⟩ := h
  have hm : 0 < min Δ c := lt_min hΔ hc
  obtain ⟨L, hL, E₀, hE₀, hwin⟩ := hdense (min Δ c / 4) (by linarith) L₀
  obtain ⟨μ, hμ, hμx⟩ := hwin (E₀ + min Δ c / 2)
    ⟨by linarith, by linarith [min_le_right Δ c]⟩
  rw [abs_le] at hμx
  have h1 : E₀ < μ := by linarith
  have h2 : μ - E₀ < Δ := by linarith [min_le_left Δ c]
  refine absurd (hgap L hL) (not_le.mpr ?_)
  unfold LatticeHamiltonianDesc.finiteVolumeGap
  by_cases hN : desc.localDim ^ (L * L) < 2
  · simpa only [dite_eq_left hN] using hΔ
  by_cases hH : (desc.finiteVolumeHamiltonian L).IsHermitian
  swap
  · simpa only [dite_eq_right hN, dite_eq_right hH] using hΔ
  have hspec : ∀ x, x ∈ spectrum ℝ (desc.finiteVolumeHamiltonian L) ↔
      ∃ i, hH.eigenvalues₀ i = x := fun x => by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    refine ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨k, hk⟩ =>
      ⟨Fintype.equivOfCardEq (Fintype.card_fin _) k, ?_⟩⟩
    rw [← hk, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  obtain ⟨i, hi⟩ := (hspec μ).mp hμ
  obtain ⟨j, hj⟩ := (hspec E₀).mp hE₀.1
  have hlast : ∀ k : Fin (Fintype.card (Fin (desc.localDim ^ (L * L)))),
      k.val ≤ desc.localDim ^ (L * L) - 1 := fun k => by
    have := k.isLt
    simp only [Fintype.card_fin] at this
    omega
  simp only [dite_eq_right hN, dite_eq_left hH]
  have hlow : E₀ ≤ hH.eigenvalues₀ ⟨desc.localDim ^ (L * L) - 1, by
      rw [Fintype.card_fin]; omega⟩ := hE₀.2 ((hspec _).mpr ⟨_, rfl⟩)
  have hhigh : hH.eigenvalues₀ ⟨desc.localDim ^ (L * L) - 2, by
      rw [Fintype.card_fin]; omega⟩ ≤ μ := by
    rw [← hi]
    refine hH.eigenvalues₀_antitone (Fin.le_def.mpr ?_)
    have hne : i.val ≠ desc.localDim ^ (L * L) - 1 := fun h => by
      have : hH.eigenvalues₀ i ≤ hH.eigenvalues₀ j :=
        hH.eigenvalues₀_antitone (Fin.le_def.mpr (h ▸ hlast j))
      linarith
    have := hlast i
    change i.val ≤ desc.localDim ^ (L * L) - 2
    omega
  linarith

theorem spectral_gap_undecidable
    (encode : Nat.Partrec.Code → LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap) :
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc => desc.hasSpectralGap) := by
  intro hgap
  obtain ⟨f, hf, hp⟩ := ComputablePred.computable_iff.mp hgap
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun c => !(f (encode c)), ?_, ?_⟩
  ·
    exact Primrec.not.to_comp.comp (hf.comp h_comp)
  ·
    funext c
    have hpc := congrFun hp (encode c)
    apply propext
    rw [h_halting c, hpc]
    rcases hfe : f (encode c) with _ | _ <;> simp [hfe]

theorem spectral_gap_halting_reduction
    (encode : Nat.Partrec.Code → LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap) :
    ∃ (encode : Nat.Partrec.Code → LatticeHamiltonianDesc),
      Computable encode ∧
      ∀ (c : Nat.Partrec.Code),
        (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap :=
  ⟨encode, h_comp, h_halting⟩

def CubittPerezWolfTheorem1Property : Prop :=
  ∃ (encode : Nat.Partrec.Code → LatticeHamiltonianDesc),
    Computable encode ∧
    ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ (encode c).hasSpectralGap

theorem spectral_gap_undecidable_of_halting_iff_gapped
    (encode : Nat.Partrec.Code → LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ (encode c).hasSpectralGap) :
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc => desc.hasSpectralGap) := by
  intro hgap
  obtain ⟨f, hf, hp⟩ := ComputablePred.computable_iff.mp hgap
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun c => f (encode c), hf.comp h_comp, ?_⟩
  funext c
  have hpc := congrFun hp (encode c)
  apply propext
  rw [h_halting c, hpc]

theorem CubittPerezWolfTheorem1Property.spectral_gap_undecidable
    (h : CubittPerezWolfTheorem1Property) :
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc => desc.hasSpectralGap) := by
  obtain ⟨encode, hcomp, hhalt⟩ := h
  exact spectral_gap_undecidable_of_halting_iff_gapped encode hcomp hhalt

theorem halting_iff_gapped_not_halting_iff_gapless
    (encode : Nat.Partrec.Code → LatticeHamiltonianDesc)
    (h_gapped : ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ (encode c).hasSpectralGap)
    (h_gapless : ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap) :
    False :=
  iff_not_self ((h_gapped Nat.Partrec.Code.zero).symm.trans
    (h_gapless Nat.Partrec.Code.zero))

section GadgetHamiltonian

open SpectralGap CounterUniversality

private theorem latticeBonds_eq_image {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    latticeBonds L = Finset.univ.image fun b : Bond L =>
      (siteIndex L (bondSrc b), siteIndex L (bondTgt b)) := by
  have : Fact (1 < L) := ⟨hL⟩
  have hL0 : L ≠ 0 := by omega
  have hsucc : ∀ x : ZMod L, (x + 1).val = (x.val + 1) % L := fun x => by
    rw [ZMod.val_add, ZMod.val_one]
  have hcast : ∀ x : Fin L, ((x.val : ZMod L)).val = x.val := fun x =>
    ZMod.val_natCast_of_lt x.isLt
  ext ⟨i, j⟩
  simp only [latticeBonds, dite_eq_right hL0, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨x, y⟩, h⟩ | ⟨⟨x, y⟩, h⟩)
    · refine ⟨((x.val, y.val), false), h ▸ Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [siteIndex_val, bondSrc, Bool.false_eq_true, ite_false, hcast]
      · simp only [siteIndex_val, bondTgt, Bool.false_eq_true, ite_false, hcast, hsucc]
    · refine ⟨((x.val, y.val), true), h ▸ Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [siteIndex_val, bondSrc, ite_true, hcast, hsucc]
      · simp only [siteIndex_val, bondTgt, ite_true, hcast]
  · rintro ⟨⟨⟨x, y⟩, b⟩, h⟩
    cases b with
    | false =>
      refine Or.inl ⟨(⟨x.val, ZMod.val_lt x⟩, ⟨y.val, ZMod.val_lt y⟩),
        h ▸ Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [siteIndex_val, bondSrc, Bool.false_eq_true, ite_false]
      · simp only [siteIndex_val, bondTgt, Bool.false_eq_true, ite_false, hsucc]
    | true =>
      refine Or.inr ⟨(⟨x.val, ZMod.val_lt x⟩, ⟨y.val, ZMod.val_lt y⟩),
        h ▸ Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [siteIndex_val, bondSrc, ite_true, hsucc]
      · simp only [siteIndex_val, bondTgt, ite_true]

private theorem bondIndex_injective {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    Function.Injective fun b : Bond L =>
      (siteIndex L (bondSrc b), siteIndex L (bondTgt b)) := by
  have : Fact (1 < L) := ⟨hL⟩
  rintro ⟨⟨x, y⟩, b⟩ ⟨⟨x', y'⟩, b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  replace h1 := (siteIndex L).injective h1
  replace h2 := (siteIndex L).injective h2
  cases b <;> cases b' <;>
    simp only [bondSrc, bondTgt, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at h1 h2
  · rw [h1.1, h1.2]
  · exact absurd (h1.1.symm.trans h2.1) (by simp)
  · exact absurd (h1.1.trans h2.1.symm) (by simp)
  · rw [h2.1, h2.2]

variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq J]

noncomputable def gadgetDesc (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    LatticeHamiltonianDesc where
  localDim := gadgetDim Q J n
  localDim_ge := two_le_gadgetDim n
  interactionData := gadgetData M r n
  interactionData_length := gadgetData_length M r n

theorem primrec_gadgetDesc (M : Counter.Machine Q J) (r : J) : Primrec (gadgetDesc M r) :=
  (Primrec.of_equiv_iff LatticeHamiltonianDesc.equivSubtype).mp
    ((Primrec.subtypeVal_iff (hp := isValidLHDData_primrec)).mp
      (primrec_gadgetDim.pair (primrec_gadgetData M r)))

theorem gadgetDesc_interaction (M : Counter.Machine Q J) (r : J) (n : ℕ)
    (i j : Fin (gadgetDim Q J n * gadgetDim Q J n)) :
    (gadgetDesc M r n).interaction i j = ((machineEntry M r n i.val j.val : ℚ) : ℂ) := by
  have h := gadgetData_getD M r n i.isLt j.isLt
  change (⟨(((gadgetData M r n).getD (i.val * (gadgetDim Q J n * gadgetDim Q J n) + j.val)
    (0, 0)).1 : ℝ), (((gadgetData M r n).getD
      (i.val * (gadgetDim Q J n * gadgetDim Q J n) + j.val) (0, 0)).2 : ℝ)⟩ : ℂ) = _
  rw [h]
  apply Complex.ext <;> simp

theorem gadgetDesc_interaction_isHermitian (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    (gadgetDesc M r n).interaction.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  have h1 := gadgetDesc_interaction M r n i j
  have h2 := gadgetDesc_interaction M r n j i
  rw [h1, h2, machineEntry, machineEntry, gadgetEntry_symm]
  simp

private theorem finiteVolumeHamiltonian_apply (desc : LatticeHamiltonianDesc) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (i j : Fin (desc.localDim ^ (L * L))) :
    desc.finiteVolumeHamiltonian L i j = ∑ b : Bond L, embedBondInteraction desc.localDim L
      (siteIndex L (bondSrc b)) (siteIndex L (bondTgt b)) desc.interaction i j := by
  unfold LatticeHamiltonianDesc.finiteVolumeHamiltonian
  rw [latticeBonds_eq_image hL, Finset.sum_image (bondIndex_injective hL).injOn, Matrix.sum_apply]

private theorem embed_gadget (M : Counter.Machine Q J) (r : J) (n : ℕ)
    {h : Matrix (Fin (gadgetDim Q J n * gadgetDim Q J n))
      (Fin (gadgetDim Q J n * gadgetDim Q J n)) ℂ}
    (hh : ∀ i j, h i j = ((machineEntry M r n i.val j.val : ℚ) : ℂ)) {L : ℕ} [NeZero L]
    [DecidableEq (Config (MachineTile Q J n × Bool) L)] (hL : 2 ≤ L) (b : Bond L)
    (s t : Config (MachineTile Q J n × Bool) L) :
    embedBondInteraction (gadgetDim Q J n) L (siteIndex L (bondSrc b)) (siteIndex L (bondTgt b)) h
      (configIndex (cellIndex n) L s) (configIndex (cellIndex n) L t) =
      ((∑ c : Bool, ((if s = t then
        termPenalty (machineRel M r n) (vacuumTile Q J n) (b, c) s else 0) +
        ((if s = t then 1 else 0) -
          (if termMove (machineRel M r n) (b, c) s = t then 1 else 0)) / 2) : ℚ) : ℂ) := by
  classical
  have hd : gadgetDim Q J n ≠ 0 := by
    have := two_le_gadgetDim (Q := Q) (J := J) n
    omega
  refine Eq.trans ?_ (congrArg _ (gadgetEntry_config _ _ hL s t b))
  unfold embedBondInteraction
  rw [dite_eq_right hd]
  simp only [Matrix.of_apply, siteValue, combinedSiteIdx, hh, configIndex_digit, machineEntry,
    pairAt_cellIndex]
  by_cases hag : ∀ i, i ≠ bondSrc b → i ≠ bondTgt b → s i = t i
  · rw [ite_eq_left ((agree_iff (cellIndex n) s t b).mpr hag), ite_eq_left hag]
  · rw [ite_eq_right (mt (agree_iff (cellIndex n) s t b).mp hag), ite_eq_right hag, Rat.cast_zero]

theorem gadgetDesc_matrix (M : Counter.Machine Q J) (r : J) (n : ℕ) {L : ℕ} [NeZero L]
    [DecidableEq (Config (MachineTile Q J n × Bool) L)] (hL : 2 ≤ L)
    (s t : Config (MachineTile Q J n × Bool) L) :
    (gadgetDesc M r n).finiteVolumeHamiltonian L (configIndex (cellIndex n) L s)
      (configIndex (cellIndex n) L t) =
      ∑ b : Bond L × Bool, ((if s = t then
        (((termPenalty (machineRel M r n) (vacuumTile Q J n) b s : ℚ) : ℝ) : ℂ) else 0) +
        ((if s = t then 1 else 0) -
          (if termMove (machineRel M r n) b s = t then 1 else 0)) / 2) := by
  refine (finiteVolumeHamiltonian_apply (gadgetDesc M r n) hL _ _).trans
    (Eq.trans ?_ (Fintype.sum_prod_type _).symm)
  refine Finset.sum_congr rfl fun b _ => ?_
  refine (embed_gadget M r n (gadgetDesc_interaction M r n) hL b s t).trans
    ((Rat.cast_sum _ _).trans ?_)
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> push_cast <;> rfl

noncomputable def pairIndex (n : ℕ) :
    Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool) ≃
      Fin (gadgetDim Q J n * gadgetDim Q J n) :=
  ((cellIndex n).prodCongr (cellIndex n)).trans finProdFinEquiv

theorem pairAt_pairIndex (n : ℕ)
    (p : Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool)) :
    pairAt n (pairIndex n p).val = p := by
  obtain ⟨a, b⟩ := p
  have h : (pairIndex n (a, b)).val =
      (cellIndex n a).val * gadgetDim Q J n + (cellIndex n b).val := by
    change (cellIndex n b).val + gadgetDim Q J n * (cellIndex n a).val = _
    ring
  rw [h, pairAt_cellIndex]

noncomputable def pairPenalty (M : Counter.Machine Q J) (r : J) (n : ℕ) (c : Bool)
    (p : Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool)) : ℝ :=
  if c then 0 else
    ((cellPenalty (machineRel M r n).withSpin (vacuumTile Q J n, false) p.1 p.2 : ℚ) : ℝ)

noncomputable def pairMove (M : Counter.Machine Q J) (r : J) (n : ℕ) (c : Bool) :
    Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool) →
      Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool) :=
  if c then cellSwap else cellFlip (machineRel M r n).withSpin

omit [Fintype Q] [Fintype J] in
theorem pairPenalty_nonneg (M : Counter.Machine Q J) (r : J) (n : ℕ) (c : Bool)
    (p : Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool)) :
    0 ≤ pairPenalty M r n c p := by
  cases c
  · exact Rat.cast_nonneg.mpr (cellPenalty_nonneg _ _ _ _)
  · exact le_rfl

omit [Fintype Q] [Fintype J] in
theorem pairPenalty_le (M : Counter.Machine Q J) (r : J) (n : ℕ) (c : Bool)
    (p : Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool)) :
    pairPenalty M r n c p ≤ if c then 0 else 1 := by
  cases c
  · change ((cellPenalty (machineRel M r n).withSpin (vacuumTile Q J n, false) p.1 p.2 : ℚ) : ℝ) ≤ 1
    exact_mod_cast cellPenalty_le_one _ _ _ _
  · exact le_rfl

omit [Fintype Q] [Fintype J] in
theorem pairMove_involutive (M : Counter.Machine Q J) (r : J) (n : ℕ) (c : Bool) :
    Function.Involutive (pairMove M r n c) := by
  cases c
  · exact cellFlip_involutive _
  · exact cellSwap_involutive

theorem gadgetDesc_interaction_pairs (M : Counter.Machine Q J) (r : J) (n : ℕ)
    [DecidableEq (Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool))]
    (p q : Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool)) :
    (gadgetDesc M r n).interaction (pairIndex n p) (pairIndex n q) =
      ∑ c : Bool, ((if p = q then ((pairPenalty M r n c p : ℝ) : ℂ) else 0) +
        ((if p = q then 1 else 0) - (if pairMove M r n c p = q then 1 else 0)) / 2) := by
  have h := gadgetDesc_interaction M r n (pairIndex n p) (pairIndex n q)
  rw [machineEntry, pairAt_pairIndex, pairAt_pairIndex] at h
  rw [h, gadgetEntry, Fintype.sum_bool, add_comm]
  simp only [pairEntry, pairPenalty, pairMove, Pi.zero_apply, Bool.false_eq_true, ite_true,
    ite_false]
  split_ifs <;> push_cast <;> ring

open scoped ComplexOrder in
theorem gadgetDesc_interaction_posSemidef (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    (gadgetDesc M r n).interaction.PosSemidef := by
  classical
  exact posSemidef_bonds (pairIndex n) (gadgetDesc_interaction_isHermitian M r n)
    (gadgetDesc_interaction_pairs M r n) (pairMove_involutive M r n) (pairPenalty_nonneg M r n)

open scoped Matrix.Norms.L2Operator in
theorem gadgetDesc_interaction_norm_le (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    ‖(gadgetDesc M r n).interaction‖ ≤ 3 := by
  classical
  refine (norm_bonds_le (pairIndex n) (gadgetDesc_interaction_isHermitian M r n)
    (gadgetDesc_interaction_pairs M r n) (pairMove_involutive M r n) (pairPenalty_nonneg M r n)
    (c := fun c => if c then 0 else 1) (fun c => ?_) (pairPenalty_le M r n)).trans_eq ?_
  · cases c <;> norm_num
  · rw [Fintype.sum_bool]
    norm_num

private theorem two_le_gadgetSize (n L : ℕ) (hL : 2 ≤ L) : 2 ≤ gadgetDim Q J n ^ (L * L) :=
  calc 2 ≤ gadgetDim Q J n ^ 1 := by rw [pow_one]; exact two_le_gadgetDim n
    _ ≤ gadgetDim Q J n ^ (L * L) :=
      Nat.pow_le_pow_right (by have := two_le_gadgetDim (Q := Q) (J := J) n; omega) (by nlinarith)

theorem gadgetDesc_isLeast_zero (M : Counter.Machine Q J) (r : J) (n : ℕ) {L : ℕ}
    (hL : 2 ≤ L) : IsLeast (spectrum ℝ ((gadgetDesc M r n).finiteVolumeHamiltonian L)) 0 := by
  classical
  have : NeZero L := ⟨by omega⟩
  have hv : VacuumFree (machineRel M r n) (vacuumTile Q J n) := flagged_vacuumFree _ _
  exact isLeast_spectrum_bonds (configIndex (cellIndex n) L)
    ((gadgetDesc M r n).finiteVolumeHamiltonian_isHermitian L
      (gadgetDesc_interaction_isHermitian M r n))
    (pen := fun b s => ((termPenalty (machineRel M r n) (vacuumTile Q J n) b s : ℚ) : ℝ))
    (φ := termMove (machineRel M r n)) (gadgetDesc_matrix M r n hL) (termMove_involutive hL)
    (fun b s => by exact_mod_cast termPenalty_nonneg (vacuumTile Q J n) b s)
    (ω := vacuumConfig (vacuumTile Q J n, false) L)
    fun b => ⟨by exact_mod_cast (vacuum_term hv hL b).1, (vacuum_term hv hL b).2⟩

theorem gadgetDesc_band (M : Counter.Machine Q J) (r : J) (n : ℕ) {L : ℕ} (hL : 2 ≤ L)
    (h3 : 3 ∣ L) (ht : (counterTiles (loader M r n) (loaderStart Q n)).TilesTorus L) (k : ℕ) :
    1 - Real.cos (2 * Real.pi * k / L) ∈
      spectrum ℝ ((gadgetDesc M r n).finiteVolumeHamiltonian L) := by
  classical
  have : NeZero L := ⟨by omega⟩
  obtain ⟨w, hw0, hw⟩ := exists_band_vector (R := machineRel M r n) hL
    ((flagged_tilesTorus_iff _ L).mpr ht) h3 (vacuumTile Q J n) k
  exact mem_spectrum_bonds (configIndex (cellIndex n) L) (gadgetDesc_matrix M r n hL) hw0 hw

theorem gadgetDesc_gap_ge (M : Counter.Machine Q J) (r : J) (n : ℕ) {L : ℕ} (hL : 2 ≤ L)
    (hno : ¬ (3 ∣ L ∧ (counterTiles (loader M r n) (loaderStart Q n)).TilesTorus L)) :
    1 / 2 ≤ (gadgetDesc M r n).finiteVolumeGap L := by
  classical
  have : NeZero L := ⟨by omega⟩
  have hN := two_le_gadgetSize (Q := Q) (J := J) n L hL
  have hH := (gadgetDesc M r n).finiteVolumeHamiltonian_isHermitian L
    (gadgetDesc_interaction_isHermitian M r n)
  have hv : VacuumFree (machineRel M r n) (vacuumTile Q J n) := flagged_vacuumFree _ _
  have hnt : ¬ (3 ∣ L ∧ (machineRel M r n).TilesTorus L) :=
    fun h => hno ⟨h.1, (flagged_tilesTorus_iff _ L).mp h.2⟩
  unfold LatticeHamiltonianDesc.finiteVolumeGap
  rw [dite_eq_right (show ¬ (gadgetDesc M r n).localDim ^ (L * L) < 2 from not_lt.mpr hN),
    dite_eq_left hH]
  refine matrix_gap_ge (configIndex (cellIndex n) L) hH
    (pen := fun b s => ((termPenalty (machineRel M r n) (vacuumTile Q J n) b s : ℚ) : ℝ))
    (φ := termMove (machineRel M r n)) (gadgetDesc_matrix M r n hL) (termMove_involutive hL)
    (ω := vacuumConfig (vacuumTile Q J n, false) L)
    (fun b => ⟨by exact_mod_cast (vacuum_term hv hL b).1, (vacuum_term hv hL b).2⟩)
    (fun v h0 => ?_) hN _ _
  have h := spun_energy_ge hv hL hnt v h0
  linarith

theorem gadgetDesc_gap_ge_of_not_halts (M : Counter.Machine Q J) (r : J) (n : ℕ)
    (hno : ¬ ProgHalts (loader M r n) (loaderStart Q n)) {L : ℕ} (hL : 2 ≤ L) :
    1 / 2 ≤ (gadgetDesc M r n).finiteVolumeGap L :=
  have : NeZero L := ⟨by omega⟩
  gadgetDesc_gap_ge M r n hL fun h => hno (halts_of_tilesTorus h.2)

theorem gadgetDesc_isGapless (M : Counter.Machine Q J) (r : J) (n : ℕ)
    (hhalt : ProgHalts (loader M r n) (loaderStart Q n)) : (gadgetDesc M r n).isGapless := by
  refine ⟨2, two_pos, fun ε hε L₀ => ?_⟩
  obtain ⟨L₁, hpos, ht⟩ := tilesTorus_of_halts (loader M r n) (loaderStart Q n) hhalt
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * Real.pi / ε)
  have hbig : 3 * (L₀ + K + 1) ≤ 3 * (L₀ + K + 1) * L₁ := Nat.le_mul_of_pos_right _ hpos
  have htile := ht.mul (3 * (L₀ + K + 1))
  have h3 : 3 ∣ 3 * (L₀ + K + 1) * L₁ := ⟨(L₀ + K + 1) * L₁, by ring⟩
  generalize 3 * (L₀ + K + 1) * L₁ = L at hbig htile h3
  have hL : 2 ≤ L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hKL : (K : ℝ) ≤ L := by exact_mod_cast (by omega : K ≤ L)
  refine ⟨L, by omega, 0, gadgetDesc_isLeast_zero M r n hL, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_band_near (by omega : 0 < L) hx.1 (by simpa using hx.2)
  refine ⟨_, gadgetDesc_band M r n hL h3 htile k, hk.trans ?_⟩
  rw [div_le_iff₀ hε] at hK
  rw [div_le_iff₀ hL']
  nlinarith

theorem gadgetDesc_hasSpectralGap_iff (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    (gadgetDesc M r n).hasSpectralGap ↔
      ¬ Counter.Halts M (Function.update (fun _ => 0) r (n + 1)) := by
  rw [← loader_halts_iff]
  exact ⟨fun hgap hhalt => (gadgetDesc_isGapless M r n hhalt).not_hasSpectralGap hgap,
    fun hno => ⟨1 / 2, by norm_num, 2, fun _ hL =>
      gadgetDesc_gap_ge_of_not_halts M r n hno hL⟩⟩

theorem gadgetDesc_isGapless_iff (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    (gadgetDesc M r n).isGapless ↔
      Counter.Halts M (Function.update (fun _ => 0) r (n + 1)) := by
  refine ⟨fun h => ?_, fun h => gadgetDesc_isGapless M r n ((loader_halts_iff M r n).mpr h)⟩
  by_contra hno
  exact h.not_hasSpectralGap ((gadgetDesc_hasSpectralGap_iff M r n).mpr hno)

open scoped Matrix.Norms.L2Operator in
theorem exists_halting_encoding :
    ∃ encode : Nat.Partrec.Code → LatticeHamiltonianDesc, Computable encode ∧ ∀ c,
      (encode c).isFrustrationFree ∧ ‖(encode c).interaction‖ ≤ 3 ∧
      ((Nat.Partrec.Code.eval c 0).Dom → (encode c).isGapless) ∧
      (¬ (Nat.Partrec.Code.eval c 0).Dom →
        ∀ L, 2 ≤ L → 1 / 2 ≤ (encode c).finiteVolumeGap L) := by
  have hp : REPred fun n : ℕ =>
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom :=
    (ComputablePred.halting_problem_re 0).comp (Computable.ofNat _)
  obtain ⟨Q, J, _, _, _, M, r, h⟩ := exists_loader hp
  have hc : ∀ c : Nat.Partrec.Code, (Nat.Partrec.Code.eval c 0).Dom ↔
      ProgHalts (loader M r (Encodable.encode c)) (loaderStart Q (Encodable.encode c)) :=
    fun c => by rw [← h, Denumerable.ofNat_encode]
  refine ⟨fun c => gadgetDesc M r (Encodable.encode c),
    (primrec_gadgetDesc M r).to_comp.comp Computable.encode, fun c =>
      ⟨⟨gadgetDesc_interaction_posSemidef M r _, fun L => gadgetDesc_isLeast_zero M r _⟩,
        gadgetDesc_interaction_norm_le M r _,
        fun hd => gadgetDesc_isGapless M r _ ((hc c).mp hd),
        fun hd _ hL => gadgetDesc_gap_ge_of_not_halts M r _ (mt (hc c).mpr hd) hL⟩⟩

end GadgetHamiltonian

noncomputable def cubitt_perez_wolf_encoding :
    Nat.Partrec.Code → LatticeHamiltonianDesc :=
  exists_halting_encoding.choose

theorem cubitt_perez_wolf_encoding_computable :
    Computable cubitt_perez_wolf_encoding :=
  exists_halting_encoding.choose_spec.1

theorem cubitt_perez_wolf_encoding_isFrustrationFree (c : Nat.Partrec.Code) :
    (cubitt_perez_wolf_encoding c).isFrustrationFree :=
  (exists_halting_encoding.choose_spec.2 c).1

open scoped Matrix.Norms.L2Operator in
theorem cubitt_perez_wolf_encoding_norm_le (c : Nat.Partrec.Code) :
    ‖(cubitt_perez_wolf_encoding c).interaction‖ ≤ 3 :=
  (exists_halting_encoding.choose_spec.2 c).2.1

theorem cubitt_perez_wolf_encoding_isGapless (c : Nat.Partrec.Code)
    (hd : (Nat.Partrec.Code.eval c 0).Dom) : (cubitt_perez_wolf_encoding c).isGapless :=
  (exists_halting_encoding.choose_spec.2 c).2.2.1 hd

theorem cubitt_perez_wolf_encoding_gap_ge (c : Nat.Partrec.Code)
    (hd : ¬ (Nat.Partrec.Code.eval c 0).Dom) {L : ℕ} (hL : 2 ≤ L) :
    1 / 2 ≤ (cubitt_perez_wolf_encoding c).finiteVolumeGap L :=
  (exists_halting_encoding.choose_spec.2 c).2.2.2 hd L hL

theorem cubitt_perez_wolf_encoding_halting :
    ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔
        ¬ (cubitt_perez_wolf_encoding c).hasSpectralGap := by
  refine fun c => ⟨fun hd => (cubitt_perez_wolf_encoding_isGapless c hd).not_hasSpectralGap,
    fun h => ?_⟩
  by_contra hd
  exact h ⟨1 / 2, by norm_num, 2, fun L hL => cubitt_perez_wolf_encoding_gap_ge c hd hL⟩

open scoped Matrix.Norms.L2Operator in
def LatticeHamiltonianDesc.isPromiseGapped (desc : LatticeHamiltonianDesc) : Prop :=
  desc.isFrustrationFree ∧ ‖desc.interaction‖ ≤ 3 ∧ ∀ L, 2 ≤ L → 1 / 2 ≤ desc.finiteVolumeGap L

open scoped Matrix.Norms.L2Operator in
def LatticeHamiltonianDesc.isPromiseGapless (desc : LatticeHamiltonianDesc) : Prop :=
  desc.isFrustrationFree ∧ ‖desc.interaction‖ ≤ 3 ∧ desc.isGapless

theorem cubitt_perez_wolf_encoding_isPromiseGapless (c : Nat.Partrec.Code)
    (hd : (Nat.Partrec.Code.eval c 0).Dom) : (cubitt_perez_wolf_encoding c).isPromiseGapless :=
  ⟨cubitt_perez_wolf_encoding_isFrustrationFree c, cubitt_perez_wolf_encoding_norm_le c,
    cubitt_perez_wolf_encoding_isGapless c hd⟩

theorem cubitt_perez_wolf_encoding_isPromiseGapped (c : Nat.Partrec.Code)
    (hd : ¬ (Nat.Partrec.Code.eval c 0).Dom) : (cubitt_perez_wolf_encoding c).isPromiseGapped :=
  ⟨cubitt_perez_wolf_encoding_isFrustrationFree c, cubitt_perez_wolf_encoding_norm_le c,
    fun _ hL => cubitt_perez_wolf_encoding_gap_ge c hd hL⟩

open Foundations.Computability in
theorem computable_gapped_blind_spot :
    ∃ G : Nat.Partrec.Code → LatticeHamiltonianDesc, Computable G ∧
      ∀ s : Nat.Partrec.Code,
        (∀ desc : LatticeHamiltonianDesc, desc.isPromiseGapless → ¬ BlindSpot.Accepts s desc) →
          (G s).isPromiseGapped ∧ ¬ BlindSpot.Accepts s (G s) :=
  BlindSpot.computable_blind_spot _ cubitt_perez_wolf_encoding_computable
    cubitt_perez_wolf_encoding_isPromiseGapless cubitt_perez_wolf_encoding_isPromiseGapped

open Foundations.Computability in
theorem exists_gapped_missed_by_sequence (s : ℕ → Nat.Partrec.Code) (hs : Computable s)
    (hsound : ∀ (n : ℕ) (desc : LatticeHamiltonianDesc),
      desc.isPromiseGapless → ¬ BlindSpot.Accepts (s n) desc) :
    ∃ desc : LatticeHamiltonianDesc, desc.isPromiseGapped ∧
      ∀ n, ¬ BlindSpot.Accepts (s n) desc :=
  BlindSpot.computable_sequence_misses _ cubitt_perez_wolf_encoding_computable
    cubitt_perez_wolf_encoding_isPromiseGapless cubitt_perez_wolf_encoding_isPromiseGapped
    s hs hsound

open Foundations.Computability in
theorem exists_gapped_search_silent (S : LatticeHamiltonianDesc → ℕ → Option Bool)
    (hS : Computable₂ S)
    (htrue : ∀ desc b, S desc b = some true → ¬ desc.isPromiseGapless)
    (hfalse : ∀ desc b, S desc b = some false → ¬ desc.isPromiseGapped) :
    ∃ desc : LatticeHamiltonianDesc, desc.isPromiseGapped ∧ ∀ b, S desc b = none :=
  BlindSpot.dual_search_silent _ cubitt_perez_wolf_encoding_computable
    cubitt_perez_wolf_encoding_isPromiseGapless cubitt_perez_wolf_encoding_isPromiseGapped
    S hS htrue hfalse

open scoped Matrix.Norms.L2Operator in
open Foundations.Computability in
theorem exists_gapped_not_certified {p : LatticeHamiltonianDesc → Prop} (hp : REPred p)
    (hsound : ∀ desc : LatticeHamiltonianDesc, desc.isFrustrationFree →
      ‖desc.interaction‖ ≤ 3 → desc.isGapless → ¬ p desc) :
    ∃ desc : LatticeHamiltonianDesc, desc.isFrustrationFree ∧ ‖desc.interaction‖ ≤ 3 ∧
      (∀ L, 2 ≤ L → 1 / 2 ≤ desc.finiteVolumeGap L) ∧ ¬ p desc := by
  obtain ⟨desc, ⟨hff, hnorm, hgap⟩, hno⟩ :=
    BlindSpot.semidecidable_misses _ cubitt_perez_wolf_encoding_computable
      cubitt_perez_wolf_encoding_isPromiseGapless cubitt_perez_wolf_encoding_isPromiseGapped hp
      fun desc h => hsound desc h.1 h.2.1 h.2.2
  exact ⟨desc, hff, hnorm, hgap, hno⟩

open scoped Matrix.Norms.L2Operator in
theorem gapped_or_gapless_undecidable :
    ¬ ∃ f : LatticeHamiltonianDesc →. Bool, Partrec f ∧ ∀ desc : LatticeHamiltonianDesc,
      desc.isFrustrationFree → ‖desc.interaction‖ ≤ 3 →
        ((∀ L, 2 ≤ L → 1 / 2 ≤ desc.finiteVolumeGap L) → true ∈ f desc) ∧
          (desc.isGapless → false ∈ f desc) := by
  rintro ⟨f, hf, h⟩
  have hb : Partrec₂ fun (_ : LatticeHamiltonianDesc) (b : Bool) =>
      cond b (Part.some ()) Part.none :=
    Partrec.cond Computable.snd (Computable.const ()) Partrec.none
  have hre : REPred fun desc => true ∈ f desc := by
    refine (hf.bind hb).dom_re.of_eq fun desc => ?_
    rw [Part.bind_dom]
    exact exists_congr fun hd => by cases (f desc).get hd <;> simp
  obtain ⟨desc, hff, hnorm, hgap, hno⟩ := exists_gapped_not_certified hre
    fun desc hff hnorm hgl ht =>
      absurd (Part.mem_unique ht ((h desc hff hnorm).2 hgl)) (by decide)
  exact hno ((h desc hff hnorm).1 hgap)

assert_pure_kernel LatticeHamiltonianDesc.isGapless.not_hasSpectralGap
assert_pure_kernel gadgetDesc_interaction_norm_le
assert_pure_kernel gadgetDesc_gap_ge
assert_pure_kernel gadgetDesc_band
assert_pure_kernel gadgetDesc_hasSpectralGap_iff
assert_pure_kernel gadgetDesc_isGapless_iff
assert_pure_kernel cubitt_perez_wolf_encoding
assert_pure_kernel cubitt_perez_wolf_encoding_computable
assert_pure_kernel cubitt_perez_wolf_encoding_halting
assert_pure_kernel computable_gapped_blind_spot
assert_pure_kernel exists_gapped_missed_by_sequence
assert_pure_kernel exists_gapped_search_silent
assert_pure_kernel exists_gapped_not_certified
assert_pure_kernel gapped_or_gapless_undecidable

def CubittPerezWolfEncodingProperty : Prop :=
  ∃ (encode : Nat.Partrec.Code → LatticeHamiltonianDesc),
    Computable encode ∧
    ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap

theorem cubittPerezWolfEncodingProperty :
    CubittPerezWolfEncodingProperty :=
  ⟨cubitt_perez_wolf_encoding,
   cubitt_perez_wolf_encoding_computable,
   cubitt_perez_wolf_encoding_halting⟩

theorem spectral_gap_halting_reduction_unconditional :
    ∃ (encode : Nat.Partrec.Code → LatticeHamiltonianDesc),
      Computable encode ∧
      ∀ (c : Nat.Partrec.Code),
        (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap := by
  obtain ⟨encode, hcomp, hhalt⟩ := cubittPerezWolfEncodingProperty
  exact ⟨encode, hcomp, hhalt⟩

noncomputable def CubittPerezWolfEncodingProperty.encode
    (h : CubittPerezWolfEncodingProperty) :
    Nat.Partrec.Code → LatticeHamiltonianDesc :=
  h.choose

theorem CubittPerezWolfEncodingProperty.computable
    (h : CubittPerezWolfEncodingProperty) :
    Computable h.encode :=
  h.choose_spec.1

theorem CubittPerezWolfEncodingProperty.halting
    (h : CubittPerezWolfEncodingProperty) :
    ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (h.encode c).hasSpectralGap :=
  h.choose_spec.2

theorem CubittPerezWolfEncodingProperty.halting_at
    (h : CubittPerezWolfEncodingProperty)
    (c : Nat.Partrec.Code) :
    (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (h.encode c).hasSpectralGap :=
  h.halting c

theorem CubittPerezWolfEncodingProperty.halts_implies_gapless
    (h : CubittPerezWolfEncodingProperty)
    {c : Nat.Partrec.Code}
    (hHalt : (Nat.Partrec.Code.eval c 0).Dom) :
    ¬ (h.encode c).hasSpectralGap :=
  (h.halting c).mp hHalt

theorem CubittPerezWolfEncodingProperty.gapless_implies_halts
    (h : CubittPerezWolfEncodingProperty)
    {c : Nat.Partrec.Code}
    (hGapless : ¬ (h.encode c).hasSpectralGap) :
    (Nat.Partrec.Code.eval c 0).Dom :=
  (h.halting c).mpr hGapless

theorem CubittPerezWolfEncodingProperty.gapped_implies_loops
    (h : CubittPerezWolfEncodingProperty)
    {c : Nat.Partrec.Code}
    (hGap : (h.encode c).hasSpectralGap) :
    ¬ (Nat.Partrec.Code.eval c 0).Dom := by
  intro hHalt
  exact (h.halts_implies_gapless hHalt) hGap

theorem CubittPerezWolfEncodingProperty.spectral_gap_undecidable
    (h : CubittPerezWolfEncodingProperty) :
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc =>
      desc.hasSpectralGap) :=
  _root_.PhysProof.spectral_gap_undecidable
    h.encode h.computable h.halting

theorem CubittPerezWolfEncodingProperty.gap_detector_correct_but_not_universal
    (h : CubittPerezWolfEncodingProperty) :
    (∀ (spec : FiniteSpectrum),
      (∃ (Δ : ℕ), FiniteSpectrumHasGap spec Δ) ↔
      hasGap spec = true) ∧
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc =>
      desc.hasSpectralGap) :=
  ⟨fun spec => (hasGap_iff_finiteSpectrumHasGap spec).symm,
   h.spectral_gap_undecidable⟩

theorem CubittPerezWolfEncodingProperty.toExistential
    (h : CubittPerezWolfEncodingProperty) :
    ∃ (encode : Nat.Partrec.Code → LatticeHamiltonianDesc),
      Computable encode ∧
      ∀ (c : Nat.Partrec.Code),
        (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap :=
  ⟨h.encode, h.computable, h.halting⟩

theorem gap_detector_correct_but_not_universal
    (encode : Nat.Partrec.Code → LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap) :
    (∀ (spec : FiniteSpectrum),
      (∃ (Δ : ℕ), FiniteSpectrumHasGap spec Δ) ↔
      hasGap spec = true) ∧
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc =>
      desc.hasSpectralGap) :=
  ⟨fun spec => (hasGap_iff_finiteSpectrumHasGap spec).symm,
   spectral_gap_undecidable encode h_comp h_halting⟩

def LatticeHamiltonianDesc.finiteVolumeHasGap
    (desc : LatticeHamiltonianDesc) (L : ℕ) : Prop :=
  desc.finiteVolumeGap L > 0

private theorem computable_range_map {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → ℕ → β} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => (List.range (n a)).map (f a)) := by
  have h := Computable.nat_rec hn (Computable.const ([] : List β))
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply h.of_eq
  intro a
  induction n a with
  | zero => rfl
  | succ k ih => simp [List.range_succ, List.map_append, ih]

private theorem computable_list_map {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited α] {f : α → β} (hf : Computable f) :
    Computable (fun l : List α => l.map f) := by
  have hget : Computable₂ (fun (l : List α) k => l.getD k default) :=
    (Computable.option_getD
      (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (Computable.const default)).of_eq (fun _ => by simp [List.getD_eq_getElem?_getD])
  apply (computable_range_map Computable.list_length (hf.comp₂ hget)).of_eq
  intro l
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hk0 : k < l.length := by simpa using hk
    simp [hk0]

private theorem primrec_nat_list_prod : Primrec (fun l : List ℕ => l.prod) := by
  simpa only [List.prod_eq_foldr, id_eq] using
    (Primrec.list_foldr Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂)

theorem LatticeHamiltonianDesc.primrec_localDim : Primrec LatticeHamiltonianDesc.localDim :=
  Primrec.fst.comp (Primrec.subtype_val.comp
    (Primrec.of_equiv (e := LatticeHamiltonianDesc.equivSubtype)))

theorem LatticeHamiltonianDesc.primrec_interactionData :
    Primrec LatticeHamiltonianDesc.interactionData :=
  Primrec.snd.comp (Primrec.subtype_val.comp
    (Primrec.of_equiv (e := LatticeHamiltonianDesc.equivSubtype)))

def LatticeHamiltonianDesc.commonDenom (desc : LatticeHamiltonianDesc) : ℕ :=
  (desc.interactionData.map (fun p => p.1.den * p.2.den)).prod

theorem LatticeHamiltonianDesc.computable_commonDenom :
    Computable LatticeHamiltonianDesc.commonDenom := by
  apply primrec_nat_list_prod.to_comp.comp
  apply (computable_list_map (f := fun p : ℚ × ℚ => p.1.den * p.2.den)
    (Primrec.nat_mul.to_comp.comp
      (EncodedIntegerRational.computable_rat_den.comp Computable.fst)
      (EncodedIntegerRational.computable_rat_den.comp Computable.snd))).comp
  exact LatticeHamiltonianDesc.primrec_interactionData.to_comp

theorem LatticeHamiltonianDesc.commonDenom_pos (desc : LatticeHamiltonianDesc) :
    0 < desc.commonDenom := by
  unfold commonDenom
  apply List.prod_pos
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mul_pos p.1.den_pos p.2.den_pos

theorem LatticeHamiltonianDesc.den_dvd_commonDenom (desc : LatticeHamiltonianDesc)
    (p : ℚ × ℚ) (hp : p ∈ desc.interactionData) :
    p.1.den ∣ desc.commonDenom ∧ p.2.den ∣ desc.commonDenom := by
  have h : p.1.den * p.2.den ∣ desc.commonDenom :=
    List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩)
  exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩

private def scaledRat (D : ℕ) (q : ℚ) : ℤ := (D / q.den : ℕ) * q.num

private theorem computable_scaledRat : Computable₂ scaledRat :=
  EncodedIntegerRational.primrec_int_mul.to_comp.comp
    (EncodedIntegerRational.primrec_int_ofNat.to_comp.comp
      (Primrec.nat_div.to_comp.comp Computable.fst
        (EncodedIntegerRational.computable_rat_den.comp Computable.snd)))
    (EncodedIntegerRational.computable_rat_num.comp Computable.snd)

private theorem scaledRat_cast (D : ℕ) (q : ℚ) (hq : q.den ∣ D) :
    (scaledRat D q : ℂ) = (D : ℂ) * (q : ℂ) := by
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hm : ((D / q.den : ℕ) : ℂ) * (q.den : ℂ) = D := by
    exact_mod_cast Nat.div_mul_cancel hq
  rw [scaledRat, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc]
  apply (eq_div_iff hd).mpr
  calc
    _ = ((D / q.den : ℕ) : ℂ) * (q.den : ℂ) * (q.num : ℂ) := by ring
    _ = (D : ℂ) * (q.num : ℂ) := by rw [hm]

def LatticeHamiltonianDesc.scaledInteractionEntry (desc : LatticeHamiltonianDesc)
    (k : ℕ) : ℤ × ℤ :=
  let e := desc.interactionData.getD k (0, 0)
  (scaledRat desc.commonDenom e.1, scaledRat desc.commonDenom e.2)

theorem LatticeHamiltonianDesc.computable_scaledInteractionEntry :
    Computable₂ LatticeHamiltonianDesc.scaledInteractionEntry := by
  have he : Computable₂ (fun (desc : LatticeHamiltonianDesc) k =>
      desc.interactionData.getD k (0, 0)) :=
    (Computable.option_getD
      (Computable.list_getElem?.comp
        (LatticeHamiltonianDesc.primrec_interactionData.to_comp.comp Computable.fst)
        Computable.snd) (Computable.const (0, 0))).of_eq
          (fun _ => by simp [List.getD_eq_getElem?_getD])
  exact (computable_scaledRat.comp
    (LatticeHamiltonianDesc.computable_commonDenom.comp Computable.fst)
    (Computable.fst.comp he)).pair (computable_scaledRat.comp
      (LatticeHamiltonianDesc.computable_commonDenom.comp Computable.fst)
      (Computable.snd.comp he))

theorem LatticeHamiltonianDesc.scaledInteractionEntry_cast (desc : LatticeHamiltonianDesc)
    (k : ℕ) :
    GaussianInt.toComplex ⟨(desc.scaledInteractionEntry k).1,
      (desc.scaledInteractionEntry k).2⟩ =
      (desc.commonDenom : ℂ) *
        (⟨(desc.interactionData.getD k (0, 0)).1,
          (desc.interactionData.getD k (0, 0)).2⟩ : ℂ) := by
  let e := desc.interactionData.getD k (0, 0)
  have hd : e.1.den ∣ desc.commonDenom ∧ e.2.den ∣ desc.commonDenom := by
    by_cases hk : k < desc.interactionData.length
    · apply desc.den_dvd_commonDenom
      simpa only [e, List.getD_eq_getElem desc.interactionData (0, 0) hk] using
        List.getElem_mem hk
    · have hn : desc.interactionData[k]? = none := List.getElem?_eq_none (Nat.not_lt.mp hk)
      simp [e, List.getD_eq_getElem?_getD, hn]
  change GaussianInt.toComplex ⟨scaledRat desc.commonDenom e.1,
    scaledRat desc.commonDenom e.2⟩ = (desc.commonDenom : ℂ) * (⟨e.1, e.2⟩ : ℂ)
  have he : (⟨e.1, e.2⟩ : ℂ) = (e.1 : ℂ) + (e.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [GaussianInt.toComplex_def', scaledRat_cast _ _ hd.1,
    scaledRat_cast _ _ hd.2, he]
  ring

private theorem primrec_nat_power : Primrec₂ (fun d k : ℕ => d ^ k) := by
  have h := Primrec.nat_rec (α := ℕ) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  apply h.of_eq
  intro d k
  induction k with
  | zero => rfl
  | succ k ih => simp [pow_succ, ih]

private theorem primrec_siteValue :
    Primrec (fun p : ℕ × ℕ × ℕ => siteValue p.1 p.2.1 p.2.2) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (primrec_nat_power.comp Primrec.fst (Primrec.snd.comp Primrec.snd))) Primrec.fst

def LatticeHamiltonianDesc.bondAgreement (L site1 site2 d s t : ℕ) : Prop :=
  ∀ k < L * L, k ≠ site1 → k ≠ site2 → siteValue d s k = siteValue d t k

instance (L site1 site2 d s t : ℕ) :
    Decidable (LatticeHamiltonianDesc.bondAgreement L site1 site2 d s t) :=
  inferInstanceAs (Decidable (∀ k < L * L, k ≠ site1 → k ≠ site2 →
    siteValue d s k = siteValue d t k))

theorem LatticeHamiltonianDesc.primrec_bondAgreement (L site1 site2 : ℕ) :
    PrimrecPred (fun p : ℕ × ℕ × ℕ => bondAgreement L site1 site2 p.1 p.2.1 p.2.2) := by
  have hs : Primrec (fun p : ℕ × (ℕ × ℕ × ℕ) =>
      siteValue p.2.1 p.2.2.1 p.1) :=
    primrec_siteValue.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))
  have ht : Primrec (fun p : ℕ × (ℕ × ℕ × ℕ) =>
      siteValue p.2.1 p.2.2.2 p.1) :=
    primrec_siteValue.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))
  have hp : PrimrecRel (fun k (p : ℕ × ℕ × ℕ) =>
      k = site1 ∨ k = site2 ∨ siteValue p.1 p.2.1 k = siteValue p.1 p.2.2 k) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const site1)).or
      ((Primrec.eq.comp Primrec.fst (Primrec.const site2)).or (Primrec.eq.comp hs ht))
  apply (hp.forall_mem_list.comp (Primrec.const (List.range (L * L))) Primrec.id).of_eq
  intro p
  simp only [bondAgreement, List.mem_range, or_iff_not_imp_left, id_eq]

def LatticeHamiltonianDesc.scaledBondEntry (desc : LatticeHamiltonianDesc)
    (L site1 site2 s t : ℕ) : ℤ × ℤ :=
  if bondAgreement L site1 site2 desc.localDim s t then
    desc.scaledInteractionEntry
      ((siteValue desc.localDim s site1 * desc.localDim +
          siteValue desc.localDim s site2) * (desc.localDim * desc.localDim) +
        (siteValue desc.localDim t site1 * desc.localDim +
          siteValue desc.localDim t site2))
  else (0, 0)

theorem LatticeHamiltonianDesc.computable_scaledBondEntry (L site1 site2 : ℕ) :
    Computable₂ (fun desc : LatticeHamiltonianDesc => fun st : ℕ × ℕ =>
      desc.scaledBondEntry L site1 site2 st.1 st.2) := by
  have hd : Primrec (fun p : LatticeHamiltonianDesc × (ℕ × ℕ) => p.1.localDim) :=
    primrec_localDim.comp Primrec.fst
  have hs : Primrec (fun p : LatticeHamiltonianDesc × (ℕ × ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : LatticeHamiltonianDesc × (ℕ × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hsi (k : ℕ) : Primrec (fun p : LatticeHamiltonianDesc × (ℕ × ℕ) =>
      siteValue p.1.localDim p.2.1 k) :=
    primrec_siteValue.comp (hd.pair (hs.pair (Primrec.const k)))
  have hti (k : ℕ) : Primrec (fun p : LatticeHamiltonianDesc × (ℕ × ℕ) =>
      siteValue p.1.localDim p.2.2 k) :=
    primrec_siteValue.comp (hd.pair (ht.pair (Primrec.const k)))
  have hi : Primrec (fun p : LatticeHamiltonianDesc × (ℕ × ℕ) =>
      (siteValue p.1.localDim p.2.1 site1 * p.1.localDim +
        siteValue p.1.localDim p.2.1 site2) * (p.1.localDim * p.1.localDim) +
        (siteValue p.1.localDim p.2.2 site1 * p.1.localDim +
          siteValue p.1.localDim p.2.2 site2)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (hsi site1) hd) (hsi site2))
        (Primrec.nat_mul.comp hd hd))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (hti site1) hd) (hti site2))
  have ha := (primrec_bondAgreement L site1 site2).comp (hd.pair (hs.pair ht))
  change Computable (fun p : LatticeHamiltonianDesc × (ℕ × ℕ) =>
    p.1.scaledBondEntry L site1 site2 p.2.1 p.2.2)
  simpa only [scaledBondEntry, Bool.cond_decide] using
    ha.decide.to_comp.cond
      (computable_scaledInteractionEntry.comp Computable.fst hi.to_comp)
      (Computable.const (0, 0))

theorem LatticeHamiltonianDesc.scaledBondEntry_cast (desc : LatticeHamiltonianDesc)
    (L : ℕ) (site1 site2 : Fin (L * L))
    (s t : Fin (desc.localDim ^ (L * L))) :
    GaussianInt.toComplex (EncodedGaussianMatrix.toGaussian
      (desc.scaledBondEntry L site1 site2 s t)) =
      (desc.commonDenom : ℂ) *
        embedBondInteraction desc.localDim L site1 site2 desc.interaction s t := by
  have hiff : bondAgreement L site1 site2 desc.localDim s t ↔
      ∀ k : Fin (L * L), k ≠ site1 → k ≠ site2 →
        siteValue desc.localDim s k = siteValue desc.localDim t k := by
    constructor
    · intro h k h1 h2
      exact h k k.isLt (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e))
    · intro h k hk h1 h2
      exact h ⟨k, hk⟩ (fun e => h1 (congrArg Fin.val e))
        (fun e => h2 (congrArg Fin.val e))
  have hd : desc.localDim ≠ 0 := by have := desc.localDim_ge; omega
  simp only [scaledBondEntry, embedBondInteraction, dif_neg hd, Matrix.of_apply, ← hiff]
  split_ifs with ha
  · exact desc.scaledInteractionEntry_cast _
  · simp [EncodedGaussianMatrix.toGaussian, GaussianInt.toComplex_def']

noncomputable def LatticeHamiltonianDesc.scaledFiniteVolumeEntry
    (desc : LatticeHamiltonianDesc) (L s t : ℕ) : EncodedGaussianMatrix.Code :=
  EncodedGaussianMatrix.sum ((latticeBonds L).toList.map fun b =>
    desc.scaledBondEntry L b.1 b.2 s t)

theorem LatticeHamiltonianDesc.computable_scaledFiniteVolumeEntry (L : ℕ) :
    Computable₂ (fun desc : LatticeHamiltonianDesc => fun st : ℕ × ℕ =>
      desc.scaledFiniteVolumeEntry L st.1 st.2) := by
  have h (bs : List (Fin (L * L) × Fin (L * L))) :
      Computable₂ (fun desc : LatticeHamiltonianDesc => fun st : ℕ × ℕ =>
        EncodedGaussianMatrix.sum (bs.map fun b =>
          desc.scaledBondEntry L b.1 b.2 st.1 st.2)) := by
    induction bs with
    | nil => exact Computable.const (0, 0)
    | cons b bs ih =>
      exact EncodedGaussianMatrix.primrec_add.to_comp.comp
        (computable_scaledBondEntry L b.1 b.2) ih
  exact h (latticeBonds L).toList

theorem LatticeHamiltonianDesc.scaledFiniteVolumeEntry_cast
    (desc : LatticeHamiltonianDesc) (L : ℕ)
    (s t : Fin (desc.localDim ^ (L * L))) :
    GaussianInt.toComplex (EncodedGaussianMatrix.toGaussian
      (desc.scaledFiniteVolumeEntry L s t)) =
      (desc.commonDenom : ℂ) * desc.finiteVolumeHamiltonian L s t := by
  unfold scaledFiniteVolumeEntry
  rw [EncodedGaussianMatrix.toGaussian_sum, map_list_sum]
  simp only [List.map_map, Function.comp_def, scaledBondEntry_cast]
  rw [List.sum_map_mul_left]
  congr 1
  simp [finiteVolumeHamiltonian, Matrix.sum_apply]

noncomputable def LatticeHamiltonianDesc.scaledFiniteVolumeData
    (desc : LatticeHamiltonianDesc) (L : ℕ) : EncodedGaussianMatrix.Data :=
  let N := desc.localDim ^ (L * L)
  (N, (List.range (N * N)).map fun k => desc.scaledFiniteVolumeEntry L (k / N) (k % N))

theorem LatticeHamiltonianDesc.computable_scaledFiniteVolumeData (L : ℕ) :
    Computable (fun desc : LatticeHamiltonianDesc => desc.scaledFiniteVolumeData L) := by
  unfold scaledFiniteVolumeData
  have hN : Computable (fun desc : LatticeHamiltonianDesc => desc.localDim ^ (L * L)) :=
    (primrec_nat_power.comp primrec_localDim (Primrec.const (L * L))).to_comp
  have hi : Computable (fun p : LatticeHamiltonianDesc × ℕ =>
      (p.2 / p.1.localDim ^ (L * L), p.2 % p.1.localDim ^ (L * L))) :=
    (Computable₂.comp Primrec.nat_div.to_comp Computable.snd
      (Computable.comp hN Computable.fst)).pair
      (Computable₂.comp Primrec.nat_mod.to_comp Computable.snd
        (Computable.comp hN Computable.fst))
  have hc := Computable₂.comp
    (f := fun (desc : LatticeHamiltonianDesc) (st : ℕ × ℕ) =>
      desc.scaledFiniteVolumeEntry L st.1 st.2)
    (g := fun p : LatticeHamiltonianDesc × ℕ => p.1)
    (h := fun p : LatticeHamiltonianDesc × ℕ =>
      (p.2 / p.1.localDim ^ (L * L), p.2 % p.1.localDim ^ (L * L)))
    (computable_scaledFiniteVolumeEntry L) Computable.fst hi
  have hf : Computable₂ (fun desc : LatticeHamiltonianDesc => fun k : ℕ =>
      desc.scaledFiniteVolumeEntry L (k / desc.localDim ^ (L * L))
        (k % desc.localDim ^ (L * L))) := hc
  exact hN.pair (computable_range_map (Primrec.nat_mul.to_comp.comp hN hN) hf)

theorem LatticeHamiltonianDesc.scaledFiniteVolumeData_entry
    (desc : LatticeHamiltonianDesc) (L : ℕ)
    (i j : Fin (desc.localDim ^ (L * L))) :
    EncodedGaussianMatrix.entry (desc.scaledFiniteVolumeData L) i j =
      desc.scaledFiniteVolumeEntry L i j := by
  let N := desc.localDim ^ (L * L)
  have hN : 0 < N := pow_pos (by have := desc.localDim_ge; omega) _
  have hi : (i : ℕ) < N := i.isLt
  have hj : (j : ℕ) < N := j.isLt
  have hk : (i : ℕ) * N + j < N * N := by nlinarith
  change ((List.range (N * N)).map fun k =>
    desc.scaledFiniteVolumeEntry L (k / N) (k % N)).getD ((i : ℕ) * N + j) (0, 0) = _
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range]
  have hdiv : ((i : ℕ) * N + j) / N = i := by
    apply Nat.div_eq_of_lt_le
    · omega
    · nlinarith
  have hmod : ((i : ℕ) * N + j) % N = j := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

theorem LatticeHamiltonianDesc.scaledFiniteVolumeData_toMatrix
    (desc : LatticeHamiltonianDesc) (L : ℕ) :
    (EncodedGaussianMatrix.toMatrix (desc.scaledFiniteVolumeData L)).map
      GaussianInt.toComplex =
        (desc.commonDenom : ℂ) • desc.finiteVolumeHamiltonian L := by
  funext i j
  change GaussianInt.toComplex (EncodedGaussianMatrix.toGaussian
    (EncodedGaussianMatrix.entry (desc.scaledFiniteVolumeData L) i j)) =
    (desc.commonDenom : ℂ) * desc.finiteVolumeHamiltonian L i j
  exact (congrArg (GaussianInt.toComplex ∘ EncodedGaussianMatrix.toGaussian)
    (desc.scaledFiniteVolumeData_entry L i j)).trans
      (desc.scaledFiniteVolumeEntry_cast L i j)

theorem LatticeHamiltonianDesc.scaledFiniteVolumeData_isHermitian_iff
    (desc : LatticeHamiltonianDesc) (L : ℕ) :
    ((EncodedGaussianMatrix.toMatrix (desc.scaledFiniteVolumeData L)).map
      GaussianInt.toComplex).IsHermitian ↔ (desc.finiteVolumeHamiltonian L).IsHermitian := by
  rw [scaledFiniteVolumeData_toMatrix]
  have hD : (desc.commonDenom : ℝ) ≠ 0 := by exact_mod_cast desc.commonDenom_pos.ne'
  convert HermitianPositiveScaling.isHermitian_complex_smul_iff
    (desc.finiteVolumeHamiltonian L) hD using 1
  simp only [Complex.ofReal_natCast]
  rfl

theorem LatticeHamiltonianDesc.finiteVolumeHasGap_iff_scaled_eigenvalues
    (desc : LatticeHamiltonianDesc) (L : ℕ) (hN : 2 ≤ desc.localDim ^ (L * L))
    (hA : (desc.finiteVolumeHamiltonian L).IsHermitian)
    (hB : ((EncodedGaussianMatrix.toMatrix (desc.scaledFiniteVolumeData L)).map
      GaussianInt.toComplex).IsHermitian) :
    desc.finiteVolumeHasGap L ↔
      hB.eigenvalues₀ ⟨desc.localDim ^ (L * L) - 1, by
        rw [Fintype.card_fin]
        change desc.localDim ^ (L * L) - 1 < desc.localDim ^ (L * L)
        omega⟩ <
      hB.eigenvalues₀ ⟨desc.localDim ^ (L * L) - 2, by
        rw [Fintype.card_fin]
        change desc.localDim ^ (L * L) - 2 < desc.localDim ^ (L * L)
        omega⟩ := by
  have hD : (0 : ℝ) < desc.commonDenom := by exact_mod_cast desc.commonDenom_pos
  have heq := desc.scaledFiniteVolumeData_toMatrix L
  have hs := HermitianPositiveScaling.gap_pos_iff_of_eq_complex_smul hA hB hD
    (by
      convert heq using 1
      simp only [Complex.ofReal_natCast]
      rfl)
    ⟨desc.localDim ^ (L * L) - 2, by simp only [Fintype.card_fin]; omega⟩
    ⟨desc.localDim ^ (L * L) - 1, by simp only [Fintype.card_fin]; omega⟩
  convert hs.symm using 1 <;>
    simp only [finiteVolumeHasGap, finiteVolumeGap, dif_neg (not_lt.mpr hN),
      dif_pos hA, gt_iff_lt, sub_pos]
  all_goals rfl

theorem LatticeHamiltonianDesc.finiteVolumeHasGap_iff_matrixGap
    (desc : LatticeHamiltonianDesc) (L : ℕ) :
    desc.finiteVolumeHasGap L ↔
      FiniteMatrixGap.HasBottomGap (desc.scaledFiniteVolumeData L) := by
  by_cases hN : 2 ≤ desc.localDim ^ (L * L)
  · by_cases hA : (desc.finiteVolumeHamiltonian L).IsHermitian
    · have hB := (desc.scaledFiniteVolumeData_isHermitian_iff L).mpr hA
      exact (desc.finiteVolumeHasGap_iff_scaled_eigenvalues L hN hA hB).trans
        (FiniteMatrixGap.hasBottomGap_iff (desc.scaledFiniteVolumeData L) hN hB).symm
    · constructor
      · intro h
        simp only [finiteVolumeHasGap, finiteVolumeGap, dif_neg (not_lt.mpr hN),
          dif_neg hA, gt_iff_lt, lt_self_iff_false] at h
      · rintro ⟨_, hB, _⟩
        exact (hA ((desc.scaledFiniteVolumeData_isHermitian_iff L).mp hB)).elim
  · constructor
    · intro h
      simp only [finiteVolumeHasGap, finiteVolumeGap, dif_pos (Nat.lt_of_not_ge hN),
        gt_iff_lt, lt_self_iff_false] at h
    · rintro ⟨hN', _, _⟩
      exact (hN hN').elim

theorem LatticeHamiltonianDesc.computable_finiteVolumeHasGap (L : ℕ) :
    ComputablePred (fun desc : LatticeHamiltonianDesc => desc.finiteVolumeHasGap L) := by
  classical
  have hc := Computable.comp
    (f := fun d : EncodedGaussianMatrix.Data => decide (FiniteMatrixGap.HasBottomGap d))
    (g := fun desc : LatticeHamiltonianDesc => desc.scaledFiniteVolumeData L)
    FiniteMatrixGap.computable_hasBottomGap.decide (computable_scaledFiniteVolumeData L)
  exact hc.computablePred.of_eq (fun desc => (desc.finiteVolumeHasGap_iff_matrixGap L).symm)

private def finiteVolumeAssemblyControl : LatticeHamiltonianDesc where
  localDim := 2
  localDim_ge := by decide
  interactionData := [(0, 0), (1, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1 / 2, 0)]
  interactionData_length := by decide

private theorem latticeBonds_one : latticeBonds 1 = {(0, 0)} := by decide

private theorem finiteVolumeAssemblyControl_not_hermitian :
    ¬ finiteVolumeAssemblyControl.interaction.IsHermitian := by
  intro h
  have he := congrArg Complex.re (h.apply (0 : Fin 4) (1 : Fin 4))
  norm_num [LatticeHamiltonianDesc.interaction,
    finiteVolumeAssemblyControl] at he

private theorem finiteVolumeAssemblyControl_matrix :
    finiteVolumeAssemblyControl.finiteVolumeHamiltonian 1 = Matrix.diagonal
      (fun i : Fin 2 => if i.val = 0 then (0 : ℂ) else 1 / 2) := by
  rw [LatticeHamiltonianDesc.finiteVolumeHamiltonian, latticeBonds_one, Finset.sum_singleton]
  apply Matrix.ext
  intro i j
  have hguard : ∀ k : Fin (1 * 1), k ≠ 0 → k ≠ 0 →
      siteValue 2 i.val k.val = siteValue 2 j.val k.val := by
    intro k hk
    have he : k = 0 := by apply Fin.ext; have := k.isLt; omega
    exact (hk he).elim
  change embedBondInteraction 2 1 0 0 finiteVolumeAssemblyControl.interaction i j = _
  simp only [embedBondInteraction, dif_neg (by decide : (2 : ℕ) ≠ 0),
    Matrix.of_apply, if_pos hguard]
  fin_cases i <;> fin_cases j
  all_goals first
    | change (⟨(0 : ℚ), (0 : ℚ)⟩ : ℂ) = (0 : ℂ)
      apply Complex.ext <;> norm_num
    | change (⟨(1 / 2 : ℚ), (0 : ℚ)⟩ : ℂ) = (1 / 2 : ℂ)
      apply Complex.ext <;> norm_num

private theorem finiteVolumeAssemblyControl_hermitian :
    (finiteVolumeAssemblyControl.finiteVolumeHamiltonian 1).IsHermitian := by
  rw [finiteVolumeAssemblyControl_matrix]
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  by_cases hi : i.val = 0 <;> simp [hi, IsSelfAdjoint]

example : finiteVolumeAssemblyControl.commonDenom = 2 := by norm_num
  [LatticeHamiltonianDesc.commonDenom, finiteVolumeAssemblyControl]

example : (latticeBonds 1).card = 1 := by decide
example : latticeBonds 0 = ∅ := by decide

assert_pure_kernel LatticeHamiltonianDesc.primrec_localDim
assert_pure_kernel LatticeHamiltonianDesc.primrec_interactionData
assert_pure_kernel LatticeHamiltonianDesc.computable_commonDenom
assert_pure_kernel LatticeHamiltonianDesc.commonDenom_pos
assert_pure_kernel LatticeHamiltonianDesc.den_dvd_commonDenom
assert_pure_kernel LatticeHamiltonianDesc.computable_scaledInteractionEntry
assert_pure_kernel LatticeHamiltonianDesc.scaledInteractionEntry_cast
assert_pure_kernel LatticeHamiltonianDesc.primrec_bondAgreement
assert_pure_kernel LatticeHamiltonianDesc.computable_scaledBondEntry
assert_pure_kernel LatticeHamiltonianDesc.scaledBondEntry_cast
assert_pure_kernel LatticeHamiltonianDesc.computable_scaledFiniteVolumeEntry
assert_pure_kernel LatticeHamiltonianDesc.scaledFiniteVolumeEntry_cast
assert_pure_kernel LatticeHamiltonianDesc.computable_scaledFiniteVolumeData
assert_pure_kernel LatticeHamiltonianDesc.scaledFiniteVolumeData_entry
assert_pure_kernel LatticeHamiltonianDesc.scaledFiniteVolumeData_toMatrix
assert_pure_kernel LatticeHamiltonianDesc.scaledFiniteVolumeData_isHermitian_iff
assert_pure_kernel LatticeHamiltonianDesc.finiteVolumeHasGap_iff_scaled_eigenvalues
assert_pure_kernel LatticeHamiltonianDesc.finiteVolumeHasGap_iff_matrixGap
assert_pure_kernel LatticeHamiltonianDesc.computable_finiteVolumeHasGap
assert_pure_kernel finiteVolumeAssemblyControl_not_hermitian
assert_pure_kernel finiteVolumeAssemblyControl_matrix
assert_pure_kernel finiteVolumeAssemblyControl_hermitian

private theorem finite_lattice_gap_decidable_axiom (L : ℕ) (_hL : 0 < L) :
    ComputablePred (fun desc : LatticeHamiltonianDesc =>
      desc.finiteVolumeHasGap L) :=
  LatticeHamiltonianDesc.computable_finiteVolumeHasGap L

theorem finite_lattice_gap_decidable (L : ℕ) (_hL : 0 < L) :
    ComputablePred (fun desc : LatticeHamiltonianDesc =>
      desc.finiteVolumeHasGap L) :=
  finite_lattice_gap_decidable_axiom L _hL

assert_pure_kernel finite_lattice_gap_decidable_axiom
assert_pure_kernel finite_lattice_gap_decidable

assert_no_sorry spectral_gap_undecidable_of_halting_iff_gapped
assert_pure_kernel spectral_gap_undecidable_of_halting_iff_gapped
assert_pure_kernel CubittPerezWolfTheorem1Property.spectral_gap_undecidable
assert_pure_kernel halting_iff_gapped_not_halting_iff_gapless

end PhysProof

namespace PhysProof
assert_no_sorry LatticeHamiltonianDesc.equivSubtype
assert_no_sorry isValidLHDData_primrec
assert_no_sorry embedBondInteraction_isHermitian
assert_no_sorry LatticeHamiltonianDesc.finiteVolumeHamiltonian_isHermitian
assert_no_sorry gap_detector_correct_but_not_universal
assert_no_sorry spectral_gap_halting_reduction
assert_no_sorry spectral_gap_halting_reduction_unconditional
assert_no_sorry spectral_gap_undecidable
assert_no_sorry finite_lattice_gap_decidable
assert_no_sorry cubittPerezWolfEncodingProperty
assert_no_sorry CubittPerezWolfEncodingProperty.encode
assert_no_sorry CubittPerezWolfEncodingProperty.computable
assert_no_sorry CubittPerezWolfEncodingProperty.halting
assert_no_sorry CubittPerezWolfEncodingProperty.halting_at
assert_no_sorry CubittPerezWolfEncodingProperty.halts_implies_gapless
assert_no_sorry CubittPerezWolfEncodingProperty.gapless_implies_halts
assert_no_sorry CubittPerezWolfEncodingProperty.gapped_implies_loops
assert_no_sorry CubittPerezWolfEncodingProperty.toExistential
end PhysProof
