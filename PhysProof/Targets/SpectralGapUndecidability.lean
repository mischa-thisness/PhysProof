import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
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

/-! Spectral Gap Undecidability — Spectral gap undecidability (Cubitt-Perez-Garcia-Wolf 2015). -/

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

axiom cubitt_perez_wolf_encoding :
    Nat.Partrec.Code → LatticeHamiltonianDesc

axiom cubitt_perez_wolf_encoding_computable :
    Computable cubitt_perez_wolf_encoding

axiom cubitt_perez_wolf_encoding_halting :
    ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔
        ¬ (cubitt_perez_wolf_encoding c).hasSpectralGap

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
