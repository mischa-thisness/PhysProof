import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Lattice Gauge Theory — Regularize gauge theory on the periodic lattice (ℤ/L)^d (ℤ^d for L = 0); preserves gauge invariance exactly. -/

namespace PhysProof.Constructive

variable (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]

def LatticeSites (d : ℕ) (L : ℕ) : Type := Fin d → ZMod L

structure LatticeLinkVar (d : ℕ) (L : ℕ) where
  site : Fin d → ZMod L
  direction : Fin d

def trivialLatticeLinkVar (d L : ℕ) (hd : 0 < d) : LatticeLinkVar d L where
  site := fun _ => 0
  direction := ⟨0, hd⟩

theorem latticeLinkVar_nonempty (d L : ℕ) (hd : 0 < d) :
    Nonempty (LatticeLinkVar d L) :=
  ⟨trivialLatticeLinkVar d L hd⟩

assert_pure_kernel latticeLinkVar_nonempty

theorem latticeLinkVar_isEmpty_zero (L : ℕ) : IsEmpty (LatticeLinkVar 0 L) :=
  ⟨fun ℓ => ℓ.direction.elim0⟩

assert_no_sorry latticeLinkVar_isEmpty_zero

theorem latticeSites_card (d L : ℕ) [NeZero L] : Fintype.card (Fin d → ZMod L) = L ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

assert_pure_kernel latticeSites_card

def GaugeConfig (d : ℕ) (L : ℕ) (G : Type*) := LatticeLinkVar d L → G

structure Plaquette (d : ℕ) (L : ℕ) where
  site : Fin d → ZMod L
  dir1 : Fin d
  dir2 : Fin d
  distinct : dir1 ≠ dir2

def trivialPlaquette (d L : ℕ) (hd : 2 ≤ d) : Plaquette d L where
  site := fun _ => 0
  dir1 := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  dir2 := ⟨1, hd⟩
  distinct := fun h => Nat.zero_ne_one (congrArg Fin.val h)

theorem plaquette_nonempty (d L : ℕ) (hd : 2 ≤ d) : Nonempty (Plaquette d L) :=
  ⟨trivialPlaquette d L hd⟩

assert_pure_kernel plaquette_nonempty

theorem plaquette_isEmpty_of_le_one (d L : ℕ) (hd : d ≤ 1) : IsEmpty (Plaquette d L) :=
  ⟨fun p => p.distinct (Fin.ext (by have := p.dir1.isLt; have := p.dir2.isLt; omega))⟩

assert_no_sorry plaquette_isEmpty_of_le_one

def plaquetteVariable {L : ℕ}
    (config : GaugeConfig d L G)
    (p : Plaquette d L) : G :=
  let shift (s : Fin d → ZMod L) (dir : Fin d) : Fin d → ZMod L :=
    fun dim => s dim + if dim = dir then 1 else 0
  config ⟨p.site, p.dir1⟩ *
    config ⟨shift p.site p.dir1, p.dir2⟩ *
    (config ⟨shift p.site p.dir2, p.dir1⟩)⁻¹ *
    (config ⟨p.site, p.dir2⟩)⁻¹

noncomputable def wilsonAction {L : ℕ}
    (β : ℝ)
    (tr : G → ℂ)
    (dimRep : ℕ)
    (plaquettes : Finset (Plaquette d L))
    (config : GaugeConfig d L G) : ℝ :=
  β * ∑ p ∈ plaquettes,
    (1 - (1 / (dimRep : ℝ)) * (tr (plaquetteVariable d G config p)).re)

def GaugeTransformLattice (d : ℕ) (L : ℕ) (G : Type*) :=
  (Fin d → ZMod L) → G

theorem plaquetteVariable_gauge_transform {L : ℕ}
    (config config' : GaugeConfig d L G) (g : GaugeTransformLattice d L G)
    (hconfig' : ∀ ℓ : LatticeLinkVar d L,
      config' ℓ = g ℓ.site * config ℓ *
        (g (fun dim => ℓ.site dim + if dim = ℓ.direction then 1 else 0))⁻¹)
    (p : Plaquette d L) :
    plaquetteVariable d G config' p = g p.site * plaquetteVariable d G config p * (g p.site)⁻¹ := by
  simp only [plaquetteVariable]
  simp only [hconfig']
  have hshift_comm :
    (fun dim => (fun dim' => p.site dim' + if dim' = p.dir1 then 1 else 0) dim +
      if dim = p.dir2 then 1 else 0) =
    (fun dim => (fun dim' => p.site dim' + if dim' = p.dir2 then 1 else 0) dim +
      if dim = p.dir1 then 1 else 0) := by
    ext dim
    ring
  simp only [mul_inv_rev, inv_inv]
  rw [hshift_comm]
  group

theorem wilsonAction_gauge_invariant {L : ℕ}
    (β : ℝ) (tr : G → ℂ) (dimRep : ℕ)
    (plaquettes : Finset (Plaquette d L))
    (config config' : GaugeConfig d L G) (g : GaugeTransformLattice d L G)
    (hconfig' : ∀ ℓ : LatticeLinkVar d L,
      config' ℓ = g ℓ.site * config ℓ *
        (g (fun dim => ℓ.site dim + if dim = ℓ.direction then 1 else 0))⁻¹)
    (htr_conj : ∀ (a b : G), tr (a * b * a⁻¹) = tr b) :
    wilsonAction d G β tr dimRep plaquettes config' =
      wilsonAction d G β tr dimRep plaquettes config := by
  unfold wilsonAction
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  congr 1
  have h := plaquetteVariable_gauge_transform d G config config' g hconfig' p
  rw [h, htr_conj]

def wilsonLoop {L : ℕ}
    (tr : G → ℂ)
    (config : GaugeConfig d L G)
    (loop : List (LatticeLinkVar d L)) : ℂ :=
  tr (loop.foldl (fun acc l => acc * config l) 1)

noncomputable def LatticeMassGap
    (ev₀ ev₁ : ℝ)
    (a : ℝ)
    : ℝ :=
  -Real.log (ev₁ / ev₀) / a

theorem plaquetteVariable_trivialConfig {L : ℕ}
    (p : Plaquette d L) :
    plaquetteVariable d G (fun _ => (1 : G)) p = 1 := by
  simp [plaquetteVariable]

theorem wilsonAction_trivialConfig {L : ℕ}
    (β : ℝ) (tr : G → ℂ) (dimRep : ℕ) (hdim : 0 < dimRep)
    (plaquettes : Finset (Plaquette d L))
    (htr_id : tr 1 = (dimRep : ℂ)) :
    wilsonAction d G β tr dimRep plaquettes (fun _ => (1 : G)) = 0 := by
  simp only [wilsonAction, plaquetteVariable_trivialConfig, htr_id]
  have hdimR : (dimRep : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hdimR]

theorem wilsonLoop_nil {L : ℕ}
    (tr : G → ℂ) (config : GaugeConfig d L G) :
    wilsonLoop d G tr config [] = tr 1 := by
  simp [wilsonLoop]

theorem wilsonLoop_singleton {L : ℕ}
    (tr : G → ℂ) (config : GaugeConfig d L G)
    (ℓ : LatticeLinkVar d L) :
    wilsonLoop d G tr config [ℓ] = tr (config ℓ) := by
  simp [wilsonLoop]

theorem latticeMassGap_pos
    (ev₀ ev₁ a : ℝ) (hev₀ : 0 < ev₀) (hev₁ : 0 < ev₁)
    (ha : 0 < a) (hratio : ev₁ < ev₀) :
    0 < LatticeMassGap ev₀ ev₁ a := by
  unfold LatticeMassGap
  rw [neg_div, neg_pos]
  apply div_neg_of_neg_of_pos
  · exact Real.log_neg (by positivity) ((div_lt_one hev₀).mpr hratio)
  · exact ha

theorem wilsonAction_scale {L : ℕ}
    (α β : ℝ) (tr : G → ℂ) (dimRep : ℕ)
    (plaquettes : Finset (Plaquette d L))
    (config : GaugeConfig d L G) :
    wilsonAction d G (α * β) tr dimRep plaquettes config =
      α * wilsonAction d G β tr dimRep plaquettes config := by
  simp [wilsonAction, mul_assoc]

theorem wilsonAction_zero_coupling {L : ℕ}
    (tr : G → ℂ) (dimRep : ℕ)
    (plaquettes : Finset (Plaquette d L))
    (config : GaugeConfig d L G) :
    wilsonAction d G 0 tr dimRep plaquettes config = 0 := by
  simp [wilsonAction]

theorem wilsonLoop_foldl_append {L : ℕ}
    (config : GaugeConfig d L G)
    (γ₁ γ₂ : List (LatticeLinkVar d L)) :
    (γ₁ ++ γ₂).foldl (fun acc l => acc * config l) (1 : G) =
      γ₂.foldl (fun acc l => acc * config l)
        (γ₁.foldl (fun acc l => acc * config l) 1) := by
  rw [List.foldl_append]

noncomputable def polyakovLoop {L : ℕ}
    (Nt : ℕ)
    (tr : G → ℂ)
    (config : GaugeConfig d L G)
    (spatialPos : Fin d → ZMod L)
    (temporalDir : Fin d) : ℂ :=
  let temporalLinks : List (LatticeLinkVar d L) :=
    (List.range Nt).map fun t =>
      { site := fun dim => if dim = temporalDir then (t : ZMod L) else spatialPos dim
        direction := temporalDir }
  wilsonLoop d G tr config temporalLinks

theorem polyakovLoop_trivialConfig {L : ℕ}
    (Nt : ℕ) (tr : G → ℂ)
    (spatialPos : Fin d → ZMod L) (temporalDir : Fin d) :
    polyakovLoop d G Nt tr
      (fun (_ : LatticeLinkVar d L) => (1 : G))
      spatialPos temporalDir = tr 1 := by
  simp [polyakovLoop, wilsonLoop]

noncomputable def creutzRatio (W : ℕ → ℕ → ℝ) (I J : ℕ) : ℝ :=
  -Real.log (W I J * W (I - 1) (J - 1) / (W I (J - 1) * W (I - 1) J))

noncomputable def stringTension (W : ℕ → ℕ → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n => creutzRatio W n n)

structure WilsonLoopExpectation where
  expectation : ℕ → ℕ → ℝ
  expectation_pos : ∀ I J, 0 < expectation I J
  expectation_le_one : ∀ I J, expectation I J ≤ 1

theorem creutzRatio_areaLaw (σ : ℝ) (I J : ℕ)
    (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (fun i j => Real.exp (-σ * ↑i * ↑j)) I J = σ := by
  unfold creutzRatio
  dsimp only []
  have he1 : Real.exp (-σ * ↑I * ↑J) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have he2 : Real.exp (-σ * ↑(I - 1) * ↑(J - 1)) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  have he3 : Real.exp (-σ * ↑I * ↑(J - 1)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have he4 : Real.exp (-σ * ↑(I - 1) * ↑J) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  rw [Real.log_div (mul_ne_zero he1 he2) (mul_ne_zero he3 he4)]
  rw [Real.log_mul he1 he2, Real.log_mul he3 he4]
  simp only [Real.log_exp]
  have hIR : (↑(I - 1) : ℝ) = (↑I : ℝ) - 1 := by
    rw [Nat.cast_sub hI]; simp
  have hJR : (↑(J - 1) : ℝ) = (↑J : ℝ) - 1 := by
    rw [Nat.cast_sub hJ]; simp
  rw [hIR, hJR]
  ring

theorem areaLaw_implies_confinement (σ : ℝ) (hσ : 0 < σ)
    (I J : ℕ) (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    0 < creutzRatio (fun i j => Real.exp (-σ * ↑i * ↑j)) I J := by
  rw [creutzRatio_areaLaw σ I J hI hJ]
  exact hσ

theorem perimeterLaw_creutzRatio_zero (μ : ℝ) (I J : ℕ)
    (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    creutzRatio (fun i j => Real.exp (-μ * (2 * ↑i + 2 * ↑j))) I J = 0 := by
  unfold creutzRatio
  dsimp only []
  have he1 : Real.exp (-μ * (2 * ↑I + 2 * ↑J)) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  have he2 : Real.exp (-μ * (2 * ↑(I - 1) + 2 * ↑(J - 1))) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  have he3 : Real.exp (-μ * (2 * ↑I + 2 * ↑(J - 1))) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  have he4 : Real.exp (-μ * (2 * ↑(I - 1) + 2 * ↑J)) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  rw [Real.log_div (mul_ne_zero he1 he2) (mul_ne_zero he3 he4)]
  rw [Real.log_mul he1 he2, Real.log_mul he3 he4]
  simp only [Real.log_exp]
  have hIR : (↑(I - 1) : ℝ) = (↑I : ℝ) - 1 := by
    rw [Nat.cast_sub hI]; simp
  have hJR : (↑(J - 1) : ℝ) = (↑J : ℝ) - 1 := by
    rw [Nat.cast_sub hJ]; simp
  rw [hIR, hJR]
  ring

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry LatticeMassGap
assert_no_sorry plaquetteVariable
assert_no_sorry plaquetteVariable_gauge_transform
assert_no_sorry wilsonAction
assert_no_sorry wilsonAction_gauge_invariant
assert_no_sorry wilsonLoop
assert_no_sorry creutzRatio
assert_no_sorry polyakovLoop
assert_no_sorry polyakovLoop_trivialConfig
assert_no_sorry creutzRatio_areaLaw
assert_no_sorry areaLaw_implies_confinement
assert_no_sorry perimeterLaw_creutzRatio_zero
end PhysProof.Constructive
