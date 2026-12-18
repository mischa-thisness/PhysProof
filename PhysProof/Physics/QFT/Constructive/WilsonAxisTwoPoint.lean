import PhysProof.Physics.QFT.Constructive.WilsonLatticeSeparation
import PhysProof.Physics.QFT.Constructive.WilsonTorusSymmetry
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Axis Two Point — claude-wilson-axis-two-point-2026-10-16. The covariance of two plaquette observables W_(x,π) and W_(x+n·μ̂,π) on the periodic lattice. -/

noncomputable section

namespace PhysProof.WilsonAxisTwoPoint

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs
open LatticeRectangle WilsonPlaquetteGraph WilsonActivatedConnectivity
open WilsonActivatedConnectionBound WilsonStrongCouplingDecay WilsonLatticeSeparation
open WilsonTorusSymmetry WilsonTorusGauge

abbrev axisPlaq {d L : ℕ} (x : Site d L) (π : DirPair d) (μ : Fin d) (n : ℕ) :
    TorusPlaq d L :=
  (shiftBy x μ n, π)

theorem axisPlaq_zero {d L : ℕ} (x : Site d L) (π : DirPair d) (μ : Fin d) :
    axisPlaq x π μ 0 = (x, π) := by
  simp only [axisPlaq, shiftBy_zero]

theorem cyclicDist_add_natCast {L : ℕ} [NeZero L] (a : ZMod L) (n : ℕ) (h : 2 * n ≤ L) :
    cyclicDist a (a + (n : ZMod L)) = n := by
  have hL := NeZero.pos L
  have hlt : n < L := by omega
  rw [cyclicDist_eq_min_sub]
  have h1 : a + (n : ZMod L) - a = (n : ZMod L) := by ring
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

theorem siteDistSup_shiftBy_eq {d L : ℕ} [NeZero L] (x : Site d L) (μ : Fin d) (n : ℕ)
    (h : 2 * n ≤ L) : siteDistSup x (shiftBy x μ n) = n := by
  have hμ : shiftBy x μ n μ = x μ + (n : ZMod L) := by
    simp only [shiftBy, Function.update_self]
  apply le_antisymm
  · apply siteDistSup_le
    intro i
    by_cases hi : i = μ
    · subst hi
      rw [hμ]
      exact (cyclicDist_add_natCast _ _ h).le
    · simp only [shiftBy, Function.update_of_ne hi, cyclicDist_self]
      exact Nat.zero_le _
  · have := cyclicDist_le_siteDistSup x (shiftBy x μ n) μ
    rw [hμ, cyclicDist_add_natCast _ _ h] at this
    exact this

theorem siteDistSup_le_half {d L : ℕ} [NeZero L] (x y : Site d L) :
    2 * siteDistSup x y ≤ L := by
  have h : siteDistSup x y ≤ L / 2 := siteDistSup_le fun i => by
    have := cyclicDist_le_half (x i) (y i)
    omega
  omega

theorem axis_exponent_cap {n k L : ℕ} (hk : 2 * k + 4 ≤ n) (hL : 2 * n ≤ L) :
    4 * k + 8 ≤ L := by
  omega

theorem siteDistSup_axisSupports_ge {d L : ℕ} [NeZero L] (x : Site d L) (π : DirPair d)
    (μ : Fin d) (n : ℕ) (hL : 2 * n ≤ L) :
    ∀ e ∈ plaqEdges (x, π), ∀ f ∈ plaqEdges (axisPlaq x π μ n),
      n ≤ siteDistSup e.1 f.1 + 2 := by
  intro e he f hf
  have he' : siteDistSup e.1 x ≤ 1 := siteDistSup_plaqEdge_le he
  have hf' : siteDistSup f.1 (shiftBy x μ n) ≤ 1 := siteDistSup_plaqEdge_le hf
  have h1 := siteDistSup_triangle x e.1 (shiftBy x μ n)
  have h2 := siteDistSup_triangle e.1 f.1 (shiftBy x μ n)
  rw [siteDistSup_comm x e.1] at h1
  have h3 := siteDistSup_shiftBy_eq x μ n hL
  omega

theorem disjoint_axisSupports {d L : ℕ} [NeZero L] (x : Site d L) (π : DirPair d) (μ : Fin d)
    {n : ℕ} (hn : 3 ≤ n) (hL : 2 * n ≤ L) :
    Disjoint (plaqEdges (x, π)) (plaqEdges (axisPlaq x π μ n)) :=
  Finset.disjoint_left.mpr fun e he hf => by
    have := siteDistSup_axisSupports_ge x π μ n hL e he e hf
    rw [siteDistSup_self] at this
    omega

theorem separatedAt_axisSupports {d L : ℕ} [NeZero L] (x : Site d L) (π : DirPair d)
    (μ : Fin d) {n k : ℕ} (hk : 2 * k + 4 ≤ n) (hL : 2 * n ≤ L) :
    SeparatedAt (plaqEdges (x, π)) (plaqEdges (axisPlaq x π μ n)) k :=
  separatedAt_of_siteDist _ _ k fun e he f hf => by
    have := siteDistSup_axisSupports_ge x π μ n hL e he f hf
    omega

theorem abs_axisTwoPoint_uniform {N L : ℕ} [NeZero L] (x : Site 4 L) (π : DirPair 4)
    (μ : Fin 4) {n k : ℕ} (hk : 2 * k + 4 ≤ n) (hL : 2 * n ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    |covariance (plaqObservable (N := N) (plaqTuple (x, π)))
      (plaqObservable (plaqTuple (axisPlaq x π μ n)))
      (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      (12 / 5 : ℝ) * Real.exp (-Real.log 2 * (k : ℝ)) := by
  have h := abs_covariance_four_uniform_of_siteDist (N := N)
    (plaqEdges (x, π)) (plaqEdges (axisPlaq x π μ n))
    (disjoint_axisSupports x π μ (by omega) hL) k
    (fun e he f hf => by
      have := siteDistSup_axisSupports_ge x π μ n hL e he f hf
      omega)
    (K := 4) (card_plaqEdges_le _) hβ hβsmall
    (continuous_plaqObservable _).measurable (continuous_plaqObservable _).measurable
    (plaqObservable_dependsOn _) (plaqObservable_dependsOn _)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (abs_plaqObservable_le_one_general _) (abs_plaqObservable_le_one_general _)
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

theorem abs_axisTwoPoint_exponential {N L : ℕ} [NeZero L] (x : Site 4 L) (π : DirPair 4)
    (μ : Fin 4) {n k : ℕ} (hk : 2 * k + 4 ≤ n) (hL : 2 * n ≤ L)
    {β : ℝ} (hβ : 0 < β) (hβsmall : β < 1 / 80) :
    |covariance (plaqObservable (N := N) (plaqTuple (x, π)))
      (plaqObservable (plaqTuple (axisPlaq x π μ n)))
      (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      (12 * 4 * activationBound (2 * β) / (1 - 20 * activationBound (2 * β))) *
        Real.exp (-decayRate β * (k : ℝ)) := by
  have h := abs_covariance_four_exponential_of_siteDist (N := N)
    (plaqEdges (x, π)) (plaqEdges (axisPlaq x π μ n))
    (disjoint_axisSupports x π μ (by omega) hL) k
    (fun e he f hf => by
      have := siteDistSup_axisSupports_ge x π μ n hL e he f hf
      omega)
    (K := 4) (card_plaqEdges_le _) hβ hβsmall
    (continuous_plaqObservable _).measurable (continuous_plaqObservable _).measurable
    (plaqObservable_dependsOn _) (plaqObservable_dependsOn _)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (abs_plaqObservable_le_one_general _) (abs_plaqObservable_le_one_general _)
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

theorem abs_axisTwoPoint_uniform_floor {N L : ℕ} [NeZero L] (x : Site 4 L) (π : DirPair 4)
    (μ : Fin 4) {n : ℕ} (hn : 4 ≤ n) (hL : 2 * n ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    |covariance (plaqObservable (N := N) (plaqTuple (x, π)))
      (plaqObservable (plaqTuple (axisPlaq x π μ n)))
      (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      (12 / 5 : ℝ) * Real.exp (-Real.log 2 * (((n - 4) / 2 : ℕ) : ℝ)) :=
  abs_axisTwoPoint_uniform x π μ (k := (n - 4) / 2) (by omega) hL hβ hβsmall

theorem abs_axisTwoPoint_uniform_real {N L : ℕ} [NeZero L] (x : Site 4 L) (π : DirPair 4)
    (μ : Fin 4) {n : ℕ} (hn : 4 ≤ n) (hL : 2 * n ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    |covariance (plaqObservable (N := N) (plaqTuple (x, π)))
      (plaqObservable (plaqTuple (axisPlaq x π μ n)))
      (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      (12 / 5 : ℝ) * Real.exp (-(Real.log 2 / 2) * ((n : ℝ) - 5)) := by
  refine (abs_axisTwoPoint_uniform_floor x π μ hn hL hβ hβsmall).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hk : (n : ℝ) ≤ 2 * (((n - 4) / 2 : ℕ) : ℝ) + 5 := by
    have : n ≤ 2 * ((n - 4) / 2) + 5 := by omega
    exact_mod_cast this
  have h2 : Real.log 2 * ((n : ℝ) - 5) ≤ Real.log 2 * (2 * (((n - 4) / 2 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) log_two_pos.le
  linarith

theorem mapDirPair_refl {d : ℕ} (π : DirPair d) : mapDirPair (Equiv.refl (Fin d)) π = π := by
  apply Subtype.ext
  simp [mapDirPair, π.property]

theorem affinePlaquette_refl {d L : ℕ} (t : Site d L) (p : TorusPlaq d L) :
    affinePlaquette (Equiv.refl _) t p = (affineSite (Equiv.refl _) t p.1, p.2) :=
  Prod.ext rfl (mapDirPair_refl _)

theorem affineSite_refl_zero {d L : ℕ} (t : Site d L) :
    affineSite (Equiv.refl _) t 0 = t := by
  funext j
  simp [affineSite]

theorem affineSite_refl_shiftBy_zero {d L : ℕ} (t : Site d L) (μ : Fin d) (n : ℕ) :
    affineSite (Equiv.refl _) t (shiftBy 0 μ n) = shiftBy t μ n := by
  funext j
  by_cases hj : j = μ
  · subst hj
    simp [affineSite, shiftBy, add_comm]
  · simp [affineSite, shiftBy, Function.update_of_ne hj]

theorem covariance_spatialConfig {N d L : ℕ} [NeZero L] (σ : Equiv.Perm (Fin d)) (t : Site d L)
    (β : ℝ) (F G : ConfigSpace N (Edge d L) → ℝ) :
    covariance (F ∘ spatialConfig σ t) (G ∘ spatialConfig σ t)
      (wilsonGibbs (torusPlaquettes d L) β) =
    covariance F G (wilsonGibbs (torusPlaquettes d L) β) := by
  have h := covariance_map_equiv (μ := wilsonGibbs (torusPlaquettes d L) β) F G
    (spatialConfigEquiv (N := N) σ t)
  have hm : (wilsonGibbs (torusPlaquettes d L) β).map (spatialConfigEquiv (N := N) σ t) =
      wilsonGibbs (torusPlaquettes d L) β :=
    (measurePreserving_spatialConfig_wilsonGibbs σ t β).map_eq
  rw [hm] at h
  exact h.symm

theorem axisTwoPoint_translate {N d L : ℕ} [NeZero L] (x : Site d L) (π : DirPair d)
    (μ : Fin d) (n : ℕ) (β : ℝ) :
    covariance (plaqObservable (N := N) (plaqTuple (x, π)))
      (plaqObservable (plaqTuple (axisPlaq x π μ n))) (wilsonGibbs (torusPlaquettes d L) β) =
    covariance (plaqObservable (N := N) (plaqTuple ((0 : Site d L), π)))
      (plaqObservable (plaqTuple (axisPlaq 0 π μ n))) (wilsonGibbs (torusPlaquettes d L) β) := by
  have hleft :
      (plaqObservable (N := N) (plaqTuple ((0 : Site d L), π)) ∘
        spatialConfig (Equiv.refl _) x) = plaqObservable (plaqTuple (x, π)) := by
    funext U
    simp only [Function.comp_apply, plaqObservable_spatialConfig, affinePlaquette_refl,
      affineSite_refl_zero]
  have hright :
      (plaqObservable (N := N) (plaqTuple (axisPlaq 0 π μ n)) ∘
        spatialConfig (Equiv.refl _) x) = plaqObservable (plaqTuple (axisPlaq x π μ n)) := by
    funext U
    simp only [Function.comp_apply, plaqObservable_spatialConfig, affinePlaquette_refl, axisPlaq,
      affineSite_refl_shiftBy_zero]
  have h := covariance_spatialConfig (Equiv.refl _) x β
    (plaqObservable (N := N) (plaqTuple ((0 : Site d L), π)))
    (plaqObservable (plaqTuple (axisPlaq 0 π μ n)))
  rw [hleft, hright] at h
  exact h

theorem axisTwoPoint_zero_eq_variance {N d L : ℕ} [NeZero L] (x : Site d L) (π : DirPair d)
    (μ : Fin d) (β : ℝ) :
    covariance (plaqObservable (N := N) (plaqTuple (x, π)))
      (plaqObservable (plaqTuple (axisPlaq x π μ 0))) (wilsonGibbs (torusPlaquettes d L) β) =
    variance (plaqObservable (N := N) (plaqTuple (x, π)))
      (wilsonGibbs (torusPlaquettes d L) β) := by
  rw [axisPlaq_zero]
  exact covariance_self (continuous_plaqObservable _).measurable.aemeasurable

example : ¬ ∃ k : ℕ, 2 * k + 4 ≤ 0 := fun ⟨_, hk⟩ => by omega

example : ¬ ∃ k : ℕ, 2 * k + 4 ≤ 3 := fun ⟨_, hk⟩ => by omega

example : (2 * 0 + 4 ≤ 4 ∧ 2 * 4 ≤ 8) ∧ (2 * 2 + 4 ≤ 8 ∧ 2 * 8 ≤ 16) := by norm_num

theorem siteDistSup_origin_four_8 : siteDistSup (0 : Site 4 8) (shiftBy 0 0 4) = 4 :=
  siteDistSup_shiftBy_eq _ _ _ (by norm_num)

example : shiftBy (0 : Site 4 8) 0 4 = fourSite8 := by decide

theorem disjoint_axisSupports_8_4 (π : DirPair 4) :
    Disjoint (plaqEdges ((0 : Site 4 8), π)) (plaqEdges (axisPlaq 0 π 0 4)) :=
  disjoint_axisSupports _ _ _ (by norm_num) (by norm_num)

theorem separatedAt_axisSupports_8_4_zero (π : DirPair 4) :
    SeparatedAt (plaqEdges ((0 : Site 4 8), π)) (plaqEdges (axisPlaq 0 π 0 4)) 0 :=
  separatedAt_axisSupports _ _ _ (by norm_num) (by norm_num)

theorem axis_cap_8 : ∀ k : ℕ, 2 * k + 4 ≤ 4 → k = 0 := by
  intro k hk
  omega

theorem abs_axisTwoPoint_8_4_control (N : ℕ) (π : DirPair 4) :
    |covariance (plaqObservable (N := N) (plaqTuple ((0 : Site 4 8), π)))
      (plaqObservable (plaqTuple (axisPlaq 0 π 0 4)))
      (wilsonGibbs (torusPlaquettes 4 8) (1 / 160))| ≤
      (12 / 5 : ℝ) * Real.exp (-Real.log 2 * ((0 : ℕ) : ℝ)) :=
  abs_axisTwoPoint_uniform _ _ _ (k := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl

theorem abs_axisTwoPoint_8_4_le_twelve_fifths (N : ℕ) (π : DirPair 4) :
    |covariance (plaqObservable (N := N) (plaqTuple ((0 : Site 4 8), π)))
      (plaqObservable (plaqTuple (axisPlaq 0 π 0 4)))
      (wilsonGibbs (torusPlaquettes 4 8) (1 / 160))| ≤ 12 / 5 := by
  have h := abs_axisTwoPoint_8_4_control N π
  simpa using h

example : (1 : ℝ) < 12 / 5 := by norm_num

theorem siteDistSup_wrap_8_5 : siteDistSup (0 : Site 4 8) (shiftBy 0 0 5) = 3 := by
  apply le_antisymm
  · apply siteDistSup_le
    intro i
    fin_cases i <;> decide
  · have h := cyclicDist_le_siteDistSup (0 : Site 4 8) (shiftBy 0 0 5) 0
    have h3 : cyclicDist ((0 : Site 4 8) 0) (shiftBy (0 : Site 4 8) 0 5 0) = 3 := by decide
    rw [h3] at h
    exact h

theorem abs_axisTwoPoint_16_8_le_three_fifths (N : ℕ) (π : DirPair 4) :
    |covariance (plaqObservable (N := N) (plaqTuple ((0 : Site 4 16), π)))
      (plaqObservable (plaqTuple (axisPlaq 0 π 0 8)))
      (wilsonGibbs (torusPlaquettes 4 16) (1 / 160))| ≤ 3 / 5 := by
  have h := abs_axisTwoPoint_uniform (N := N) (0 : Site 4 16) π 0 (n := 8) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  refine h.trans (le_of_eq ?_)
  rw [← half_pow_eq_exp]
  norm_num

example : (3 / 5 : ℝ) < 1 := by norm_num

assert_no_sorry axisPlaq_zero
assert_no_sorry cyclicDist_add_natCast
assert_no_sorry siteDistSup_shiftBy_eq
assert_no_sorry siteDistSup_le_half
assert_no_sorry axis_exponent_cap
assert_no_sorry siteDistSup_axisSupports_ge
assert_no_sorry disjoint_axisSupports
assert_no_sorry separatedAt_axisSupports
assert_no_sorry abs_axisTwoPoint_uniform
assert_no_sorry abs_axisTwoPoint_exponential
assert_no_sorry abs_axisTwoPoint_uniform_floor
assert_no_sorry abs_axisTwoPoint_uniform_real
assert_no_sorry mapDirPair_refl
assert_no_sorry affinePlaquette_refl
assert_no_sorry affineSite_refl_zero
assert_no_sorry affineSite_refl_shiftBy_zero
assert_no_sorry covariance_spatialConfig
assert_no_sorry axisTwoPoint_translate
assert_no_sorry axisTwoPoint_zero_eq_variance
assert_no_sorry siteDistSup_origin_four_8
assert_no_sorry disjoint_axisSupports_8_4
assert_no_sorry separatedAt_axisSupports_8_4_zero
assert_no_sorry axis_cap_8
assert_no_sorry abs_axisTwoPoint_8_4_control
assert_no_sorry abs_axisTwoPoint_8_4_le_twelve_fifths
assert_no_sorry siteDistSup_wrap_8_5
assert_no_sorry abs_axisTwoPoint_16_8_le_three_fifths

assert_pure_kernel axisPlaq_zero
assert_pure_kernel cyclicDist_add_natCast
assert_pure_kernel siteDistSup_shiftBy_eq
assert_pure_kernel siteDistSup_le_half
assert_pure_kernel axis_exponent_cap
assert_pure_kernel siteDistSup_axisSupports_ge
assert_pure_kernel disjoint_axisSupports
assert_pure_kernel separatedAt_axisSupports
assert_pure_kernel abs_axisTwoPoint_uniform
assert_pure_kernel abs_axisTwoPoint_exponential
assert_pure_kernel abs_axisTwoPoint_uniform_floor
assert_pure_kernel abs_axisTwoPoint_uniform_real
assert_pure_kernel mapDirPair_refl
assert_pure_kernel affinePlaquette_refl
assert_pure_kernel affineSite_refl_zero
assert_pure_kernel affineSite_refl_shiftBy_zero
assert_pure_kernel covariance_spatialConfig
assert_pure_kernel axisTwoPoint_translate
assert_pure_kernel axisTwoPoint_zero_eq_variance
assert_pure_kernel siteDistSup_origin_four_8
assert_pure_kernel disjoint_axisSupports_8_4
assert_pure_kernel separatedAt_axisSupports_8_4_zero
assert_pure_kernel axis_cap_8
assert_pure_kernel abs_axisTwoPoint_8_4_control
assert_pure_kernel abs_axisTwoPoint_8_4_le_twelve_fifths
assert_pure_kernel siteDistSup_wrap_8_5
assert_pure_kernel abs_axisTwoPoint_16_8_le_three_fifths

end PhysProof.WilsonAxisTwoPoint
