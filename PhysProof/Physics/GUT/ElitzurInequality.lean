import PhysProof.Physics.QFT.Constructive.LatticeRectangle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Short version — In a finite Gibbs system whose action is invariant under a finite family of bijections, add a symmetry-breaking source `J · S_src`. -/

noncomputable section

namespace PhysProof.ElitzurInequality

open Finset

section General

variable {Ω : Type*} [Fintype Ω]

def gibbsWeight (Sinv Ssrc : Ω → ℝ) (J : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-Sinv ω - J * Ssrc ω)

def partitionFunction (Sinv Ssrc : Ω → ℝ) (J : ℝ) : ℝ :=
  ∑ ω, gibbsWeight Sinv Ssrc J ω

def gibbsExpect (Sinv Ssrc : Ω → ℝ) (J : ℝ) (O : Ω → ℝ) : ℝ :=
  (∑ ω, O ω * gibbsWeight Sinv Ssrc J ω) / partitionFunction Sinv Ssrc J

omit [Fintype Ω] in
theorem gibbsWeight_pos (Sinv Ssrc : Ω → ℝ) (J : ℝ) (ω : Ω) :
    0 < gibbsWeight Sinv Ssrc J ω :=
  Real.exp_pos _

theorem partitionFunction_pos [Nonempty Ω] (Sinv Ssrc : Ω → ℝ) (J : ℝ) :
    0 < partitionFunction Sinv Ssrc J :=
  Finset.sum_pos (fun _ _ => gibbsWeight_pos Sinv Ssrc J _) Finset.univ_nonempty

theorem abs_exp_sub_one_le_exp_abs_sub_one (x : ℝ) :
    |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hx])]
    linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

omit [Fintype Ω] in
theorem gibbsWeight_shift (Sinv Ssrc : Ω → ℝ) (J : ℝ) (ω ω' : Ω)
    (h : Sinv ω' = Sinv ω) :
    gibbsWeight Sinv Ssrc J ω' =
      gibbsWeight Sinv Ssrc J ω * Real.exp (-J * (Ssrc ω' - Ssrc ω)) := by
  unfold gibbsWeight
  rw [← Real.exp_add, h]
  congr 1
  ring

theorem card_mul_numerator_eq {K : Type*} [Fintype K] (act : K → Equiv.Perm Ω)
    (Sinv Ssrc : Ω → ℝ) (J : ℝ) (O : Ω → ℝ)
    (hinv : ∀ k ω, Sinv (act k ω) = Sinv ω)
    (hcancel : ∀ ω, ∑ k, O (act k ω) = 0) :
    (Fintype.card K : ℝ) * ∑ ω, O ω * gibbsWeight Sinv Ssrc J ω =
      ∑ ω, gibbsWeight Sinv Ssrc J ω *
        ∑ k, O (act k ω) * (Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) - 1) := by
  set w := gibbsWeight Sinv Ssrc J with hw
  calc (Fintype.card K : ℝ) * ∑ ω, O ω * w ω
      = ∑ _k : K, ∑ ω, O ω * w ω := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = ∑ k : K, ∑ ω, O (act k ω) * w (act k ω) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact (Equiv.sum_comp (act k) (fun ω => O ω * w ω)).symm
    _ = ∑ k : K, ∑ ω, w ω * (O (act k ω) * Real.exp (-J * (Ssrc (act k ω) - Ssrc ω))) := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun ω _ => ?_))
        rw [hw, gibbsWeight_shift Sinv Ssrc J ω (act k ω) (hinv k ω)]
        ring
    _ = ∑ ω, w ω * ∑ k, O (act k ω) * Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ ω, w ω *
        ∑ k, O (act k ω) * (Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) - 1) := by
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        congr 1
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hcancel ω, sub_zero]

theorem elitzur_bound_perm {K : Type*} [Fintype K] [Nonempty K] [Nonempty Ω]
    (act : K → Equiv.Perm Ω) (Sinv Ssrc O : Ω → ℝ) (J B M : ℝ)
    (hinv : ∀ k ω, Sinv (act k ω) = Sinv ω)
    (hsrc : ∀ k ω, |Ssrc (act k ω) - Ssrc ω| ≤ B)
    (hO : ∀ ω, |O ω| ≤ M)
    (hcancel : ∀ ω, ∑ k, O (act k ω) = 0) :
    |gibbsExpect Sinv Ssrc J O| ≤ (Real.exp (|J| * B) - 1) * M := by
  set w := gibbsWeight Sinv Ssrc J with hw
  set Z := partitionFunction Sinv Ssrc J with hZ
  set c : ℝ := (Real.exp (|J| * B) - 1) * M with hc
  have hZpos : 0 < Z := partitionFunction_pos Sinv Ssrc J
  have hKpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hM : 0 ≤ M := (abs_nonneg _).trans (hO ω₀)
  have hterm : ∀ k ω,
      |O (act k ω) * (Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) - 1)| ≤ c := by
    intro k ω
    rw [abs_mul, hc, mul_comm (Real.exp (|J| * B) - 1) M]
    refine mul_le_mul (hO _) ?_ (abs_nonneg _) hM
    refine (abs_exp_sub_one_le_exp_abs_sub_one _).trans ?_
    have : |-J * (Ssrc (act k ω) - Ssrc ω)| ≤ |J| * B := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (hsrc k ω) (abs_nonneg J)
    linarith [Real.exp_le_exp.mpr this]
  have hnum : (Fintype.card K : ℝ) * |∑ ω, O ω * w ω| ≤ (Fintype.card K : ℝ) * (Z * c) := by
    rw [← abs_of_pos hKpos, ← abs_mul, abs_of_pos hKpos, hw,
      card_mul_numerator_eq act Sinv Ssrc J O hinv hcancel]
    calc |∑ ω, gibbsWeight Sinv Ssrc J ω *
            ∑ k, O (act k ω) * (Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) - 1)|
        ≤ ∑ ω, |gibbsWeight Sinv Ssrc J ω *
            ∑ k, O (act k ω) * (Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω, gibbsWeight Sinv Ssrc J ω * ((Fintype.card K : ℝ) * c) := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          rw [abs_mul, abs_of_pos (gibbsWeight_pos Sinv Ssrc J ω)]
          refine mul_le_mul_of_nonneg_left ?_ (gibbsWeight_pos Sinv Ssrc J ω).le
          calc |∑ k, O (act k ω) * (Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) - 1)|
              ≤ ∑ k, |O (act k ω) * (Real.exp (-J * (Ssrc (act k ω) - Ssrc ω)) - 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : K, c := Finset.sum_le_sum (fun k _ => hterm k ω)
            _ = (Fintype.card K : ℝ) * c := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = (Fintype.card K : ℝ) * (Z * c) := by
          rw [← Finset.sum_mul, hZ]
          unfold partitionFunction
          ring
  have hnum' : |∑ ω, O ω * w ω| ≤ Z * c := le_of_mul_le_mul_left hnum hKpos
  unfold gibbsExpect
  rw [← hw, ← hZ, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  linarith

theorem elitzur_bound {K : Type*} [Group K] [Fintype K] [MulAction K Ω] [Nonempty Ω]
    (Sinv Ssrc O : Ω → ℝ) (J B M : ℝ)
    (hinv : ∀ (k : K) ω, Sinv (k • ω) = Sinv ω)
    (hsrc : ∀ (k : K) ω, |Ssrc (k • ω) - Ssrc ω| ≤ B)
    (hO : ∀ ω, |O ω| ≤ M)
    (hcancel : ∀ ω, ∑ k : K, O (k • ω) = 0) :
    |gibbsExpect Sinv Ssrc J O| ≤ (Real.exp (|J| * B) - 1) * M :=
  elitzur_bound_perm (fun k : K => MulAction.toPerm k) Sinv Ssrc O J B M
    hinv hsrc hO hcancel

end General

section Z2

structure LinkGraph (V E : Type*) where
  src : E → V
  tgt : E → V

variable {V E : Type*}

def LinkGraph.degree [Fintype E] [DecidableEq V] (G : LinkGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => G.src e = v ∨ G.tgt e = v)).card

def gaugeTransform (G : LinkGraph V E) (g : V → ℤˣ) (σ : E → ℤˣ) : E → ℤˣ :=
  fun e => g (G.src e) * σ e * g (G.tgt e)

def IsGaugeInvariant (G : LinkGraph V E) (S : (E → ℤˣ) → ℝ) : Prop :=
  ∀ (g : V → ℤˣ) (σ : E → ℤˣ), S (gaugeTransform G g σ) = S σ

theorem gaugeTransform_involutive (G : LinkGraph V E) (g : V → ℤˣ) :
    Function.Involutive (gaugeTransform G g) := by
  intro σ
  funext e
  simp only [gaugeTransform]
  rcases Int.units_eq_one_or (g (G.src e)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (g (G.tgt e)) with h2 | h2 <;> simp [h1, h2]

def gaugePerm (G : LinkGraph V E) (g : V → ℤˣ) : Equiv.Perm (E → ℤˣ) :=
  (gaugeTransform_involutive G g).toPerm _

def z2GaugeAt [DecidableEq V] (G : LinkGraph V E) (v : V) (u : ℤˣ) :
    Equiv.Perm (E → ℤˣ) :=
  gaugePerm G (Pi.mulSingle v u)

theorem z2GaugeAt_apply [DecidableEq V] (G : LinkGraph V E) (v : V) (u : ℤˣ)
    (σ : E → ℤˣ) (e : E) :
    z2GaugeAt G v u σ e =
      (Pi.mulSingle v u : V → ℤˣ) (G.src e) * σ e * (Pi.mulSingle v u : V → ℤˣ) (G.tgt e) :=
  rfl

def linkSpin (e : E) (σ : E → ℤˣ) : ℝ := ((σ e : ℤ) : ℝ)

def linkSource [Fintype E] (σ : E → ℤˣ) : ℝ := -∑ e, linkSpin e σ

theorem abs_linkSpin (e : E) (σ : E → ℤˣ) : |linkSpin e σ| = 1 := by
  unfold linkSpin
  rcases Int.units_eq_one_or (σ e) with h | h <;> simp [h]

theorem z2GaugeAt_apply_of_not_incident [DecidableEq V] (G : LinkGraph V E) (v : V)
    (u : ℤˣ) (σ : E → ℤˣ) (e : E) (he : ¬ (G.src e = v ∨ G.tgt e = v)) :
    z2GaugeAt G v u σ e = σ e := by
  rw [not_or] at he
  rw [z2GaugeAt_apply, Pi.mulSingle_eq_of_ne he.1, Pi.mulSingle_eq_of_ne he.2,
    one_mul, mul_one]

theorem linkSource_z2GaugeAt_sub [Fintype E] [DecidableEq V] (G : LinkGraph V E)
    (v : V) (u : ℤˣ) (σ : E → ℤˣ) :
    |linkSource (z2GaugeAt G v u σ) - linkSource σ| ≤ 2 * (G.degree v : ℝ) := by
  have hsplit : linkSource (z2GaugeAt G v u σ) - linkSource σ =
      -∑ e, (linkSpin e (z2GaugeAt G v u σ) - linkSpin e σ) := by
    unfold linkSource
    rw [Finset.sum_sub_distrib]
    ring
  have hterm : ∀ e, |linkSpin e (z2GaugeAt G v u σ) - linkSpin e σ| ≤
      if G.src e = v ∨ G.tgt e = v then (2 : ℝ) else 0 := by
    intro e
    split_ifs with he
    · calc |linkSpin e (z2GaugeAt G v u σ) - linkSpin e σ|
          ≤ |linkSpin e (z2GaugeAt G v u σ)| + |linkSpin e σ| := abs_sub _ _
        _ = 2 := by rw [abs_linkSpin, abs_linkSpin]; norm_num
    · unfold linkSpin
      rw [z2GaugeAt_apply_of_not_incident G v u σ e he, sub_self, abs_zero]
  rw [hsplit, abs_neg]
  calc |∑ e, (linkSpin e (z2GaugeAt G v u σ) - linkSpin e σ)|
      ≤ ∑ e, |linkSpin e (z2GaugeAt G v u σ) - linkSpin e σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, (if G.src e = v ∨ G.tgt e = v then (2 : ℝ) else 0) :=
        Finset.sum_le_sum (fun e _ => hterm e)
    _ = 2 * (G.degree v : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, LinkGraph.degree]
        ring

theorem linkSpin_orbit_sum_eq_zero [DecidableEq V] (G : LinkGraph V E) (v : V) (e : E)
    (hv : Xor (G.src e = v) (G.tgt e = v)) (σ : E → ℤˣ) :
    ∑ u : ℤˣ, linkSpin e (z2GaugeAt G v u σ) = 0 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [linkSpin, z2GaugeAt_apply, Pi.mulSingle_one, Pi.one_apply, one_mul, mul_one]
  rcases hv with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · rw [hs, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne ht]
    simp
  · rw [ht, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hs]
    simp

theorem z2_link_expectation_bound_of_site [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : LinkGraph V E) (Sinv : (E → ℤˣ) → ℝ) (v : V)
    (hinv : ∀ (u : ℤˣ) (σ : E → ℤˣ), Sinv (z2GaugeAt G v u σ) = Sinv σ)
    (e : E) (hv : Xor (G.src e = v) (G.tgt e = v)) (J : ℝ) :
    |gibbsExpect Sinv linkSource J (linkSpin e)| ≤
      Real.exp (2 * |J| * (G.degree v : ℝ)) - 1 := by
  have h := elitzur_bound_perm (z2GaugeAt G v) Sinv linkSource (linkSpin e) J
    (2 * (G.degree v : ℝ)) 1 hinv (linkSource_z2GaugeAt_sub G v)
    (fun σ => (abs_linkSpin e σ).le) (linkSpin_orbit_sum_eq_zero G v e hv)
  rw [mul_one] at h
  calc _ ≤ Real.exp (|J| * (2 * (G.degree v : ℝ))) - 1 := h
    _ = Real.exp (2 * |J| * (G.degree v : ℝ)) - 1 := by ring_nf

theorem z2_link_expectation_bound [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : LinkGraph V E) (Sinv : (E → ℤˣ) → ℝ) (hinv : IsGaugeInvariant G Sinv)
    (e : E) (v : V) (hv : Xor (G.src e = v) (G.tgt e = v)) (J : ℝ) :
    |gibbsExpect Sinv linkSource J (linkSpin e)| ≤
      Real.exp (2 * |J| * (G.degree v : ℝ)) - 1 :=
  z2_link_expectation_bound_of_site G Sinv v (fun _ σ => hinv _ σ) e hv J

theorem z2_link_expectation_zero_source [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : LinkGraph V E) (Sinv : (E → ℤˣ) → ℝ) (hinv : IsGaugeInvariant G Sinv)
    (e : E) (hloop : G.src e ≠ G.tgt e) :
    gibbsExpect Sinv linkSource 0 (linkSpin e) = 0 := by
  have h := z2_link_expectation_bound G Sinv hinv e (G.src e) (Or.inl ⟨rfl, hloop.symm⟩) 0
  rw [abs_zero, mul_zero, zero_mul, Real.exp_zero, sub_self] at h
  exact abs_nonpos_iff.mp h

theorem z2_no_local_gauge_breaking (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℝ, 0 < J₀ ∧
      ∀ {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
        (G : LinkGraph V E) (Sinv : (E → ℤˣ) → ℝ), IsGaugeInvariant G Sinv →
        ∀ (e : E) (v : V), Xor (G.src e = v) (G.tgt e = v) → G.degree v ≤ d →
        ∀ J : ℝ, |J| < J₀ → |gibbsExpect Sinv linkSource J (linkSpin e)| < ε := by
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hpos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  refine ⟨Real.log (1 + ε) / (2 * ((d : ℝ) + 1)), div_pos hlog hpos, ?_⟩
  intro V E _ _ _ G Sinv hinv e v hv hdeg J hJ
  refine (z2_link_expectation_bound G Sinv hinv e v hv J).trans_lt ?_
  have hd : (G.degree v : ℝ) ≤ d := by exact_mod_cast hdeg
  have hJ' : |J| * (2 * ((d : ℝ) + 1)) < Real.log (1 + ε) := (lt_div_iff₀ hpos).mp hJ
  have h1 : 2 * |J| * (G.degree v : ℝ) < Real.log (1 + ε) := by
    have : 2 * |J| * (G.degree v : ℝ) ≤ |J| * (2 * ((d : ℝ) + 1)) := by
      have := abs_nonneg J
      nlinarith
    linarith
  have h2 := Real.exp_lt_exp.mpr h1
  rw [Real.exp_log (by linarith)] at h2
  linarith

end Z2

section Torus

open LatticeRectangle

def torusGraph (d L : ℕ) : LinkGraph (Site d L) (Edge d L) where
  src e := e.1
  tgt e := shift e.1 e.2

theorem shift_injective {d L : ℕ} (μ : Fin d) :
    Function.Injective (fun x : Site d L => shift x μ) := by
  intro x y h
  funext ρ
  have hρ := congr_fun h ρ
  simp only [shift, shiftBy] at hρ
  by_cases hρμ : ρ = μ
  · subst hρμ
    simp only [Function.update_self] at hρ
    exact add_right_cancel hρ
  · simpa [Function.update_of_ne hρμ] using hρ

theorem shift_ne_self {d L : ℕ} (hL : 2 ≤ L) (x : Site d L) (μ : Fin d) :
    shift x μ ≠ x := by
  intro h
  have hμ := congr_fun h μ
  simp only [shift, shiftBy, Function.update_self, Nat.cast_one] at hμ
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero (add_eq_left.mp hμ)

example {d : ℕ} (x : Site d 1) (μ : Fin d) : shift x μ = x := Subsingleton.elim _ _

theorem torus_degree_le {d L : ℕ} [NeZero L] (v : Site d L) :
    (torusGraph d L).degree v ≤ 2 * d := by
  unfold LinkGraph.degree
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.filter (fun e : Edge d L => (torusGraph d L).src e = v)).card ≤ d := by
    calc _ ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_le_card_of_injOn Prod.snd
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      _ = d := by simp
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    change a.1 = v at ha
    change b.1 = v at hb
    exact Prod.ext (ha.trans hb.symm) hab
  have h2 : (Finset.univ.filter (fun e : Edge d L => (torusGraph d L).tgt e = v)).card ≤ d := by
    calc _ ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_le_card_of_injOn Prod.snd
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      _ = d := by simp
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    change shift a.1 a.2 = v at ha
    change shift b.1 b.2 = v at hb
    have hab' : a.2 = b.2 := hab
    refine Prod.ext ?_ hab'
    apply shift_injective b.2
    simp only
    rw [← hab', ha, hab', hb]
  omega

theorem z2_torus_link_bound {d L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (Sinv : (Edge d L → ℤˣ) → ℝ) (hinv : IsGaugeInvariant (torusGraph d L) Sinv)
    (e : Edge d L) (J : ℝ) :
    |gibbsExpect Sinv linkSource J (linkSpin e)| ≤ Real.exp (4 * (d : ℝ) * |J|) - 1 := by
  have hv : Xor ((torusGraph d L).src e = e.1) ((torusGraph d L).tgt e = e.1) :=
    Or.inl ⟨rfl, shift_ne_self hL e.1 e.2⟩
  refine (z2_link_expectation_bound _ Sinv hinv e e.1 hv J).trans ?_
  have hd : ((torusGraph d L).degree e.1 : ℝ) ≤ 2 * d := by
    exact_mod_cast torus_degree_le e.1
  have : 2 * |J| * ((torusGraph d L).degree e.1 : ℝ) ≤ 4 * (d : ℝ) * |J| := by
    nlinarith [abs_nonneg J]
  linarith [Real.exp_le_exp.mpr this]

theorem z2_torus_no_local_gauge_breaking (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℝ, 0 < J₀ ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∀ Sinv : (Edge d L → ℤˣ) → ℝ, IsGaugeInvariant (torusGraph d L) Sinv →
        ∀ (e : Edge d L) (J : ℝ), |J| < J₀ →
          |gibbsExpect Sinv linkSource J (linkSpin e)| < ε := by
  obtain ⟨J₀, hJ₀, h⟩ := z2_no_local_gauge_breaking (2 * d) hε
  exact ⟨J₀, hJ₀, fun L _ hL Sinv hinv e J hJ =>
    h (torusGraph d L) Sinv hinv e e.1 (Or.inl ⟨rfl, shift_ne_self hL e.1 e.2⟩)
      (torus_degree_le e.1) J hJ⟩

end Torus

section Controls

def twoLinkGraph : LinkGraph (Fin 2) (Fin 2) where
  src _ := 0
  tgt _ := 1

theorem twoLinkGraph_degree_zero : twoLinkGraph.degree 0 = 2 := by decide

theorem sum_fin_two_units (f : (Fin 2 → ℤˣ) → ℝ) :
    ∑ σ, f σ = f ![1, 1] + f ![1, -1] + f ![-1, 1] + f ![-1, -1] := by
  rw [← (finTwoArrowEquiv ℤˣ).symm.sum_comp, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  simp only [huniv, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), finTwoArrowEquiv_symm_apply]
  ring

def tiltedAction (σ : Fin 2 → ℤˣ) : ℝ := -linkSpin 0 σ

theorem tiltedAction_not_gaugeInvariant : ¬ IsGaugeInvariant twoLinkGraph tiltedAction := by
  intro h
  have := h (Pi.mulSingle (0 : Fin 2) (-1 : ℤˣ)) 1
  simp [tiltedAction, linkSpin, gaugeTransform, twoLinkGraph] at this
  norm_num at this

theorem tilted_expectation_pos : 0 < gibbsExpect tiltedAction linkSource 0 (linkSpin 0) := by
  unfold gibbsExpect
  refine div_pos ?_ (partitionFunction_pos _ _ _)
  rw [sum_fin_two_units]
  simp [gibbsWeight, tiltedAction, linkSpin]
  have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num)
  linarith

theorem control_noninvariant_action :
    ¬ IsGaugeInvariant twoLinkGraph tiltedAction ∧
      Xor (twoLinkGraph.src 0 = 0) (twoLinkGraph.tgt 0 = 0) ∧
      ¬ (|gibbsExpect tiltedAction linkSource 0 (linkSpin 0)| ≤
          Real.exp (2 * |(0 : ℝ)| * (twoLinkGraph.degree 0 : ℝ)) - 1) := by
  refine ⟨tiltedAction_not_gaugeInvariant, Or.inl ⟨rfl, by decide⟩, ?_⟩
  rw [abs_of_pos tilted_expectation_pos]
  simp only [abs_zero, mul_zero, zero_mul, Real.exp_zero, sub_self, not_le]
  exact tilted_expectation_pos

def wilsonLoop (σ : Fin 2 → ℤˣ) : ℝ := linkSpin 0 σ * linkSpin 1 σ

theorem wilsonLoop_gaugeInvariant : IsGaugeInvariant twoLinkGraph wilsonLoop := by
  intro g σ
  simp only [wilsonLoop, linkSpin, gaugeTransform, twoLinkGraph, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;> simp [h0, h1]

theorem wilsonLoop_orbit_sum (σ : Fin 2 → ℤˣ) :
    ∑ u : ℤˣ, wilsonLoop (z2GaugeAt twoLinkGraph 0 u σ) = 2 * wilsonLoop σ := by
  have h : ∀ u : ℤˣ, wilsonLoop (z2GaugeAt twoLinkGraph 0 u σ) = wilsonLoop σ :=
    fun u => wilsonLoop_gaugeInvariant (Pi.mulSingle 0 u) σ
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Fintype.card_units_int]

theorem wilsonLoop_ne_zero (σ : Fin 2 → ℤˣ) : wilsonLoop σ ≠ 0 := by
  intro h0
  have : |wilsonLoop σ| = 1 := by
    rw [wilsonLoop, abs_mul, abs_linkSpin, abs_linkSpin, mul_one]
  rw [h0, abs_zero] at this
  exact zero_ne_one this

theorem wilson_expectation_pos :
    0 < gibbsExpect (fun σ => -wilsonLoop σ) linkSource 0 wilsonLoop := by
  unfold gibbsExpect
  refine div_pos ?_ (partitionFunction_pos _ _ _)
  rw [sum_fin_two_units]
  simp [gibbsWeight, wilsonLoop, linkSpin]
  have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num)
  linarith

theorem control_invariant_observable :
    IsGaugeInvariant twoLinkGraph (fun σ => -wilsonLoop σ) ∧
      (∀ σ, ∑ u : ℤˣ, wilsonLoop (z2GaugeAt twoLinkGraph 0 u σ) ≠ 0) ∧
      ∀ B M : ℝ, ¬ (|gibbsExpect (fun σ => -wilsonLoop σ) linkSource 0 wilsonLoop| ≤
          (Real.exp (|(0 : ℝ)| * B) - 1) * M) := by
  refine ⟨fun g σ => congrArg Neg.neg (wilsonLoop_gaugeInvariant g σ), fun σ => ?_,
    fun B M => ?_⟩
  · rw [wilsonLoop_orbit_sum]
    exact mul_ne_zero two_ne_zero (wilsonLoop_ne_zero σ)
  · rw [abs_of_pos wilson_expectation_pos]
    simp only [abs_zero, zero_mul, Real.exp_zero, sub_self, not_le]
    exact wilson_expectation_pos

theorem control_noninvariant_not_enough :
    (∃ (g : Fin 2 → ℤˣ) (σ : Fin 2 → ℤˣ),
        1 + linkSpin 0 (gaugeTransform twoLinkGraph g σ) ≠ 1 + linkSpin 0 σ) ∧
      (∀ σ, ∑ u : ℤˣ, (1 + linkSpin 0 (z2GaugeAt twoLinkGraph 0 u σ)) = 2) ∧
      0 < gibbsExpect (fun _ : Fin 2 → ℤˣ => (0 : ℝ)) linkSource 0
        (fun σ => 1 + linkSpin 0 σ) := by
  refine ⟨⟨Pi.mulSingle (0 : Fin 2) (-1 : ℤˣ), 1, ?_⟩, fun σ => ?_, ?_⟩
  · simp [linkSpin, gaugeTransform, twoLinkGraph]
    norm_num
  · rw [Finset.sum_add_distrib,
      linkSpin_orbit_sum_eq_zero twoLinkGraph 0 0 (Or.inl ⟨rfl, by decide⟩) σ]
    simp
  · unfold gibbsExpect
    refine div_pos ?_ (partitionFunction_pos _ _ _)
    rw [sum_fin_two_units]
    simp [gibbsWeight, linkSpin]

theorem control_source_polarizes {J : ℝ} (hJ : 0 < J) :
    0 < gibbsExpect (fun _ : Fin 2 → ℤˣ => (0 : ℝ)) linkSource J (linkSpin 0) := by
  unfold gibbsExpect
  refine div_pos ?_ (partitionFunction_pos _ _ _)
  rw [sum_fin_two_units]
  simp [gibbsWeight, linkSource, linkSpin, Fin.sum_univ_two]
  linarith

example (J : ℝ) :
    |gibbsExpect (fun σ => -wilsonLoop σ) linkSource J (linkSpin 0)| ≤
      Real.exp (2 * |J| * 2) - 1 := by
  have h := z2_link_expectation_bound twoLinkGraph (fun σ => -wilsonLoop σ)
    (fun g σ => congrArg Neg.neg (wilsonLoop_gaugeInvariant g σ)) 0 0
    (Or.inl ⟨rfl, by decide⟩) J
  rwa [twoLinkGraph_degree_zero, Nat.cast_ofNat] at h

example (e : LatticeRectangle.Edge 3 4) (J : ℝ) :
    |gibbsExpect (fun _ => (0 : ℝ)) linkSource J (linkSpin e)| ≤
      Real.exp (4 * (3 : ℕ) * |J|) - 1 :=
  z2_torus_link_bound (by norm_num) _ (fun _ _ => rfl) e J

example : gibbsExpect (fun σ => -wilsonLoop σ) linkSource 0 (linkSpin 0) = 0 :=
  z2_link_expectation_zero_source twoLinkGraph _
    (fun g σ => congrArg Neg.neg (wilsonLoop_gaugeInvariant g σ)) 0 (by decide)

end Controls

assert_no_sorry elitzur_bound
assert_no_sorry z2_link_expectation_bound
assert_no_sorry z2_no_local_gauge_breaking
assert_no_sorry z2_torus_no_local_gauge_breaking

assert_pure_kernel gibbsWeight
assert_pure_kernel partitionFunction
assert_pure_kernel gibbsExpect
assert_pure_kernel gibbsWeight_pos
assert_pure_kernel partitionFunction_pos
assert_pure_kernel abs_exp_sub_one_le_exp_abs_sub_one
assert_pure_kernel gibbsWeight_shift
assert_pure_kernel card_mul_numerator_eq
assert_pure_kernel elitzur_bound_perm
assert_pure_kernel elitzur_bound
assert_pure_kernel LinkGraph.degree
assert_pure_kernel gaugeTransform
assert_pure_kernel IsGaugeInvariant
assert_pure_kernel gaugeTransform_involutive
assert_pure_kernel gaugePerm
assert_pure_kernel z2GaugeAt
assert_pure_kernel z2GaugeAt_apply
assert_pure_kernel linkSpin
assert_pure_kernel linkSource
assert_pure_kernel abs_linkSpin
assert_pure_kernel z2GaugeAt_apply_of_not_incident
assert_pure_kernel linkSource_z2GaugeAt_sub
assert_pure_kernel linkSpin_orbit_sum_eq_zero
assert_pure_kernel z2_link_expectation_bound_of_site
assert_pure_kernel z2_link_expectation_bound
assert_pure_kernel z2_link_expectation_zero_source
assert_pure_kernel z2_no_local_gauge_breaking
assert_pure_kernel torusGraph
assert_pure_kernel shift_injective
assert_pure_kernel shift_ne_self
assert_pure_kernel torus_degree_le
assert_pure_kernel z2_torus_link_bound
assert_pure_kernel z2_torus_no_local_gauge_breaking
assert_pure_kernel twoLinkGraph
assert_pure_kernel twoLinkGraph_degree_zero
assert_pure_kernel sum_fin_two_units
assert_pure_kernel tiltedAction
assert_pure_kernel tiltedAction_not_gaugeInvariant
assert_pure_kernel tilted_expectation_pos
assert_pure_kernel control_noninvariant_action
assert_pure_kernel wilsonLoop
assert_pure_kernel wilsonLoop_gaugeInvariant
assert_pure_kernel wilsonLoop_orbit_sum
assert_pure_kernel wilsonLoop_ne_zero
assert_pure_kernel wilson_expectation_pos
assert_pure_kernel control_invariant_observable
assert_pure_kernel control_noninvariant_not_enough
assert_pure_kernel control_source_polarizes

end PhysProof.ElitzurInequality
