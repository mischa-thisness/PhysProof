import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Neutrino Oscillation Poisson E3 Cert — Pure CIC_0 zero-mixing exclusion from published KamLAND, Daya Bay, and T2K totals, expectations, and errors. -/

namespace PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert

open PhysProof.ZeroAxiomKit

def neutrinoEmpiricalTierCode : Nat := 3
def neutrinoCausalStatus : String := "RetrospectiveCanonical"
def neutrinoZeroBundledRawData : Bool := true
def kamland2005Doi : String := "10.1103/PhysRevLett.94.081801"
def kamland2008Doi : String := "10.1103/PhysRevLett.100.221803"
def dayaBay2012Doi : String := "10.1103/PhysRevLett.108.171803"
def t2k2014Doi : String := "10.1103/PhysRevLett.112.061802"

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def expTaylorNum (lam K : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    let term := lam ^ k * (fact K / fact k)
    match k with
    | 0 => acc + term
    | k' + 1 => go k' (acc + term)
  go K 0

def checkPoissonUpperTailLt (lam n K alphaNum alphaDen : Nat) : Bool :=
  Nat.blt 0 alphaDen &&
  Nat.blt lam (n + 1) &&
  Nat.blt
    (lam ^ n * (n + 1) * fact K * alphaDen)
    (alphaNum * fact n * (n + 1 - lam) * expTaylorNum lam K)

theorem checkPoissonUpperTailLt_sound {lam n K alphaNum alphaDen : Nat}
    (h : checkPoissonUpperTailLt lam n K alphaNum alphaDen = true) :
    0 < alphaDen ∧ lam < n + 1 ∧
    lam ^ n * (n + 1) * fact K * alphaDen <
      alphaNum * fact n * (n + 1 - lam) * expTaylorNum lam K :=
  ⟨Nat.le_of_ble_eq_true (bool_and_left (bool_and_left h)),
   Nat.le_of_ble_eq_true (bool_and_right (bool_and_left h)),
   Nat.le_of_ble_eq_true (bool_and_right h)⟩

structure TwoFlavorOscParams where
  sin2TwoTheta1e4 : Nat
  sin2Phase1e4 : Nat

def isPhysicalOscParams (p : TwoFlavorOscParams) : Bool :=
  Nat.ble p.sin2TwoTheta1e4 10000 && Nat.ble p.sin2Phase1e4 10000

def survivalProb1e8 (p : TwoFlavorOscParams) : Nat :=
  100000000 - p.sin2TwoTheta1e4 * p.sin2Phase1e4

def appearanceProb1e8 (p : TwoFlavorOscParams) : Nat :=
  p.sin2TwoTheta1e4 * p.sin2Phase1e4

theorem zero_mixing_implies_unit_survival (phase : Nat) :
    survivalProb1e8 ⟨0, phase⟩ = 100000000 ∧ appearanceProb1e8 ⟨0, phase⟩ = 0 := by
  unfold survivalProb1e8 appearanceProb1e8
  rw [Nat.zero_mul, Nat.sub_zero]
  exact ⟨rfl, rfl⟩

theorem zero_mass_splitting_implies_unit_survival (mix : Nat) :
    survivalProb1e8 ⟨mix, 0⟩ = 100000000 ∧ appearanceProb1e8 ⟨mix, 0⟩ = 0 := by
  unfold survivalProb1e8 appearanceProb1e8
  rw [Nat.mul_zero, Nat.sub_zero]
  exact ⟨rfl, rfl⟩

structure DisappearanceBin where
  idCode : Nat
  obsEvents : Nat
  expNoOsc10 : Nat
  sigmaSys10 : Nat

def checkDisappearanceDeficitSigma (b : DisappearanceBin) (tenthSigma : Nat) : Bool :=
  let obs10 := 10 * b.obsEvents
  Nat.blt obs10 b.expNoOsc10 &&
  Nat.blt 0 tenthSigma &&
  let deficit := b.expNoOsc10 - obs10
  let var100 := 10 * b.expNoOsc10 + b.sigmaSys10 * b.sigmaSys10
  Nat.blt (tenthSigma * tenthSigma * var100) (100 * deficit * deficit)

theorem checkDisappearanceDeficitSigma_sound {b : DisappearanceBin} {k : Nat}
    (h : checkDisappearanceDeficitSigma b k = true) :
    10 * b.obsEvents < b.expNoOsc10 ∧
    k * k * (10 * b.expNoOsc10 + b.sigmaSys10 * b.sigmaSys10) <
      100 * (b.expNoOsc10 - 10 * b.obsEvents) * (b.expNoOsc10 - 10 * b.obsEvents) :=
  ⟨Nat.le_of_ble_eq_true (bool_and_left (bool_and_left h)),
   Nat.le_of_ble_eq_true (bool_and_right h)⟩

structure RatioDisappearance where
  idCode : Nat
  obsEvents : Nat
  ratio1e3 : Nat
  sigmaStat1e3 : Nat
  sigmaSyst1e3 : Nat

def checkRatioBelowOneSigma (r : RatioDisappearance) (tenthSigma : Nat) : Bool :=
  Nat.blt r.ratio1e3 1000 &&
  Nat.blt 0 (r.sigmaStat1e3 + r.sigmaSyst1e3) &&
  let deficit := 1000 - r.ratio1e3
  let var1e6 := r.sigmaStat1e3 * r.sigmaStat1e3 + r.sigmaSyst1e3 * r.sigmaSyst1e3
  Nat.blt (tenthSigma * tenthSigma * var1e6) (100 * deficit * deficit)

theorem checkRatioBelowOneSigma_sound {r : RatioDisappearance} {k : Nat}
    (h : checkRatioBelowOneSigma r k = true) :
    r.ratio1e3 < 1000 ∧
    k * k * (r.sigmaStat1e3 * r.sigmaStat1e3 + r.sigmaSyst1e3 * r.sigmaSyst1e3) <
      100 * (1000 - r.ratio1e3) * (1000 - r.ratio1e3) :=
  ⟨Nat.le_of_ble_eq_true (bool_and_left (bool_and_left h)),
   Nat.le_of_ble_eq_true (bool_and_right h)⟩

def kamland2005Bin : DisappearanceBin := ⟨1, 258, 3652, 237⟩
def kamland2008Bin : DisappearanceBin := ⟨2, 1609, 21790, 890⟩
def dayaBay2012Eh3 : RatioDisappearance := ⟨3, 10416, 940, 11, 4⟩

def t2k2014ObsNue : Nat := 28
def t2k2014BgNom1e2 : Nat := 492
def t2k2014BgSigma1e2 : Nat := 55
def t2k2014BgUpperLam6 : Nat := 6
def t2k2014BgUpperLam7 : Nat := 7

def mutantZeroMixingKamland : DisappearanceBin := ⟨901, 2179, 21790, 890⟩
def mutantZeroMixingDayaBay : RatioDisappearance := ⟨902, 11081, 1000, 11, 4⟩
def mutantZeroMixingT2kObs : Nat := 5
def mutantUnphysicalOsc : TwoFlavorOscParams := ⟨12000, 10000⟩

def checkNeutrinoOscillationSuite
    (kl05 kl08 : DisappearanceBin) (db : RatioDisappearance) (t2kObs : Nat) : Bool :=
  checkDisappearanceDeficitSigma kl05 34 &&
  checkDisappearanceDeficitSigma kl08 56 &&
  checkRatioBelowOneSigma db 51 &&
  checkPoissonUpperTailLt t2k2014BgUpperLam6 t2kObs 20 1 10000000000 &&
  checkPoissonUpperTailLt t2k2014BgUpperLam7 t2kObs 20 1 500000000

theorem negControl_zero_mixing_hypotheses_rejected :
    checkDisappearanceDeficitSigma mutantZeroMixingKamland 56 = false ∧
    checkRatioBelowOneSigma mutantZeroMixingDayaBay 51 = false ∧
    checkPoissonUpperTailLt t2k2014BgUpperLam6 mutantZeroMixingT2kObs 20 1 10000000000 = false ∧
    checkNeutrinoOscillationSuite kamland2005Bin mutantZeroMixingKamland dayaBay2012Eh3 t2k2014ObsNue = false ∧
    checkNeutrinoOscillationSuite kamland2005Bin kamland2008Bin mutantZeroMixingDayaBay t2k2014ObsNue = false ∧
    isPhysicalOscParams mutantUnphysicalOsc = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem neutrino_oscillation_poisson_certificate :
    neutrinoEmpiricalTierCode = 3 ∧
    neutrinoZeroBundledRawData = true ∧
    checkNeutrinoOscillationSuite kamland2005Bin kamland2008Bin dayaBay2012Eh3 t2k2014ObsNue = true ∧
    (10 * kamland2008Bin.obsEvents < kamland2008Bin.expNoOsc10 ∧
      56 * 56 * (10 * kamland2008Bin.expNoOsc10 + kamland2008Bin.sigmaSys10 * kamland2008Bin.sigmaSys10) <
        100 * (kamland2008Bin.expNoOsc10 - 10 * kamland2008Bin.obsEvents) *
          (kamland2008Bin.expNoOsc10 - 10 * kamland2008Bin.obsEvents)) ∧
    (dayaBay2012Eh3.ratio1e3 < 1000 ∧
      51 * 51 * (dayaBay2012Eh3.sigmaStat1e3 * dayaBay2012Eh3.sigmaStat1e3 +
        dayaBay2012Eh3.sigmaSyst1e3 * dayaBay2012Eh3.sigmaSyst1e3) <
        100 * (1000 - dayaBay2012Eh3.ratio1e3) * (1000 - dayaBay2012Eh3.ratio1e3)) ∧
    t2k2014BgNom1e2 + 3 * t2k2014BgSigma1e2 < 100 * t2k2014BgUpperLam7 ∧
    t2k2014BgUpperLam6 ^ t2k2014ObsNue * (t2k2014ObsNue + 1) * fact 20 * 10000000000 <
      1 * fact t2k2014ObsNue * (t2k2014ObsNue + 1 - t2k2014BgUpperLam6) *
        expTaylorNum t2k2014BgUpperLam6 20 ∧
    t2k2014BgUpperLam7 ^ t2k2014ObsNue * (t2k2014ObsNue + 1) * fact 20 * 500000000 <
      1 * fact t2k2014ObsNue * (t2k2014ObsNue + 1 - t2k2014BgUpperLam7) *
        expTaylorNum t2k2014BgUpperLam7 20 ∧
    (∀ phase : Nat, survivalProb1e8 ⟨0, phase⟩ = 100000000 ∧ appearanceProb1e8 ⟨0, phase⟩ = 0) ∧
    (∀ mix : Nat, survivalProb1e8 ⟨mix, 0⟩ = 100000000 ∧ appearanceProb1e8 ⟨mix, 0⟩ = 0) ∧
    checkDisappearanceDeficitSigma mutantZeroMixingKamland 56 = false ∧
    checkRatioBelowOneSigma mutantZeroMixingDayaBay 51 = false ∧
    isPhysicalOscParams mutantUnphysicalOsc = false :=
  ⟨rfl, rfl, rfl,
   checkDisappearanceDeficitSigma_sound (b := kamland2008Bin) (k := 56) rfl,
   checkRatioBelowOneSigma_sound (r := dayaBay2012Eh3) (k := 51) rfl,
   Nat.le_of_ble_eq_true rfl,
   (checkPoissonUpperTailLt_sound (lam := t2k2014BgUpperLam6) (n := t2k2014ObsNue) (K := 20)
     (alphaNum := 1) (alphaDen := 10000000000) rfl).2.2,
   (checkPoissonUpperTailLt_sound (lam := t2k2014BgUpperLam7) (n := t2k2014ObsNue) (K := 20)
     (alphaNum := 1) (alphaDen := 500000000) rfl).2.2,
   zero_mixing_implies_unit_survival,
   zero_mass_splitting_implies_unit_survival,
   rfl, rfl, rfl⟩

assert_zero_axioms checkPoissonUpperTailLt_sound
assert_zero_axioms zero_mixing_implies_unit_survival
assert_zero_axioms zero_mass_splitting_implies_unit_survival
assert_zero_axioms checkDisappearanceDeficitSigma_sound
assert_zero_axioms checkRatioBelowOneSigma_sound
assert_zero_axioms negControl_zero_mixing_hypotheses_rejected
assert_zero_axioms neutrino_oscillation_poisson_certificate

end PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert
