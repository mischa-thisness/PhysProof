import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Immutable Wave 2 Class A TheoryCert Contract — Init-only SM/U(1)' anomalies, cones & UV match. -/

namespace PhysProof.TheoryCerts

open PhysProof.ZeroAxiomKit (intEq bool_and_eq_true_iff list_all_eq_true_mp)

structure WeylFermionSpec where
  su3Rep : Int
  su2Dim : Int
  y6 : Int
  qPrime6 : Int := 0
  deriving DecidableEq, Repr

structure PositivitySpec where
  cHH : Int
  cWWWW : Int
  cLL : Int
  cHQ : Int
  deriving DecidableEq, Repr

structure ScaledMeasurement where
  center : Int
  halfWidth : Int
  deriving DecidableEq, Repr

structure VectorZPrimeUvParams where
  g1e4 : Int
  mGeV : Int
  scale1e4 : Int
  deriving DecidableEq, Repr

structure TheoryCertContract where
  fermions : List WeylFermionSpec
  positivity : PositivitySpec
  muonDeltaAmu1e12 : Int
  nNu1e4 : Int
  deriving DecidableEq, Repr

def wp25MuonResidual1e12 : ScaledMeasurement :=
  { center := 385, halfWidth := 637 }

def pdg2026Nnu1e4 : ScaledMeasurement :=
  { center := 29963, halfWidth := 74 }

def sumInt (xs : List Int) : Int :=
  xs.foldl (fun acc x => acc + x) 0

def su3DimOf (su3Rep : Int) : Int :=
  if su3Rep < 0 then -su3Rep else su3Rep

def su3CubicCoeff (su3Rep : Int) : Int :=
  if intEq su3Rep 3 then 1 else if intEq su3Rep (-3) then (-1) else 0

def validFermionIrrep (f : WeylFermionSpec) : Bool :=
  (intEq f.su3Rep 1 || intEq f.su3Rep 3 || intEq f.su3Rep (-3)) &&
  (intEq f.su2Dim 1 || intEq f.su2Dim 2)

def su3CubicAnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3CubicCoeff f.su3Rep * f.su2Dim)

def gravAnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6)

def cubicHyperchargeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6 * f.y6 * f.y6)

def su2SqU1AnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if intEq f.su2Dim 2 then su3DimOf f.su3Rep * f.y6 else 0)

def su3SqU1AnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if intEq (su3DimOf f.su3Rep) 3 then f.su2Dim * f.y6 else 0)

def su2DoubletCount (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if intEq f.su2Dim 2 then su3DimOf f.su3Rep else 0)

def su3SqU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if intEq (su3DimOf f.su3Rep) 3 then f.su2Dim * f.qPrime6 else 0)

def su2SqU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if intEq f.su2Dim 2 then su3DimOf f.su3Rep * f.qPrime6 else 0)

def u1YSqU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6 * f.y6 * f.qPrime6)

def u1YU1PrimeSqSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6 * f.qPrime6 * f.qPrime6)

def cubicU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.qPrime6 * f.qPrime6 * f.qPrime6)

def gravU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.qPrime6)

def hasNonzeroU1PrimeCharge (fs : List WeylFermionSpec) : Bool :=
  fs.any (fun f => !intEq f.qPrime6 0)

def checkAnomalies (fs : List WeylFermionSpec) : Bool :=
  !fs.isEmpty &&
  fs.all validFermionIrrep &&
  intEq (su3CubicAnomalySum fs) 0 &&
  intEq (gravAnomalySum fs) 0 &&
  intEq (cubicHyperchargeSum fs) 0 &&
  intEq (su2SqU1AnomalySum fs) 0 &&
  intEq (su3SqU1AnomalySum fs) 0 &&
  intEq (su2DoubletCount fs % 2) 0 &&
  intEq (su3SqU1PrimeSum fs) 0 &&
  intEq (su2SqU1PrimeSum fs) 0 &&
  intEq (u1YSqU1PrimeSum fs) 0 &&
  intEq (u1YU1PrimeSqSum fs) 0 &&
  intEq (cubicU1PrimeSum fs) 0 &&
  intEq (gravU1PrimeSum fs) 0

def checkPositivity (p : PositivitySpec) : Bool :=
  p.cHH ≥ 0 && p.cWWWW ≥ 0 && p.cLL ≥ 0 && p.cHQ * p.cHQ ≤ p.cHH * p.cLL

def within1Sigma (pred : Int) (m : ScaledMeasurement) : Bool :=
  m.halfWidth ≥ 0 &&
  m.center - m.halfWidth ≤ pred &&
  pred ≤ m.center + m.halfWidth

def refutedOutsideNSigma (pred : Int) (m : ScaledMeasurement) (nSigma : Int) : Bool :=
  m.halfWidth > 0 && nSigma > 0 &&
  (pred < m.center - nSigma * m.halfWidth || m.center + nSigma * m.halfWidth < pred)

def checkContract (c : TheoryCertContract) : Bool :=
  checkAnomalies c.fermions &&
  checkPositivity c.positivity &&
  within1Sigma c.muonDeltaAmu1e12 wp25MuonResidual1e12 &&
  within1Sigma c.nNu1e4 pdg2026Nnu1e4

def checkVectorZPrimeUvMatching (uv : VectorZPrimeUvParams) (c : TheoryCertContract) : Bool :=
  let lhs := uv.scale1e4 * uv.mGeV * uv.mGeV * 100
  let rhs := uv.g1e4 * uv.g1e4 * 10000
  let halfUlps := 50 * uv.mGeV * uv.mGeV
  let amuScaled := 10000 * c.muonDeltaAmu1e12
  uv.mGeV ≥ 1000 &&
  !intEq uv.g1e4 0 &&
  uv.scale1e4 > 0 &&
  hasNonzeroU1PrimeCharge c.fermions &&
  rhs - halfUlps ≤ lhs &&
  lhs ≤ rhs + halfUlps &&
  intEq c.positivity.cHH (2 * uv.scale1e4) &&
  intEq c.positivity.cWWWW uv.scale1e4 &&
  intEq c.positivity.cLL (4 * uv.scale1e4) &&
  intEq c.positivity.cHQ (2 * uv.scale1e4) &&
  c.muonDeltaAmu1e12 ≥ 0 &&
  94 * uv.scale1e4 - 5000 ≤ amuScaled &&
  amuScaled ≤ 95 * uv.scale1e4 + 5000 &&
  29900 ≤ c.nNu1e4 &&
  c.nNu1e4 < 30000

structure VerifiedTheoryBundle where
  candidate : TheoryCertContract
  mutants : List TheoryCertContract
  candidateOk : checkContract candidate = true
  minMutants : mutants.length ≥ 2
  mutantsFail : mutants.all (fun m => !checkContract m) = true

def smOneGenFermions : List WeylFermionSpec :=
  [ { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 } ]

def anomalousChiralTripletFermions : List WeylFermionSpec :=
  smOneGenFermions ++ [ { su3Rep := 3, su2Dim := 1, y6 := 0 } ]

theorem checkContract_implies_anomalies (c : TheoryCertContract)
    (h : checkContract c = true) : checkAnomalies c.fermions = true := by
  have h1 := (bool_and_eq_true_iff _ _).mp h
  have h2 := (bool_and_eq_true_iff _ _).mp h1.1
  exact ((bool_and_eq_true_iff _ _).mp h2.1).1

theorem checkContract_implies_positivity (c : TheoryCertContract)
    (h : checkContract c = true) : checkPositivity c.positivity = true := by
  have h1 := (bool_and_eq_true_iff _ _).mp h
  have h2 := (bool_and_eq_true_iff _ _).mp h1.1
  exact ((bool_and_eq_true_iff _ _).mp h2.1).2

theorem checkContract_implies_wp25_muon (c : TheoryCertContract)
    (h : checkContract c = true) :
    within1Sigma c.muonDeltaAmu1e12 wp25MuonResidual1e12 = true := by
  have h1 := (bool_and_eq_true_iff _ _).mp h
  exact ((bool_and_eq_true_iff _ _).mp h1.1).2

theorem checkContract_implies_pdg2026_nnu (c : TheoryCertContract)
    (h : checkContract c = true) :
    within1Sigma c.nNu1e4 pdg2026Nnu1e4 = true :=
  ((bool_and_eq_true_iff _ _).mp h).2

theorem verifiedBundle_separates_mutants (b : VerifiedTheoryBundle) (m : TheoryCertContract)
    (hm : m ∈ b.mutants) : b.candidate ≠ m := by
  intro heq
  have hfail := list_all_eq_true_mp b.mutantsFail m hm
  rw [← heq, b.candidateOk] at hfail
  cases hfail

theorem smOneGen_anomaly_free : checkAnomalies smOneGenFermions = true := by
  decide

theorem chiralColorTriplet_anomaly_rejected :
    su3CubicAnomalySum anomalousChiralTripletFermions = 1 ∧
    checkAnomalies anomalousChiralTripletFermions = false := by
  decide

assert_pure_kernel checkContract_implies_anomalies
assert_pure_kernel checkContract_implies_positivity
assert_pure_kernel checkContract_implies_wp25_muon
assert_pure_kernel checkContract_implies_pdg2026_nnu
assert_pure_kernel verifiedBundle_separates_mutants
assert_pure_kernel smOneGen_anomaly_free
assert_pure_kernel chiralColorTriplet_anomaly_rejected
assert_zero_axioms checkContract_implies_anomalies
assert_zero_axioms checkContract_implies_positivity
assert_zero_axioms checkContract_implies_wp25_muon
assert_zero_axioms checkContract_implies_pdg2026_nnu
assert_zero_axioms verifiedBundle_separates_mutants
assert_zero_axioms smOneGen_anomaly_free
assert_zero_axioms chiralColorTriplet_anomaly_rejected

end PhysProof.TheoryCerts
