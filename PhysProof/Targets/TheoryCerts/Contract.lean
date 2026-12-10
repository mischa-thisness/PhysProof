import PhysProof.Util.AssertPureKernel

/-! Immutable Wave 2 Class A TheoryCert Contract — Init-only SM/U(1)' anomalies, cones & UV match. -/

namespace PhysProof.TheoryCerts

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
  if su3Rep == 3 then 1 else if su3Rep == (-3) then (-1) else 0

def validFermionIrrep (f : WeylFermionSpec) : Bool :=
  (f.su3Rep == 1 || f.su3Rep == 3 || f.su3Rep == (-3)) &&
  (f.su2Dim == 1 || f.su2Dim == 2)

def su3CubicAnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3CubicCoeff f.su3Rep * f.su2Dim)

def gravAnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6)

def cubicHyperchargeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6 * f.y6 * f.y6)

def su2SqU1AnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if f.su2Dim == 2 then su3DimOf f.su3Rep * f.y6 else 0)

def su3SqU1AnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if su3DimOf f.su3Rep == 3 then f.su2Dim * f.y6 else 0)

def su2DoubletCount (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if f.su2Dim == 2 then su3DimOf f.su3Rep else 0)

def su3SqU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if su3DimOf f.su3Rep == 3 then f.su2Dim * f.qPrime6 else 0)

def su2SqU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if f.su2Dim == 2 then su3DimOf f.su3Rep * f.qPrime6 else 0)

def u1YSqU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6 * f.y6 * f.qPrime6)

def u1YU1PrimeSqSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.y6 * f.qPrime6 * f.qPrime6)

def cubicU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.qPrime6 * f.qPrime6 * f.qPrime6)

def gravU1PrimeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => su3DimOf f.su3Rep * f.su2Dim * f.qPrime6)

def hasNonzeroU1PrimeCharge (fs : List WeylFermionSpec) : Bool :=
  fs.any (fun f => f.qPrime6 != 0)

def checkAnomalies (fs : List WeylFermionSpec) : Bool :=
  !fs.isEmpty &&
  fs.all validFermionIrrep &&
  su3CubicAnomalySum fs == 0 &&
  gravAnomalySum fs == 0 &&
  cubicHyperchargeSum fs == 0 &&
  su2SqU1AnomalySum fs == 0 &&
  su3SqU1AnomalySum fs == 0 &&
  su2DoubletCount fs % 2 == 0 &&
  su3SqU1PrimeSum fs == 0 &&
  su2SqU1PrimeSum fs == 0 &&
  u1YSqU1PrimeSum fs == 0 &&
  u1YU1PrimeSqSum fs == 0 &&
  cubicU1PrimeSum fs == 0 &&
  gravU1PrimeSum fs == 0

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
  uv.g1e4 != 0 &&
  uv.scale1e4 > 0 &&
  hasNonzeroU1PrimeCharge c.fermions &&
  rhs - halfUlps ≤ lhs &&
  lhs ≤ rhs + halfUlps &&
  c.positivity.cHH == 2 * uv.scale1e4 &&
  c.positivity.cWWWW == uv.scale1e4 &&
  c.positivity.cLL == 4 * uv.scale1e4 &&
  c.positivity.cHQ == 2 * uv.scale1e4 &&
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
  unfold checkContract at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem checkContract_implies_positivity (c : TheoryCertContract)
    (h : checkContract c = true) : checkPositivity c.positivity = true := by
  unfold checkContract at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem checkContract_implies_wp25_muon (c : TheoryCertContract)
    (h : checkContract c = true) :
    within1Sigma c.muonDeltaAmu1e12 wp25MuonResidual1e12 = true := by
  unfold checkContract at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem checkContract_implies_pdg2026_nnu (c : TheoryCertContract)
    (h : checkContract c = true) :
    within1Sigma c.nNu1e4 pdg2026Nnu1e4 = true := by
  unfold checkContract at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem verifiedBundle_separates_mutants (b : VerifiedTheoryBundle) (m : TheoryCertContract)
    (hm : m ∈ b.mutants) : b.candidate ≠ m := by
  intro heq
  have hfail := List.all_eq_true.mp b.mutantsFail m hm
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

end PhysProof.TheoryCerts
