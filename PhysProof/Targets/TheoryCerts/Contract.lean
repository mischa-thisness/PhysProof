import PhysProof.Util.AssertPureKernel

/-! Immutable Wave 2 Class A TheoryCert Contract — Init-only anomaly, positivity & baseline checks. -/

namespace PhysProof.TheoryCerts

structure WeylFermionSpec where
  su3Dim : Int
  su2Dim : Int
  y6 : Int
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

def gravAnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => f.su3Dim * f.su2Dim * f.y6)

def cubicHyperchargeSum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => f.su3Dim * f.su2Dim * f.y6 * f.y6 * f.y6)

def su2SqU1AnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if f.su2Dim == 2 then f.su3Dim * f.y6 else 0)

def su3SqU1AnomalySum (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if f.su3Dim == 3 then f.su2Dim * f.y6 else 0)

def su2DoubletCount (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f => if f.su2Dim == 2 then f.su3Dim else 0)

def checkAnomalies (fs : List WeylFermionSpec) : Bool :=
  !fs.isEmpty &&
  fs.all (fun f => f.su3Dim > 0 && f.su2Dim > 0) &&
  gravAnomalySum fs == 0 &&
  cubicHyperchargeSum fs == 0 &&
  su2SqU1AnomalySum fs == 0 &&
  su3SqU1AnomalySum fs == 0 &&
  su2DoubletCount fs % 2 == 0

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

structure VerifiedTheoryBundle where
  candidate : TheoryCertContract
  mutants : List TheoryCertContract
  candidateOk : checkContract candidate = true
  minMutants : mutants.length ≥ 2
  mutantsFail : mutants.all (fun m => !checkContract m) = true

def smOneGenFermions : List WeylFermionSpec :=
  [ { su3Dim := 3, su2Dim := 2, y6 := 1 },
    { su3Dim := 3, su2Dim := 1, y6 := -4 },
    { su3Dim := 3, su2Dim := 1, y6 := 2 },
    { su3Dim := 1, su2Dim := 2, y6 := -3 },
    { su3Dim := 1, su2Dim := 1, y6 := 6 } ]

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

assert_pure_kernel checkContract_implies_anomalies
assert_pure_kernel checkContract_implies_positivity
assert_pure_kernel checkContract_implies_wp25_muon
assert_pure_kernel checkContract_implies_pdg2026_nnu
assert_pure_kernel verifiedBundle_separates_mutants
assert_pure_kernel smOneGen_anomaly_free

end PhysProof.TheoryCerts
