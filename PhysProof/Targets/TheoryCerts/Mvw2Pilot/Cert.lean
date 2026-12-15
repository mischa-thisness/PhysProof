import PhysProof.Targets.TheoryCerts.Contract

/-! Wave 2 Class A Certificate (Mvw2Pilot) — SM null pass + 3 mutant refutations. -/

namespace PhysProof.TheoryCerts.Mvw2Pilot

def candidateSpec : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 } ]
  positivity := { cHH := 0, cWWWW := 0, cLL := 0, cHQ := 0 }
  muonDeltaAmu1e12 := 0
  nNu1e4 := 30000

def mutantAnomalousHypercharge : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 5 } ]
  positivity := { cHH := 1, cWWWW := 1, cLL := 1, cHQ := 0 }
  muonDeltaAmu1e12 := 0
  nNu1e4 := 30000

def mutantPositivitySignFlip : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 } ]
  positivity := { cHH := (-1), cWWWW := 1, cLL := 1, cHQ := 0 }
  muonDeltaAmu1e12 := 0
  nNu1e4 := 30000

def mutantObsoleteWp20BsmShift : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 } ]
  positivity := { cHH := 4, cWWWW := 2, cLL := 4, cHQ := 1 }
  muonDeltaAmu1e12 := 2490
  nNu1e4 := 30000

theorem candidate_contract_ok : checkContract candidateSpec = true := by
  decide

theorem mutantAnomalousHypercharge_rejected : checkContract mutantAnomalousHypercharge = false := by
  decide

theorem mutantPositivitySignFlip_rejected : checkContract mutantPositivitySignFlip = false := by
  decide

theorem mutantObsoleteWp20BsmShift_rejected : checkContract mutantObsoleteWp20BsmShift = false := by
  decide

theorem mutantObsoleteWp20BsmShift_refuted_gt_3sigma_wp25 :
    refutedOutsideNSigma mutantObsoleteWp20BsmShift.muonDeltaAmu1e12 wp25MuonResidual1e12 3 = true := by
  decide

def verifiedBundle : VerifiedTheoryBundle where
  candidate := candidateSpec
  mutants := [mutantAnomalousHypercharge, mutantPositivitySignFlip, mutantObsoleteWp20BsmShift]
  candidateOk := candidate_contract_ok
  minMutants := by decide
  mutantsFail := by decide

theorem cert_bundle_all_controls_pass :
    checkContract verifiedBundle.candidate = true ∧
    verifiedBundle.mutants.length ≥ 2 ∧
    verifiedBundle.mutants.all (fun m => !checkContract m) = true :=
  ⟨verifiedBundle.candidateOk, verifiedBundle.minMutants, verifiedBundle.mutantsFail⟩

assert_pure_kernel candidate_contract_ok
assert_pure_kernel mutantAnomalousHypercharge_rejected
assert_pure_kernel mutantPositivitySignFlip_rejected
assert_pure_kernel mutantObsoleteWp20BsmShift_rejected
assert_pure_kernel mutantObsoleteWp20BsmShift_refuted_gt_3sigma_wp25
assert_pure_kernel cert_bundle_all_controls_pass
assert_zero_axioms candidate_contract_ok
assert_zero_axioms mutantAnomalousHypercharge_rejected
assert_zero_axioms mutantPositivitySignFlip_rejected
assert_zero_axioms mutantObsoleteWp20BsmShift_rejected
assert_zero_axioms mutantObsoleteWp20BsmShift_refuted_gt_3sigma_wp25
assert_zero_axioms cert_bundle_all_controls_pass

end PhysProof.TheoryCerts.Mvw2Pilot
