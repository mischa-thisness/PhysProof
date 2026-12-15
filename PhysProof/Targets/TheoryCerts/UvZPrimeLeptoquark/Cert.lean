import PhysProof.Targets.TheoryCerts.Contract

/-! Wave 2 Class A Cert (UvZPrimeLeptoquark) — UV candidate pass + 4 mutant refutations. -/

namespace PhysProof.TheoryCerts.UvZPrimeLeptoquark

def candidateSpec : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 0 },
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := (-6) },
    { su3Rep := 1, su2Dim := 1, y6 := 0, qPrime6 := (-6) },
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := (-6) },
    { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 0, qPrime6 := 6 } ]
  positivity := { cHH := 616, cWWWW := 308, cLL := 1232, cHQ := 616 }
  muonDeltaAmu1e12 := 3
  nNu1e4 := 29995

def candidateUvParams : VectorZPrimeUvParams :=
  { g1e4 := (-3490), mGeV := 1988, scale1e4 := 308 }

def mutantAnomalousU1Gauge : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1, qPrime6 := 2 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4), qPrime6 := (-2) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2, qPrime6 := (-2) },
    { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := (-6) },
    { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := 6 },
    { su3Rep := 3, su2Dim := 2, y6 := 1, qPrime6 := 2 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4), qPrime6 := (-2) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2, qPrime6 := (-2) },
    { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := (-6) },
    { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := 6 },
    { su3Rep := 3, su2Dim := 2, y6 := 1, qPrime6 := 2 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4), qPrime6 := (-2) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2, qPrime6 := (-2) },
    { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := (-6) },
    { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := 6 } ]
  positivity := { cHH := 2, cWWWW := 1, cLL := 4, cHQ := 1 }
  muonDeltaAmu1e12 := 1
  nNu1e4 := 30000

def mutantPositivityNegativeCoupling : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 0 },
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := (-6) },
    { su3Rep := 1, su2Dim := 1, y6 := 0, qPrime6 := (-6) },
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := (-6) },
    { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 0, qPrime6 := 6 } ]
  positivity := { cHH := 2, cWWWW := 1, cLL := (-4), cHQ := 0 }
  muonDeltaAmu1e12 := 1
  nNu1e4 := 30000

def mutantLightLmuLtauWp20 : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 0 } ]
  positivity := { cHH := 2, cWWWW := 1, cLL := 4, cHQ := 2 }
  muonDeltaAmu1e12 := 2490
  nNu1e4 := 30000

def mutantLightDiracNuRNnu : TheoryCertContract where
  fermions := [
    { su3Rep := 3, su2Dim := 2, y6 := 1 },
    { su3Rep := (-3), su2Dim := 1, y6 := (-4) },
    { su3Rep := (-3), su2Dim := 1, y6 := 2 },
    { su3Rep := 1, su2Dim := 2, y6 := (-3) },
    { su3Rep := 1, su2Dim := 1, y6 := 6 },
    { su3Rep := 1, su2Dim := 1, y6 := 0 } ]
  positivity := { cHH := 3, cWWWW := 1, cLL := 6, cHQ := 3 }
  muonDeltaAmu1e12 := 1
  nNu1e4 := 32500

theorem candidate_contract_ok : checkContract candidateSpec = true := by
  decide

theorem mutantAnomalousU1Gauge_rejected : checkContract mutantAnomalousU1Gauge = false := by
  decide

theorem mutantPositivityNegativeCoupling_rejected : checkContract mutantPositivityNegativeCoupling = false := by
  decide

theorem mutantLightLmuLtauWp20_rejected : checkContract mutantLightLmuLtauWp20 = false := by
  decide

theorem mutantLightDiracNuRNnu_rejected : checkContract mutantLightDiracNuRNnu = false := by
  decide

theorem candidate_uv_matching_ok :
    checkVectorZPrimeUvMatching candidateUvParams candidateSpec = true := by
  decide

theorem mutantLightLmuLtauWp20_refuted_gt_3sigma_wp25 :
    refutedOutsideNSigma mutantLightLmuLtauWp20.muonDeltaAmu1e12 wp25MuonResidual1e12 3 = true := by
  decide

theorem mutantLightDiracNuRNnu_refuted_gt_3sigma_pdg26 :
    refutedOutsideNSigma mutantLightDiracNuRNnu.nNu1e4 pdg2026Nnu1e4 3 = true := by
  decide

def verifiedBundle : VerifiedTheoryBundle where
  candidate := candidateSpec
  mutants := [mutantAnomalousU1Gauge, mutantPositivityNegativeCoupling, mutantLightLmuLtauWp20, mutantLightDiracNuRNnu]
  candidateOk := candidate_contract_ok
  minMutants := by decide
  mutantsFail := by decide

theorem cert_bundle_all_controls_pass :
    checkContract verifiedBundle.candidate = true ∧
    verifiedBundle.mutants.length ≥ 2 ∧
    verifiedBundle.mutants.all (fun m => !checkContract m) = true :=
  ⟨verifiedBundle.candidateOk, verifiedBundle.minMutants, verifiedBundle.mutantsFail⟩

assert_pure_kernel candidate_contract_ok
assert_pure_kernel candidate_uv_matching_ok
assert_pure_kernel mutantAnomalousU1Gauge_rejected
assert_pure_kernel mutantPositivityNegativeCoupling_rejected
assert_pure_kernel mutantLightLmuLtauWp20_rejected
assert_pure_kernel mutantLightLmuLtauWp20_refuted_gt_3sigma_wp25
assert_pure_kernel mutantLightDiracNuRNnu_rejected
assert_pure_kernel mutantLightDiracNuRNnu_refuted_gt_3sigma_pdg26
assert_pure_kernel cert_bundle_all_controls_pass
assert_zero_axioms candidate_contract_ok
assert_zero_axioms candidate_uv_matching_ok
assert_zero_axioms mutantAnomalousU1Gauge_rejected
assert_zero_axioms mutantPositivityNegativeCoupling_rejected
assert_zero_axioms mutantLightLmuLtauWp20_rejected
assert_zero_axioms mutantLightLmuLtauWp20_refuted_gt_3sigma_wp25
assert_zero_axioms mutantLightDiracNuRNnu_rejected
assert_zero_axioms mutantLightDiracNuRNnu_refuted_gt_3sigma_pdg26
assert_zero_axioms cert_bundle_all_controls_pass

end PhysProof.TheoryCerts.UvZPrimeLeptoquark
