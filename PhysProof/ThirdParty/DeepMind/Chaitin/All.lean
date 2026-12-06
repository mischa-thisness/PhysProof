/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers-2026 at commit 18792c65c1a00793f457747d168fb4eef3dd5513
  (arxiv/2606.12462/Papers/arxiv_2606_12462/*).
Modifications: umbrella re-export module for `PhysProof.ThirdParty.DeepMind.Chaitin`.
-/

import PhysProof.ThirdParty.DeepMind.Chaitin.Pairing
import PhysProof.ThirdParty.DeepMind.Chaitin.Syntax
import PhysProof.ThirdParty.DeepMind.Chaitin.Deduction
import PhysProof.ThirdParty.DeepMind.Chaitin.Arithmetic
import PhysProof.ThirdParty.DeepMind.Chaitin.ListAppend
import PhysProof.ThirdParty.DeepMind.Chaitin.Coding
import PhysProof.ThirdParty.DeepMind.Chaitin.WellFormed
import PhysProof.ThirdParty.DeepMind.Chaitin.SubstMachine
import PhysProof.ThirdParty.DeepMind.Chaitin.Substitution
import PhysProof.ThirdParty.DeepMind.Chaitin.AxiomChecker
import PhysProof.ThirdParty.DeepMind.Chaitin.ProofMachine
import PhysProof.ThirdParty.DeepMind.Chaitin.Verifier
import PhysProof.ThirdParty.DeepMind.Chaitin.Internalize
import PhysProof.ThirdParty.DeepMind.Chaitin.Parser
import PhysProof.ThirdParty.DeepMind.Chaitin.CKMachine
import PhysProof.ThirdParty.DeepMind.Chaitin.UniversalEval
import PhysProof.ThirdParty.DeepMind.Chaitin.Chaitin
import PhysProof.ThirdParty.DeepMind.Chaitin.Sorites

/-! PhysProof.ThirdParty.DeepMind.Chaitin.All — Ported formalization module. -/

