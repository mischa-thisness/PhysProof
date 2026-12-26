# Handover: Spinfoam Boundary (Baez 1998)

## 1. Branch, Commits & Scope Status

- **Branch:** `gemini/spinfoam-boundary` (branched from `ebddd998`)
- **Lean-verified code commit SHA:** `10d6960357e98d1a2a8ee56b8d7e2d1e83d80f65`
- **New Lean 4 files added (zero upstream files modified):**
  1. `PhysProof/Foundations/Pregeometry/SpinfoamBoundary.lean` (1,829 lines)
  2. `PhysProof/Foundations/Pregeometry/SpinfoamBoundaryGluing.lean` (2,816 lines)
  3. `PhysProof/Foundations/Pregeometry/SpinfoamBoundaryExamples.lean` (2,110 lines)
- **Upstream files verified untouched:** `SpinfoamGluing.lean`, `SpinNetworkFunction.lean`, `SpinNetwork.lean`, `SpinfoamModel.lean`, `PhysProof/All.lean`, `PhysProof/Validation/*`, `PhysProof/Axioms/*`, `README.md`, `TRUST.md`, `docs/ATLAS.md`, `references.bib`.
- **Placeholder retirement checklist on integration (`SpinfoamBoundaryHolds.placeholder`):**
  1. `PhysProof/Foundations/Pregeometry/SpinfoamModel.lean:61-65` — remove `opaque SpinfoamBoundaryHolds : Prop`, `axiom SpinfoamBoundaryHolds.placeholder : SpinfoamBoundaryHolds`, and `theorem spinfoamBoundary : SpinfoamBoundaryHolds` (or replace with a theorem referencing `LabelledSpinFoam.boundarySpinNetwork_gaugeTransform`).
  2. `PhysProof/Axioms/AxiomLists.lean:89` — remove `"SpinfoamBoundaryHolds.placeholder"` from the tracked placeholder list.
  3. `formalization.yaml:180` — remove `PhysProof.Pregeometry.SpinfoamBoundaryHolds.placeholder` from the live axiom list.
  4. `PhysProof/Validation/RootGates.lean` — add `assert_axiom_retired "PhysProof.Pregeometry.SpinfoamBoundaryHolds.placeholder"` once replaced.
- **Primary literature source verified directly from `arXiv:gr-qc/9709052` (`foam.tex`):**
  John C. Baez, *"Spin Foam Models"*, *Classical and Quantum Gravity* 15 (1998), 1827–1858, DOI `10.1088/0264-9381/15/7/004`, `arXiv:gr-qc/9709052` (Section 1 Definitions 1–4, Remark 3 Equations (1)–(2), and Appendix B).

---

## 2. Exact Lean 4 Definitions & Proved Theorem Statements

### 2.1 `PhysProof/Foundations/Pregeometry/SpinfoamBoundary.lean`

Core structures and derived boundary constructions (namespace `PhysProof.Pregeometry.SpinfoamBoundary`):
- `dualRep {G : Type*} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) : G →* Matrix (Fin n) (Fin n) ℂ` (`g ↦ (ρ g⁻¹)ᵀ`)
- `SpinNetworkData (G : Type*) [Group G]` (finite graph `(Vertex, Edge, src, tgt)`, dimensions `dim`, complex matrix representations `rep`, vertex tensors `intertwiner`, proof `isIntertwiner : ∀ v, SpinNetworkFunction.IsIntertwiner src tgt dim rep v (intertwiner v)`)
- `SpinNetworkIso {G : Type*} [Group G] (Ψ₁ Ψ₂ : SpinNetworkData G)` with `.symm`, `.trans`, and `.eval_eq`
- `Orient` (`incoming | outgoing`) and `OrientedTwoComplex` (finite combinatorial 2-graph satisfying Baez 1998 Remark 3 Equations (1)–(2) via `face_boundary_consistent`), with `FaceSide`, `nextSide`, `prevSide`, `OutSide`, `InSide`, `EdgeOutIndex`, `EdgeInIndex`, `EdgeTensor`, `IsEdgeIntertwiner`
- `CollaredBoundary (K : OrientedTwoComplex)` (purely combinatorial collar axioms: disjoint source/target vertices and edges, unique face-side per free edge, unique directed collar edge per boundary vertex with Stokes cylinder direction `source` exiting / `target` entering, and alternating free/collar sides around boundary vertices)
- Derived boundary graph and labels: `BdryVert`, `BdryEdge`, `bdrySrc`, `bdryTgt`, `matchesSide`, `bdryDim`, `bdryRep` (dualized via `dualRep` when `¬matchesSide`), `outSideEquiv`, `inSideEquiv`, `boundaryIndexEquiv`, `inducedBdryTensor`
- `LabelledSpinFoam (G : Type*) [Group G]` (carries `complex`, `boundary`, `faceDim`, `faceRep`, `edgeTensor` on non-free edges, and `edgeIntertwiner : ∀ e he, complex.IsEdgeIntertwiner faceDim faceRep e (edgeTensor e he)`), inducing `boundarySpinNetwork`, `sourceBoundary`, `targetBoundary`, and unitary `fullOrientedBoundary`

Headline theorems:
```lean
theorem SpinNetworkData.eval_gaugeTransform (Ψ : SpinNetworkData G)
    (g : Ψ.Vertex → G) (h : Ψ.Edge → G) :
    Ψ.eval (gaugeTransform Ψ.src Ψ.tgt g h) = Ψ.eval h

theorem SpinNetworkData.dual_eval (Ψ : SpinNetworkData G)
    (hU : ∀ e g, Ψ.rep e g ∈ Matrix.unitaryGroup (Fin (Ψ.dim e)) ℂ) (h : Ψ.Edge → G) :
    (Ψ.dual hU).eval h = star (Ψ.eval h)

theorem SpinNetworkData.tensor_eval (Ψ₁ Ψ₂ : SpinNetworkData G)
    (h₁ : Ψ₁.Edge → G) (h₂ : Ψ₂.Edge → G) :
    (Ψ₁.tensor Ψ₂).eval (Sum.elim h₁ h₂) = Ψ₁.eval h₁ * Ψ₂.eval h₂

theorem SpinNetworkIso.eval_eq {Ψ₁ Ψ₂ : SpinNetworkData G}
    (φ : SpinNetworkIso Ψ₁ Ψ₂) (h : Ψ₂.Edge → G) :
    Ψ₂.eval h = Ψ₁.eval (fun e => h (φ.eE e))

theorem CollaredBoundary.freeEdge_faceIncidenceCount_eq_one
    (e : K.Edge) (he : B.isFree e) :
    Fintype.card {s : K.FaceSide // K.sideEdge s = e} = 1

theorem CollaredBoundary.boundary_factor_eq (d : K.Face → ℕ)
    (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ) (side : BdrySide) (v : B.BdryVert side)
    (g : G) (a a' : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b b' : InIndex (B.bdryTgt side) (B.bdryDim d side) v) :
    (∏ e : {e : B.BdryEdge side // B.bdrySrc side e = v}, B.bdryRep d ρ side e g (a e) (a' e)) *
      (∏ e : {e : B.BdryEdge side // B.bdryTgt side e = v},
        B.bdryRep d ρ side e g⁻¹ (b' e) (b e)) =
    (∏ t : K.OutSide (B.collarEdge side v),
        ρ t.1.1 g ((B.boundaryIndexEquiv d side v (a, b)).1 t)
          ((B.boundaryIndexEquiv d side v (a', b')).1 t)) *
      (∏ t : K.InSide (B.collarEdge side v),
        ρ t.1.1 g⁻¹ ((B.boundaryIndexEquiv d side v (a', b')).2 t)
          ((B.boundaryIndexEquiv d side v (a, b)).2 t))

theorem CollaredBoundary.inducedBdryTensor_isIntertwiner_iff (d : K.Face → ℕ)
    (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ) (side : BdrySide) (v : B.BdryVert side)
    (ι : K.EdgeTensor d (B.collarEdge side v)) :
    IsIntertwiner (B.bdrySrc side) (B.bdryTgt side) (B.bdryDim d side)
        (B.bdryRep d ρ side) v (B.inducedBdryTensor d side v ι) ↔
      K.IsEdgeIntertwiner d ρ (B.collarEdge side v) ι

theorem LabelledSpinFoam.bdryTensor_isIntertwiner (F : LabelledSpinFoam G)
    (side : BdrySide) (v : F.boundary.BdryVert side) :
    IsIntertwiner (F.boundary.bdrySrc side) (F.boundary.bdryTgt side)
      (F.boundary.bdryDim F.faceDim side) (F.boundary.bdryRep F.faceDim F.faceRep side)
      v (F.bdryTensor side v)

theorem LabelledSpinFoam.boundarySpinNetwork_gaugeTransform (F : LabelledSpinFoam G)
    (side : BdrySide) (g : F.boundary.BdryVert side → G) (h : F.boundary.BdryEdge side → G) :
    (F.boundarySpinNetwork side).eval
        (gaugeTransform (F.boundary.bdrySrc side) (F.boundary.bdryTgt side) g h) =
      (F.boundarySpinNetwork side).eval h

theorem LabelledSpinFoam.bdryRep_unitary (F : LabelledSpinFoam G)
    (hU : ∀ f g, F.faceRep f g ∈ Matrix.unitaryGroup (Fin (F.faceDim f)) ℂ)
    (side : BdrySide) (e : (F.boundarySpinNetwork side).Edge) (g : G) :
    (F.boundarySpinNetwork side).rep e g ∈
      Matrix.unitaryGroup (Fin ((F.boundarySpinNetwork side).dim e)) ℂ

theorem LabelledSpinFoam.fullOrientedBoundary_eval (F : LabelledSpinFoam G)
    (hU : ∀ f g, F.faceRep f g ∈ Matrix.unitaryGroup (Fin (F.faceDim f)) ℂ)
    (h₁ : F.sourceBoundary.Edge → G) (h₂ : F.targetBoundary.Edge → G) :
    (F.fullOrientedBoundary hU).eval (Sum.elim h₁ h₂) =
      star (F.sourceBoundary.eval h₁) * F.targetBoundary.eval h₂
```

### 2.2 `PhysProof/Foundations/Pregeometry/SpinfoamBoundaryGluing.lean`

Constructions and headline theorems (namespace `PhysProof.Pregeometry.SpinfoamBoundary`):
- Cylinder spin foam: `cylinderComplex`, `cylinderBoundary`, `cylinderSpinFoam`, `cylinderSpinFoam_source_iso`, `cylinderSpinFoam_target_iso`
- Full spin-network boundary matching & 2-complex gluing (Baez Appendix B): `BoundaryMatch` (matching vertices, edges, `src`, `tgt`, dimensions, edge representations, **and** boundary vertex intertwiners; equivalent to `SpinNetworkIso F₁.targetBoundary F₂.sourceBoundary` via `ofIso`/`toIso`), `Gluing.glueComplex`, `Gluing.glueBoundary`, `Gluing.seamSide1`/`seamSide2`, `Gluing.seamEdgeTensor` (proved `IsEdgeIntertwiner` in all 4 face-orientation cases `(in|out) × (in|out)` without unitarity), `Gluing.glueSpinFoam`, `Gluing.glue_source_iso`, `Gluing.glue_target_iso`, `LabelledSpinFoam.glue`
- Unlabelled 2-complex state-sum bridge (`StateSumBridge`): `toFoam`, `toUnitFoam`, `toFoamReindexed`, `seamContinuousAmplitude`

Headline theorems:
```lean
theorem cylinderSpinFoam_source_eval (Ψ : SpinNetworkData G)
    (h : (cylinderSpinFoam Ψ).sourceBoundary.Edge → G) :
    (cylinderSpinFoam Ψ).sourceBoundary.eval h =
      Ψ.eval (fun e => h ⟨Sum.inl (Sum.inl e), trivial⟩)

theorem cylinderSpinFoam_target_eval (Ψ : SpinNetworkData G)
    (h : (cylinderSpinFoam Ψ).targetBoundary.Edge → G) :
    (cylinderSpinFoam Ψ).targetBoundary.eval h =
      Ψ.eval (fun e => h ⟨Sum.inl (Sum.inr e), trivial⟩)

theorem BoundaryMatch.eval_eq {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (h : F₂.sourceBoundary.Edge → G) :
    F₂.sourceBoundary.eval h = F₁.targetBoundary.eval (fun e => h (φ.eE e))

theorem LabelledSpinFoam.glue_source_eval (F₁ : LabelledSpinFoam G)
    {F₂ : LabelledSpinFoam G} (φ : BoundaryMatch F₁ F₂)
    (h : (F₁.glue φ).sourceBoundary.Edge → G) :
    (F₁.glue φ).sourceBoundary.eval h =
      F₁.sourceBoundary.eval (fun e => h ⟨Sum.inl e.val, e.property⟩)

theorem LabelledSpinFoam.glue_target_eval (F₁ : LabelledSpinFoam G)
    {F₂ : LabelledSpinFoam G} (φ : BoundaryMatch F₁ F₂)
    (h : (F₁.glue φ).targetBoundary.Edge → G) :
    (F₁.glue φ).targetBoundary.eval h =
      F₂.targetBoundary.eval
        (fun e => h ⟨Sum.inr ⟨e.val, fun hs => F₂.boundary.edges_disjoint e.val ⟨hs, e.property⟩⟩,
          e.property⟩)

theorem StateSumBridge.cylinder_toUnitFoam_amplitude (Ψ : SpinNetworkData G)
    (L : Type) [Fintype L]
    (a : (cylinderSpinFoam Ψ).boundary.BdryEdge .source → L)
    (b : (cylinderSpinFoam Ψ).boundary.BdryEdge .target → L) :
    (toUnitFoam (cylinderSpinFoam Ψ).boundary L).amplitude a b =
      (Foam.cylinder L Ψ.Edge).amplitude
        (fun e => a ⟨Sum.inl (Sum.inl e), trivial⟩)
        (fun e => b ⟨Sum.inl (Sum.inr e), trivial⟩)

theorem StateSumBridge.cylinder_toUnitFoam_amplitude_eq_ite (Ψ : SpinNetworkData G)
    (L : Type) [Fintype L] [DecidableEq L]
    (a : (cylinderSpinFoam Ψ).boundary.BdryEdge .source → L)
    (b : (cylinderSpinFoam Ψ).boundary.BdryEdge .target → L) :
    (toUnitFoam (cylinderSpinFoam Ψ).boundary L).amplitude a b =
      if (fun e => a ⟨Sum.inl (Sum.inl e), trivial⟩) =
         (fun e => b ⟨Sum.inl (Sum.inr e), trivial⟩) then 1 else 0

theorem StateSumBridge.seamContinuousAmplitude_eq_foam_glue {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (L : Type) [Fintype L]
    (faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂) (a c) :
    seamContinuousAmplitude φ L faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂ a c =
      ((toFoam F₁.boundary L faceAmp₁ vertexAmp₁).glue
        (toFoamReindexed φ L faceAmp₂ vertexAmp₂)).amplitude a c

theorem StateSumBridge.seamContinuousAmplitude_comp {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (L : Type) [Fintype L]
    (faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂) (a c) :
    seamContinuousAmplitude φ L faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂ a c =
      ∑ b : F₁.boundary.BdryEdge .target → L,
        (toFoam F₁.boundary L faceAmp₁ vertexAmp₁).amplitude a b *
          (toFoamReindexed φ L faceAmp₂ vertexAmp₂).amplitude b c
```

### 2.3 `PhysProof/Foundations/Pregeometry/SpinfoamBoundaryExamples.lean`

Concrete non-trivial witnesses and negative controls (namespace `PhysProof.Pregeometry.SpinfoamBoundary.Examples`):
- **Loop cylinder & self-glued loop** (exercising self-loop edge with 2 incidences on the single collar edge): `loopSpinNetwork_eval`, `loopCylinderFoam_source_eval`, `loopCylinderFoam_target_eval`, `loopCylinderFoam_unit_amplitude`, `loopGluedFoam_source_eval`, `loopGluedFoam_target_eval`
- **Non-abelian $\mathrm{SU}(2)$ (`Matrix.specialUnitaryGroup (Fin 2) ℂ`) & unitary spin-$\frac{1}{2}$ / Pauli spin-$1$ reps:** `su2_nonabelian`, `su2FundRep_unitary`, `su2AdjRep_unitary`
- **Trivalent $\mathrm{SU}(2)$ theta spin network ($\frac{1}{2}, \frac{1}{2}, 1$), cylinder, full boundary, and self-glued 6-face foam:**
  - `thetaSpinNetwork_eval_one : thetaSpinNetwork.eval (fun _ => 1) = 3`
  - `thetaSpinNetwork_eval_diag : thetaSpinNetwork.eval thetaDiagHolonomy = 1` (non-constant, non-zero evaluation on nontrivial holonomy `(su2DiagI, su2DiagI, 1)`)
  - `thetaCylinderFoam_source_eval_one = 3`, `thetaCylinderFoam_target_eval_one = 3`, `thetaCylinderFoam_full_eval_one = 9`
  - `thetaCylinderFoam_source_eval_diag_gaugeTransform = 1` (gauge invariance on nontrivial holonomy under arbitrary gauge transform)
  - `thetaGluedFoam_face_count : Fintype.card thetaGluedFoam.complex.Face = 6`, `thetaGluedFoam_source_eval_one = 3`, `thetaGluedFoam_target_eval_one = 3`
- **Orientation-flipped face foam & mixed-orientation gluing** (exercising `¬matchesSide`, `dualRep`, and the `(incoming, incoming)` dualized Kronecker pairing branch on seam edge 0 alongside `(outgoing, incoming)` on seam edge 1):
  - `thetaFlippedFaceFoam_source_flipped`, `thetaFlippedFaceFoam_target_flipped`
  - `thetaFlippedFaceFoam_source_eval_one = 3`, `thetaFlippedFaceFoam_target_eval_one = 3`
  - `thetaMixedGluedFoam_source_eval_one = 3`, `thetaMixedGluedFoam_target_eval_one = 3`
  - `thetaMixedGluedFoam_seam0_same_orient` (`.incoming ∧ .incoming`), `thetaMixedGluedFoam_seam1_opp_orient` (`.outgoing ∧ .incoming`)
- **Non-intertwiner negative controls** (replacing collar edge `Sum.inr false` by non-intertwiner `badThetaEdgeTensor`):
  - `badThetaBdryTensor_not_isIntertwiner`
  - `badThetaEdgeTensor_not_isEdgeIntertwiner`
  - `badThetaEdgeTensor_inducedBdry_not_isIntertwiner` (direct witness via `CollaredBoundary.inducedBdryTensor_isIntertwiner_iff`)
  - `badTheta_eval_holonomy = Complex.I / 2`, `badTheta_eval_gaugeTransform = -(Complex.I / 2)`
  - `badTheta_breaks_gaugeInvariance` (`-Complex.I / 2 ≠ Complex.I / 2`)

---

## 3. Verbatim Machine Checks (`#print axioms`, 11 Root Linters, Simp/Instance Ratchet, Hygiene)

### 3.1 Verbatim `#print axioms` (52/52 Headline Theorems)

```text
'PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.eval_gaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.dual_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.tensor_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkIso.eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.freeEdge_faceIncidenceCount_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.boundary_factor_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.inducedBdryTensor_isIntertwiner_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.bdryTensor_isIntertwiner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.bdryRep_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.fullOrientedBoundary_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_target_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.BoundaryMatch.eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_target_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.cylinder_toUnitFoam_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.cylinder_toUnitFoam_amplitude_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_eq_foam_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.loopSpinNetwork_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.loopCylinderFoam_source_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.loopCylinderFoam_target_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.loopCylinderFoam_unit_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.loopGluedFoam_source_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.loopGluedFoam_target_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.su2_nonabelian' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.su2FundRep_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.su2AdjRep_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaSpinNetwork_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaSpinNetwork_eval_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaCylinderFoam_source_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaCylinderFoam_source_eval_diag_gaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaCylinderFoam_target_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaCylinderFoam_full_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaGluedFoam_face_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaGluedFoam_source_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaGluedFoam_target_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaFlippedFaceFoam_source_flipped' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaFlippedFaceFoam_target_flipped' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaFlippedFaceFoam_source_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaFlippedFaceFoam_target_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaMixedGluedFoam_source_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaMixedGluedFoam_target_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaMixedGluedFoam_seam0_same_orient' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.thetaMixedGluedFoam_seam1_opp_orient' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.badThetaBdryTensor_not_isIntertwiner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.badThetaEdgeTensor_not_isEdgeIntertwiner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.badThetaEdgeTensor_inducedBdry_not_isIntertwiner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.badTheta_eval_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.badTheta_eval_gaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.SpinfoamBoundary.Examples.badTheta_breaks_gaugeInvariance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.2 Verbatim 11-Root-Linter & Simp/Instance Ratchet Output (3 New Modules)

```text
PhysProof.Foundations.Pregeometry.SpinfoamBoundary: gSimpAll=0 gUserSimp=0 sSimp=0 mInst=0 sInst=0 gSimpNames=[] mInstNames=[]
PhysProof.Foundations.Pregeometry.SpinfoamBoundaryGluing: gSimpAll=0 gUserSimp=0 sSimp=0 mInst=0 sInst=0 gSimpNames=[] mInstNames=[]
PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples: gSimpAll=0 gUserSimp=0 sSimp=0 mInst=0 sInst=0 gSimpNames=[] mInstNames=[]
-- Found 0 errors in 213 declarations (plus 292 automatically generated ones) in PhysProof.Foundations.Pregeometry.SpinfoamBoundary with 11 linters
-- All linting checks passed!
-- Found 0 errors in 126 declarations (plus 379 automatically generated ones) in PhysProof.Foundations.Pregeometry.SpinfoamBoundaryGluing with 11 linters
-- All linting checks passed!
-- Found 0 errors in 126 declarations (plus 217 automatically generated ones) in PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples with 11 linters
-- All linting checks passed!
```
Combined across the 3 new modules: **`465` declarations (`+ 888` auto-generated)**, `0` errors across all **11** root linters (`vacuousDecl`, `sorryInDef`, `barePropField`, `impossibleInstance`, `synTaut`, `checkUnivs`, `universeBumpWitness`, `tierZeroHygiene`, `unusedPhysicsHyp`, `unusedPhysicsDataBinder`, `partialDomainJunk`), and **`0` global simp / `0` scoped simp / `0` global Mathlib instance / `0` scoped instance** additions to `#ratchet_simp_and_mathlib_instances`.

### 3.3 Verbatim `check_lean_hygiene.py` Output (3 New Files)

```text
Lean hygiene gate FAILED: 3 violation(s) across 3 project .lean files (337 protected Apache files) in 0.20s:
  [barrel_completeness] 3 finding(s):
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.SpinfoamBoundary` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.SpinfoamBoundaryGluing` — would bypass root gates!)
```
Zero file-level hygiene violations; the 3 `[barrel_completeness]` notices reflect only that `PhysProof/All.lean` is intentionally untouched on this branch. All 3 modules built cleanly via `lake build PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples` (`Build completed successfully (3716 jobs).`, `0` errors, `0` semantic warnings; Mathlib style hints from `weak.linter.mathlibStandardSet` only).

---

## 4. Independent Adversarial Blind Review Summary & Resolutions

Two independent fresh adversarial audits (`Gemini Neon (XHigh)`) audited all 3 new files against Baez (1998) `gr-qc/9709052` (`foam.tex`), `SpinfoamGluing.lean`, `SpinNetworkFunction.lean`, `SpinfoamModel.lean`, and PhysProof root gates:

- **First Blind Review (`093a48bd`, verdict `CONDITIONAL PASS` — `0` CRITICAL soundness bugs):** Verified core boundary extraction genuinely non-tautological (`outSideEquiv`, `inSideEquiv`, `boundaryIndexEquiv`, `boundary_factor_eq`, `inducedBdryTensor_isIntertwiner_iff`) and all orientation/dualization signs algebraically sound. Actionable findings resolved in commit `a5d7d9de`:
  1. **MAJOR-1 (FIXED):** `BoundaryMatch` previously matched only boundary graph + edge representations and omitted `map_intertwiner`, allowing gluing across mismatched intermediate spin-network intertwiners. **Fix:** Added `SpinNetworkIso.symm` and `SpinNetworkIso.trans` in `SpinfoamBoundary.lean`; added `map_intertwiner`, `BoundaryMatch.toIso`, and `BoundaryMatch.eval_eq` in `SpinfoamBoundaryGluing.lean` so `BoundaryMatch F₁ F₂` is equivalent to `SpinNetworkIso F₁.targetBoundary F₂.sourceBoundary`; updated all example gluings (`loopGluedFoam`, `thetaGluedFoam`, `thetaMixedGluedFoam`) to carry full intertwiner-preserving isomorphisms.
  2. **MINOR-4 (FIXED):** Added explicit nontrivial non-abelian $\mathrm{SU}(2)$ holonomy witness (`thetaSpinNetwork_eval_diag = 1 ≠ 3`, `thetaCylinderFoam_source_eval_diag_gaugeTransform = 1`) and explicit seam-orientation witnesses (`thetaMixedGluedFoam_seam0_same_orient` proving `(incoming, incoming)` and `thetaMixedGluedFoam_seam1_opp_orient` proving `(outgoing, incoming)`).
  3. **MINOR-5 (FIXED):** Added in-file `assert_pure_kernel` and `assert_no_sorry` directives across headline theorems in all 3 files.
- **Second Adversarial Audit (`062b63a4`, resolved in commit `10d69603`):**
  1. **BLOCKING `#ratchet_simp_and_mathlib_instances` (FIXED):** Removed global `@[simp]` from `dualRep_apply`, `dualRep_inv_apply`, `dualRep_dualRep`, and `Orient.flip_flip` (passing `dualRep_apply`/`dualRep_inv_apply` explicitly at the two local `simp` call sites in `boundary_factor_eq`), and added `set_option genSizeOfSpec false in` before `inductive Orient` and `inductive BdrySide`, reducing global simp additions from `8` (`4` user + `4` `sizeOf_spec`) to `0` (`gSimpAll=0, gUserSimp=0, sSimp=0, mInst=0, sInst=0`).
  2. **Module `/-!` headers & `assert_no_sorry` completeness (FIXED):** Scoped `SpinfoamBoundary.lean` and `SpinfoamBoundaryGluing.lean` `/-!` headers strictly to what each file proves, and added missing `assert_no_sorry` checks for `CollaredBoundary.freeEdge_faceIncidenceCount_eq_one` and `StateSumBridge.seamContinuousAmplitude_eq_foam_glue`.
  3. **Handover copy, ledger scope, and chronicle schema (FIXED):** Tightened `HeadlineScopeLedger.lean` / `docs/ATLAS.md` claims, added per-module dossier page copy for all 3 modules, converted `adversarial_audit_catches` to schema-valid objects verified by `chronicle_build.validate_chronicle_source`, updated placeholder retirement references, and scrubbed all private remote/hostname strings.
- **Design/scope boundaries preserved verbatim (MAJOR-2, MAJOR-3, MAJOR-4, MINOR-1–3):** Documented explicitly in Section 5 below and in the page/journal copy.

---

## 5. Honest Coverage vs. Not Covered (Scope Boundaries)

### Covered
1. **Derived collared boundary of a labelled oriented 2-complex:** Given a finite combinatorial `OrientedTwoComplex` with a `CollaredBoundary`, face representations `faceRep` of an arbitrary group `[Group G]`, and non-free edge tensors satisfying `IsEdgeIntertwiner`, the source and target boundary graphs (`BdryVert`, `BdryEdge`, `bdrySrc`, `bdryTgt`), edge representations (`bdryRep`, dualized via `dualRep` when face orientation opposes the side convention), and boundary vertex tensors (`bdryTensor`) are derived from incidence/corner bijections, satisfy the biconditional `inducedBdryTensor_isIntertwiner_iff` and `bdryTensor_isIntertwiner`, and yield gauge-invariant spin network functions (`boundarySpinNetwork_gaugeTransform`).
2. **Unitary full oriented boundary:** Assuming every face representation is unitary (`Matrix.unitaryGroup`), `fullOrientedBoundary` (`sourceBoundary.dual.tensor targetBoundary`) is a valid `SpinNetworkData G` whose evaluation factors as `star (F.sourceBoundary.eval h₁) * F.targetBoundary.eval h₂`.
3. **Cylinder and 2-complex gluing:** Every `SpinNetworkData G` lifts to `cylinderSpinFoam Ψ` with source and target boundaries isomorphic to `Ψ`; gluing two `LabelledSpinFoam G`s along a full `BoundaryMatch` (matching graph, reps, and intertwiners) yields a valid `LabelledSpinFoam G` with dualized Kronecker identity intertwiners on all seam edges (all 4 orientation cases proved without unitarity) and preserves outer source and target boundaries up to `SpinNetworkIso`.
4. **Unlabelled state-sum bridge (`StateSumBridge`):** Maps `(K, B)` with externally supplied `L`, `faceAmp`, `vertexAmp` to `SpinfoamGluing.Foam`, matching `Foam.amplitude_cylinder` for unit cylinder weights and `Foam.amplitude_glue` via `seamContinuousAmplitude` (imposing seam face-label equality and trivial seam-vertex weights `1`).
5. **Non-trivial witnesses and negative controls:** Loop cylinder and glued loop; non-abelian $\mathrm{SU}(2)$ trivalent theta ($\frac{1}{2}, \frac{1}{2}, 1$) spin network (evaluated at both trivial `= 3` and nontrivial diagonal `= 1` holonomies), cylinder, full boundary (`= 9`), self-glued 6-face foam, orientation-flipped face foam exercising `¬matchesSide`/`dualRep`, mixed-orientation glued foam exercising `(incoming, incoming)` and `(outgoing, incoming)` seam intertwiners, and a non-intertwiner negative control breaking `IsEdgeIntertwiner`, induced boundary `IsIntertwiner`, and gauge invariance (`-Complex.I / 2 ≠ Complex.I / 2`).

### Not Covered (Explicit Limits)
1. **Combinatorial 2-graphs, not embedded PL complexes:** No piecewise-linear cell embeddings in $\mathbb{R}^n$ (Baez Appendix A), compact Lie group topology, irreducibility classification (`su2FundRep` and `su2AdjRep` are proved unitary, not formally proved irreducible), or Baez Appendix B nondegeneracy. Interior faces may have length $\ge 1$, self-loops and repeated edges in a face are permitted, and `CollaredBoundary` assumes disjoint source and target vertices/edges (excluding pinched cobordisms).
2. **Stokes collar orientation convention vs. Baez Def 3:** `source` ($t=0$) matches `.incoming` face orientation with collar edge exiting the source vertex, while `target` ($t=1$) matches `.outgoing` face orientation with collar edge entering the target vertex (dualizing via `dualRep` when opposed). This Stokes cylinder sign at `target` is opposite to Baez Definition 3's literal $\emptyset \to \Psi$ `incoming` convention.
3. **Unitary restriction on `dual` / `fullOrientedBoundary`:** `SpinNetworkData.dual` and `fullOrientedBoundary` assume unitary face representations, and `fullOrientedBoundary` is defined as `sourceBoundary.dual.tensor targetBoundary` rather than extracted from a single-sided one-boundary collar.
4. **No Baez Appendix B spin-foam equivalence category:** No equivalence relation (affine transformation, subdivision, orientation reversal), no gluing associativity, and no cylinder left/right identity law on `LabelledSpinFoam` (gluing keeps separate faces `F₁.Face ⊕ F₂.Face` and separate seam collar edges meeting at interior seam vertices).
5. **Unlabelled `StateSumBridge`:** `toFoam` does not compute `faceAmp`/`vertexAmp` from `faceRep`/`edgeTensor`, uses noncanonical `Classical.choice` (`Fintype.equivFin`) corner ordering, and `seamContinuousAmplitude` enforces seam face-label continuity and trivial seam-vertex weights (`1`) rather than calling `toFoam` directly on `F₁.glue φ`.

---

## 6. Integration Snippets (Ready for Landing Slot)

### 6.1 `PhysProof/All.lean` (alphabetical under `PhysProof.Foundations.Pregeometry`)

```lean
import PhysProof.Foundations.Pregeometry.SpinfoamBoundary
import PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples
import PhysProof.Foundations.Pregeometry.SpinfoamBoundaryGluing
```

### 6.2 `references.bib` (verified DOI `10.1088/0264-9381/15/7/004`, `arXiv:gr-qc/9709052`)

```bibtex
@article{Baez1998SpinFoam,
  author        = {Baez, John C.},
  title         = {Spin Foam Models},
  journal       = {Classical and Quantum Gravity},
  volume        = {15},
  number        = {7},
  pages         = {1827--1858},
  year          = {1998},
  doi           = {10.1088/0264-9381/15/7/004},
  eprint        = {gr-qc/9709052},
  archivePrefix = {arXiv},
  url           = {https://doi.org/10.1088/0264-9381/15/7/004}
}
```

### 6.3 `PhysProof/Validation/TagRegistry.lean`

> Claim fresh `PP-XXXX` numbers via `physproof-coord claim-pp --count 2 --reason "Baez 1998 spinfoam boundary and gluing"` (or `--count 4` if also tagging cylinder lifts and seam-continuous state-sum composition separately) before committing. Every tag/ref comment below is verified $\le 24$ characters.

```lean
add_to_phys_tag "PP-XXXX" "Baez spinfoam boundary" PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform
add_to_lit_ref DOI "10.1088/0264-9381/15/7/004" "Baez 1998 Defs 1-4" PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform

add_to_phys_tag "PP-YYYY" "Spinfoam glue source" PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval
add_to_lit_ref DOI "10.1088/0264-9381/15/7/004" "Baez 1998 App B gluing" PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval

-- Optional separate tags for cylinder lifts and the unlabelled state-sum bridge:
add_to_phys_tag "PP-ZZZZ" "Spinfoam cylinder lift" PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval
add_to_lit_ref DOI "10.1088/0264-9381/15/7/004" "Baez 1998 App B cylinder" PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval

add_to_phys_tag "PP-WWWW" "Spinfoam state-sum comp" PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp
add_to_lit_ref DOI "10.1088/0264-9381/15/7/004" "Baez 1998 state-sum glue" PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp
```

### 6.4 `PhysProof/Validation/HeadlineScopeLedger.lean`

> Grade texts verified $\le 60$ chars, `source` verified $\le 200$ chars, `not_verified` verified $\le 160$ chars. Each entry is strictly scoped to what its named Lean theorem proves.

```lean
headline_scope PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform
  (pillar := "gravity-holography")
  (source := "Baez (1998), Spin Foam Models, Class. Quantum Grav. 15:1827-1858, Defs. 1-4 and Remark 3: the collared boundary of a labelled 2-complex is a spin network with a gauge-invariant evaluation.")
  (grade := clauses "finite collared 2-graphs, matrix reps, Stokes collar")
  (axioms := [])
  (not_verified := "PL embeddings in R^n; compact Lie irreps; non-unitary full dual boundary; Baez Appendix B equivalence moves, associativity, and unit laws.")

headline_scope PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval
  (pillar := "gravity-holography")
  (source := "Baez (1998), Spin Foam Models, Class. Quantum Grav. 15:1827-1858, Appendix B: gluing two labelled spin foams along a matching boundary spin network preserves the outer source-boundary evaluation.")
  (grade := clauses "source eval invariance under BoundaryMatch gluing")
  (axioms := [])
  (not_verified := "Target eval (separate glue_target_eval), cylinder lifts, state-sum composition, Baez equivalence moves, gluing associativity, and unit laws.")

-- Optional separate entries if tagging cylinder lifts and state-sum composition individually:
headline_scope PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval
  (pillar := "gravity-holography")
  (source := "Baez (1998), Spin Foam Models, Class. Quantum Grav. 15:1827-1858, Appendix B: lifting a finite spin network to a cylinder spin foam reproduces its evaluation on the source boundary.")
  (grade := clauses "source eval of cylinder lift on finite spin networks")
  (axioms := [])
  (not_verified := "Target eval (separate cylinderSpinFoam_target_eval), PL embeddings, Baez equivalence moves, and left/right cylinder identity laws under gluing.")

headline_scope PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp
  (pillar := "gravity-holography")
  (source := "Baez (1998), Spin Foam Models, Class. Quantum Grav. 15:1827-1858, Sec. 2 & App. B: seam-continuous unlabelled state-sum amplitudes across a matched boundary factor as a sum over seam labellings.")
  (grade := clauses "external unlabelled weights, seam-continuous gluing")
  (axioms := [])
  (not_verified := "Rep-coupled face/vertex amplitudes from faceRep/edgeTensor, canonical corner ordering without Classical.choice, and direct toFoam on glued complexes.")
```

### 6.5 `docs/ATLAS.md` Rows

```markdown
| `PP-XXXX` | `gravity-holography` | `PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform` | `clauses` | **`0`** | Baez (1998, Defs. 1-4, Remark 3): if a finite oriented 2-complex has disjoint collared source and target boundaries, finite-dimensional complex matrix face representations, and non-free edge intertwiners, then each boundary spin network yields a gauge-invariant evaluation. Proved for: finite collared combinatorial 2-graphs with matrix representations and Stokes collar orientation. |
| `PP-YYYY` | `gravity-holography` | `PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval` | `clauses` | **`0`** | Baez (1998, Appendix B): if two labelled spin foams over finite collared 2-complexes carry a full `BoundaryMatch` (spin-network isomorphism matching graph, representations, and intertwiners), then gluing them preserves the outer source-boundary evaluation (target invariance is proved separately in `glue_target_eval`). Proved for: source eval invariance under `BoundaryMatch` gluing. |
| `PP-ZZZZ` | `gravity-holography` | `PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval` | `clauses` | **`0`** | Baez (1998, Appendix B): if a finite spin network carries complex matrix representations and vertex intertwiners, its cylinder spin foam reproduces its evaluation on the source boundary (target boundary proved in `cylinderSpinFoam_target_eval`). Proved for: source eval of cylinder lift on finite spin networks. |
| `PP-WWWW` | `gravity-holography` | `PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp` | `clauses` | **`0`** | Baez (1998, Sec. 2 & App. B): assuming finite label set `L` and externally supplied face and interior-vertex amplitudes, the seam-continuous state-sum amplitude across a `BoundaryMatch` factors as a sum over seam labellings matching `Foam.amplitude_glue`. Proved for: external unlabelled weights and seam-continuous gluing. |
```

### 6.6 Page Texts (`plain_thesis`, `formal_envelope`, `limits` — 1:1 per Module)

- **`SpinfoamBoundary` (`LabelledSpinFoam.boundarySpinNetwork_gaugeTransform` / `CollaredBoundary.inducedBdryTensor_isIntertwiner_iff`):**
  - **`plain_thesis`:**
    > If a finite combinatorial oriented 2-complex has disjoint collared source and target boundaries (each free edge belonging to a unique face side, each boundary vertex carrying a unique directed collar edge exiting source vertices and entering target vertices, and free and collar sides alternating around boundary vertices), carries finite-dimensional complex matrix representations of a group $G$ on its faces, and carries edge tensors on its non-free edges, then each boundary vertex's induced tensor satisfies the spin-network intertwiner law if and only if its collar edge tensor satisfies the two-complex edge intertwiner law. Assuming every non-free edge tensor is an edge intertwiner, both boundaries are spin networks whose spin-network functions are invariant under arbitrary vertex gauge transformations. Assuming additionally that every face representation is unitary, the full oriented boundary (the dual of the source tensored with the target) is a valid spin network whose evaluation equals the complex conjugate of the source evaluation times the target evaluation.
  - **`formal_envelope`:**
    > Assuming a finite combinatorial `OrientedTwoComplex` satisfying `face_boundary_consistent`, a `CollaredBoundary` (disjoint source and target vertices/edges, unique face-side per free edge, unique directed collar edge exiting each source vertex and entering each target vertex, and alternating free/collar sides around boundary vertices), a group `[Group G]`, finite-dimensional complex matrix representations `faceRep` on faces, and non-free edge tensors satisfying `IsEdgeIntertwiner`: `freeEdge_faceIncidenceCount_eq_one` proves every free edge has face incidence count `1`, `boundary_factor_eq` matches boundary and collar representation products (using `faceRep` when face orientation matches the side convention `source` = `.incoming` / `target` = `.outgoing` and `dualRep` when opposed), and `inducedBdryTensor_isIntertwiner_iff` proves the exact biconditional `IsIntertwiner ↔ IsEdgeIntertwiner`. Hence `LabelledSpinFoam.bdryTensor_isIntertwiner` and `LabelledSpinFoam.boundarySpinNetwork_gaugeTransform` hold for arbitrary groups and complex matrix representations; assuming `∀ f g, F.faceRep f g ∈ Matrix.unitaryGroup (Fin (F.faceDim f)) ℂ`, `bdryRep_unitary` and `fullOrientedBoundary_eval` prove `(F.fullOrientedBoundary hU).eval (Sum.elim h₁ h₂) = star (F.sourceBoundary.eval h₁) * F.targetBoundary.eval h₂`, using only `[propext, Classical.choice, Quot.sound]`.
  - **`limits`:**
    > Finite combinatorial 2-graphs only (no piecewise-linear cell embeddings in $\mathbb{R}^n$, no compact Lie topology or irreducibility classification, and no pinched cobordisms where source and target boundaries share a vertex or edge). Target boundary matching uses the Stokes cylinder convention (`target` = `.outgoing`, opposite in sign to Baez Def. 3's $\emptyset \to \Psi$ `incoming` rule). `SpinNetworkData.dual` and `fullOrientedBoundary` require unitary face representations, and `fullOrientedBoundary` is defined as `sourceBoundary.dual.tensor targetBoundary` rather than extracted from a single-sided one-boundary collar. Cylinder lifts and gluing are formalized separately in `SpinfoamBoundaryGluing`.

- **`SpinfoamBoundaryGluing` (`LabelledSpinFoam.glue_source_eval` / `cylinderSpinFoam_source_eval` / `StateSumBridge.seamContinuousAmplitude_comp`):**
  - **`plain_thesis`:**
    > If $\Psi$ is a finite spin network carrying finite-dimensional complex matrix representations of a group $G$ and vertex intertwiners, then its cylinder lift `cylinderSpinFoam Ψ` is a labelled spin foam whose source and target boundaries are isomorphic to $\Psi$ and have the same spin-network evaluations, and (assuming a finite label type $L$) whose unit-weight unlabelled state-sum amplitude agrees with `Foam.amplitude_cylinder` (and equals $1$ on equal boundary labellings and $0$ otherwise when $L$ has decidable equality). If two labelled spin foams $F_1$ and $F_2$ over finite collared 2-complexes with disjoint source and target boundaries carry a full boundary match (matching vertices, edges, incidences, dimensions, complex matrix representations, and boundary vertex intertwiners between the target of $F_1$ and the source of $F_2$), then gluing $F_1$ and $F_2$ yields a labelled spin foam with dualized Kronecker identity intertwiners on all seam edges (without requiring unitarity) whose outer source and target evaluations agree with $F_1$'s source and $F_2$'s target. Assuming a finite label type $L$ and externally supplied face and interior-vertex amplitudes, the seam-continuous state-sum amplitude equals `Foam.amplitude_glue` and factors as a sum over intermediate seam labellings.
  - **`formal_envelope`:**
    > Assuming `[Group G]` and a finite `SpinNetworkData G`, `cylinderSpinFoam_source_iso` and `cylinderSpinFoam_target_iso` construct `SpinNetworkIso`s to the source and target boundaries, yielding `cylinderSpinFoam_source_eval`, `cylinderSpinFoam_target_eval`, and (assuming `[Fintype L]`, plus `[DecidableEq L]` for `cylinder_toUnitFoam_amplitude_eq_ite`) `StateSumBridge.cylinder_toUnitFoam_amplitude` matching `Foam.amplitude_cylinder`. Assuming two `LabelledSpinFoam G`s and a `BoundaryMatch F₁ F₂` (equivalent to `SpinNetworkIso F₁.targetBoundary F₂.sourceBoundary` via `ofIso`/`toIso`, with `BoundaryMatch.eval_eq`), `LabelledSpinFoam.glue` builds a `LabelledSpinFoam G` proving `IsEdgeIntertwiner` on all four seam-orientation combinations without unitarity, proves `LabelledSpinFoam.glue_source_eval` and `LabelledSpinFoam.glue_target_eval`, and (assuming `[Fintype L]` and externally supplied `faceAmp₁`/`vertexAmp₁`/`faceAmp₂`/`vertexAmp₂`) proves `StateSumBridge.seamContinuousAmplitude_eq_foam_glue` and `StateSumBridge.seamContinuousAmplitude_comp`, using only `[propext, Classical.choice, Quot.sound]`.
  - **`limits`:**
    > Does not formalize Baez Appendix B's spin-foam equivalence relation (affine, subdivision, or orientation-reversal moves), gluing associativity, or left/right cylinder unit laws on `LabelledSpinFoam` (gluing retains disjoint face sums `F₁.Face ⊕ F₂.Face` and separate seam collar edges meeting at interior seam vertices). `StateSumBridge.toFoam` uses externally supplied unlabelled face and vertex weights uncoupled from `faceRep`/`edgeTensor`, relies on `Classical.choice` (`Fintype.equivFin`) for corner ordering, and `seamContinuousAmplitude` imposes seam face-label equality with trivial seam-vertex weights (`1`) rather than evaluating `toFoam` directly on `F₁.glue φ`.

- **`SpinfoamBoundaryExamples` (`Examples.thetaMixedGluedFoam_source_eval_one` / `Examples.badTheta_breaks_gaugeInvariance`):**
  - **`plain_thesis`:**
    > Provides concrete finite spin-network and spin-foam witnesses showing non-vacuity of boundary extraction, dualization, cylinder lifts, and gluing, together with a negative control showing necessity of the intertwiner condition. If $G$ is any group and $\sigma$ is an $n$-dimensional complex matrix representation of $G$, the single-loop spin network evaluates to the trace of $\sigma$, lifts to a cylinder foam whose unit state-sum amplitude (assuming finite label set $L$ with decidable equality) is $1$ on equal boundary labels and $0$ otherwise, and glues to itself preserving both outer trace evaluations. Over the non-abelian group $\mathrm{SU}(2)$ with unitary spin-$\frac{1}{2}$ and Pauli spin-$1$ complex matrix representations, the trivalent theta spin network evaluates to $3$ at identity holonomy and $1$ on a nontrivial diagonal holonomy, lifts to a cylinder foam with full oriented boundary evaluation $9$ and gauge-invariant nontrivial evaluation $1$, glues to a $6$-face foam preserving boundary evaluations, admits an orientation-flipped face foam and mixed-orientation gluing exercising both `(incoming, incoming)` and `(outgoing, incoming)` seam branches, and admits a non-intertwiner collar tensor that violates both the edge and induced-boundary intertwiner conditions and breaks gauge invariance ($-i/2 \neq i/2$).
  - **`formal_envelope`:**
    > Assuming `[Group G]` and `σ : G →* Matrix (Fin n) (Fin n) ℂ`, proves `loopSpinNetwork_eval`, `loopCylinderFoam_source_eval`, `loopCylinderFoam_target_eval`, `loopGluedFoam_source_eval`, `loopGluedFoam_target_eval`, and (assuming `[Fintype L] [DecidableEq L]`) `loopCylinderFoam_unit_amplitude`. Over `SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ`, proves `su2_nonabelian`, `su2FundRep_unitary`, `su2AdjRep_unitary`, `thetaSpinNetwork_eval_one = 3`, `thetaSpinNetwork_eval_diag = 1`, `thetaCylinderFoam_source_eval_one`, `thetaCylinderFoam_source_eval_diag_gaugeTransform` (assuming `∀ e : Fin 3, h ⟨Sum.inl (Sum.inl e), trivial⟩ = thetaDiagHolonomy e`), `thetaCylinderFoam_target_eval_one`, `thetaCylinderFoam_full_eval_one = 9`, `thetaGluedFoam_face_count = 6`, `thetaGluedFoam_source_eval_one`/`target_eval_one`, `thetaFlippedFaceFoam_source_flipped`/`target_flipped`/`source_eval_one`/`target_eval_one`, `thetaMixedGluedFoam_source_eval_one`/`target_eval_one`/`seam0_same_orient`/`seam1_opp_orient`, and negative controls `badThetaBdryTensor_not_isIntertwiner`, `badThetaEdgeTensor_not_isEdgeIntertwiner`, `badThetaEdgeTensor_inducedBdry_not_isIntertwiner`, `badTheta_eval_holonomy`, `badTheta_eval_gaugeTransform`, and `badTheta_breaks_gaugeInvariance`, using only `[propext, Classical.choice, Quot.sound]`.
  - **`limits`:**
    > Concrete finite witnesses only (single-loop and two-vertex trivalent $\mathrm{SU}(2)$ theta graphs). `su2FundRep` and `su2AdjRep` are proved unitary in `Matrix.unitaryGroup`, not formally proved irreducible. Does not establish general compact-Lie representation classification (Peter–Weyl or Clebsch–Gordan completeness) or $4$-valent / EPRL spin-foam vertex amplitudes.

### 6.7 Journal Entry JSON Template (`physproof-live/chronicle/milestones.json`)

> Integrator: replace `commits`, `worker_rev`, `metrics`, `deltas`, and populate `pp_tags` with the claimed `PP-XXXX` numbers on landing. This draft passes `chronicle_build.validate_chronicle_source` verbatim when prepended to `milestones.json`.

```json
{
  "id": "spinfoam-boundary-baez-1998",
  "short_label": "Boundary of a spin foam",
  "date_utc": "2026-12-26T20:45:00Z",
  "title": "The collared boundary of a labelled spin foam is a gauge-invariant spin network",
  "summary": "If a finite oriented two-dimensional complex has disjoint collared source and target ends, finite-dimensional complex matrix representations on its faces, and intertwiner tensors on its non-free edges, then both ends are spin networks whose edge representations and vertex intertwiners are derived from the two-complex rather than stored on the side. Each boundary vertex tensor satisfies the spin-network intertwiner law if and only if its collar edge tensor satisfies the two-complex edge intertwiner law, so every boundary defines a gauge-invariant spin network function; if all face representations are unitary, the combined boundary evaluates to the conjugate of the source times the target. Every spin network also lifts to a cylinder spin foam with isomorphic ends, and gluing two labelled spin foams along an isomorphic boundary spin network yields a labelled spin foam with dualized identity intertwiners on the seam that preserves the outer ends and bridges to state-sum composition under externally supplied amplitudes. Concrete witnesses include loop cylinders and non-abelian SU(2) trivalent theta foams (including an orientation-flipped face and mixed-orientation gluing), plus a non-intertwiner collar tensor that breaks gauge invariance. This formalization covers finite combinatorial two-complexes with Stokes collar orientations; it does not include piecewise-linear embeddings in Euclidean space, compact Lie irreducibility, representation-coupled state-sum vertex weights, or Baez's spin-foam equivalence moves, associativity, and cylinder unit laws. Two independent adversarial reviews caught missing intertwiner matching in the first gluing interface and global simp/sizeOf_spec ratchet impact, both fixed and re-verified before landing.",
  "commits": {
    "physproof": "10d6960357e98d1a2a8ee56b8d7e2d1e83d80f65",
    "physproof_system": "c6d328975abadedabcbec203c563f55ad07be1d2",
    "physproof_live": "990107ae387d6f61ee97d7ab8094073b163454ae"
  },
  "toolchain": "leanprover/lean4:v4.37.0",
  "worker_rev": "0.19.81",
  "audit_verdict": {
    "status": "PASS",
    "lean_audit": "All three new modules build cleanly on stock Lean v4.37.0 with 0 errors across 465 declarations (+ 888 auto-generated) under all 11 root linters (including partialDomainJunk), 0 global simp or Mathlib instance ratchet additions, and 0 file-level hygiene violations. Two independent Gemini Neon (XHigh) adversarial audits checked all definitions and proofs against Baez (1998) gr-qc/9709052 and root gates; all actionable findings (BoundaryMatch intertwiner matching, global simp/sizeOf_spec removal, nontrivial SU(2) and seam-orientation witnesses, header scoping, and assert_no_sorry completeness) were fixed and re-verified before handover.",
    "escape_hatches": 0,
    "print_axioms": "All 52 checked headline theorems depend strictly on [propext, Classical.choice, Quot.sound] with 0 sorryAx, 0 Lean.ofReduceBool, and 0 project axioms."
  },
  "metrics": {
    "dual_b3_e3": 2,
    "b3_edges": 19,
    "e3_modules": 33,
    "e3_witnesses": 659,
    "whole_headlines": 142,
    "deep_dossiers": 1919,
    "live_axioms": 58,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 4,
    "val_404_dois": 0,
    "wasm_proofs": 146
  },
  "deltas": {
    "dual_b3_e3": 0,
    "b3_edges": 0,
    "e3_modules": 0,
    "e3_witnesses": 0,
    "whole_headlines": 0,
    "deep_dossiers": 3,
    "live_axioms": -1,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 0,
    "val_404_dois": 0,
    "wasm_proofs": 0
  },
  "touched_modules": {
    "added": [
      "PhysProof.Foundations.Pregeometry.SpinfoamBoundary",
      "PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples",
      "PhysProof.Foundations.Pregeometry.SpinfoamBoundaryGluing"
    ],
    "b3_promoted": [],
    "e3_promoted": [],
    "dual_b3_e3": [],
    "refactored_or_repaired": [
      "PhysProof.Foundations.Pregeometry.SpinfoamModel"
    ],
    "root_gates": [
      "PhysProof.Validation.RootGates"
    ]
  },
  "pp_tags": [],
  "rtl_blocks": [],
  "eb_migrations": [],
  "adversarial_audit_catches": [
    {
      "id": "SFB-AUDIT-01",
      "title": "BoundaryMatch initially omitted vertex intertwiner matching",
      "module": "PhysProof.Foundations.Pregeometry.SpinfoamBoundaryGluing",
      "severity": "high",
      "caught_before_merge": true,
      "rejected_shortcut": "Matching only the boundary graph and edge representations between glued spin foams, which allowed gluing across incompatible intermediate vertex intertwiners.",
      "kernel_fix": "Added SpinNetworkIso.symm and SpinNetworkIso.trans in SpinfoamBoundary.lean and required map_intertwiner in BoundaryMatch (with BoundaryMatch.toIso and BoundaryMatch.eval_eq), updating all example gluings."
    },
    {
      "id": "SFB-AUDIT-02",
      "title": "Global simp attributes and sizeOf_spec lemmas exceeded root simp ratchet",
      "module": "PhysProof.Foundations.Pregeometry.SpinfoamBoundary",
      "severity": "high",
      "caught_before_merge": true,
      "rejected_shortcut": "Marking dualRep and Orient.flip_flip lemmas with global @[simp] and leaving auto-generated sizeOf_spec simp lemmas on Orient and BdrySide.",
      "kernel_fix": "Removed @[simp] from all 4 lemmas (passing dualRep_apply and dualRep_inv_apply explicitly in boundary_factor_eq) and added set_option genSizeOfSpec false before Orient and BdrySide, giving 0 global simp and 0 Mathlib instance additions."
    },
    {
      "id": "SFB-AUDIT-03",
      "title": "SU(2) theta positive witnesses only tested trivial holonomy and omitted explicit seam-orientation theorems",
      "module": "PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples",
      "severity": "medium",
      "caught_before_merge": true,
      "rejected_shortcut": "Checking the SU(2) theta spin network only at identity holonomy without witnessing nontrivial holonomy evaluation or mixed-orientation seam branches explicitly.",
      "kernel_fix": "Added thetaSpinNetwork_eval_diag (= 1 != 3) with arbitrary gauge-transform invariance and explicit theorems witnessing (incoming, incoming) and (outgoing, incoming) seam orientations."
    }
  ],
  "links": [],
  "feed": {
    "tag": "PHYSICS",
    "title": "The boundary of a labelled spin foam is a spin network.",
    "text": "If a finite two-dimensional foam has collared ends, symmetry labels on faces, and matching rules on edges, its ends form gauge-invariant spin networks that glue cleanly. This covers finite combinatorial foams, not space embeddings or equivalence moves."
  }
}
```
