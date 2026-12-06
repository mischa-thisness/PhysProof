/- @dashboard
id: gut_anomaly
label: Anomaly Cancellation
phase: 8
difficulty: hard
blocks: grand_unification
blockedBy: gut_georgi_glashow, representations, sm_gauge_group
desc: Gauge anomaly cancellation for GUT representations — the group-theoretic miracle that makes SU(5) consistent
relevance: A chiral gauge theory is consistent ONLY if gauge anomalies cancel. For SU(5), the representation 5̄ ⊕ 10 is anomaly-free — this is a deep group-theoretic fact that constitutes strong evidence for unification. Anomaly cancellation is a NECESSARY condition for any GUT to be a valid quantum field theory. Mathematically, it's the vanishing of the totally symmetric cubic invariant d_{abc} = Tr(Tᵃ{Tᵇ,Tᶜ}) for the fermion representation.
diffRationale: Hard. Requires computing the cubic Casimir (Dynkin index A(R)) for the 5̄ and 10 representations of SU(5) and showing they cancel: A(5̄) + A(10) = 0. Also need gravitational anomaly: sum of charges = 0. The computation is concrete but involves careful bookkeeping of representation theory invariants.
ref: Georgi & Glashow (1974); Bilal, Lectures on Anomalies (2008)
url: https://arxiv.org/abs/0802.0634
links:
  - Gauge anomaly (Wikipedia) | https://en.wikipedia.org/wiki/Gauge_anomaly | wiki
  - Anomaly cancellation (Wikipedia) | https://en.wikipedia.org/wiki/Anomaly_cancellation | wiki
  - Bilal, Lectures on Anomalies | https://arxiv.org/abs/0802.0634 | paper
  - Tong, Gauge Theory lecture notes | https://www.damtp.cam.ac.uk/user/tong/gaugetheory.html | paper
  - Adler-Bell-Jackiw anomaly (Wikipedia) | https://en.wikipedia.org/wiki/Chiral_anomaly | wiki
---
# Anomaly Cancellation in Grand Unified Theories

A chiral gauge theory has gauge anomalies from triangle diagrams
(three gauge boson vertices with a fermion loop). If these anomalies
don't cancel, the theory is mathematically inconsistent — gauge
invariance is destroyed at the quantum level.

## The anomaly cancellation condition

For a gauge group G with left-handed Weyl fermions in representations
R₁, R₂, ..., the cubic anomaly is:

    A = Σᵢ d(Rᵢ) · Tr_Rᵢ(Tᵃ{Tᵇ,Tᶜ})

where d(Rᵢ) is the dimension and {,} is the anticommutator. The theory
is consistent if and only if A = 0 for all generator triples (a,b,c).

For SU(N) with N ≥ 3, the cubic anomaly is characterized by a single
number A(R) = Tr_R(T^a {T^b, T^c}) / d_{abc}, the anomaly coefficient.

## The SU(5) miracle

For the Georgi-Glashow fermion content 5̄ ⊕ 10:
- A(5̄) = -1 (anti-fundamental has opposite anomaly to fundamental)
- A(10) = +1 (antisymmetric tensor)
- Total: A(5̄) + A(10) = 0 ✓

This cancellation is AUTOMATIC once the SM fermions are assigned to
SU(5) representations — it's a consequence of the group theory, not
a tuning. In the SM, anomaly cancellation requires a mysterious
relation between quark and lepton hypercharges. In SU(5), this
mystery is resolved: the cancellation follows from group theory.

## Gravitational anomaly

The mixed gravitational-gauge anomaly (triangle diagram with two
gravitons and one gauge boson) constrains only the abelian factors:
for each U(1) the multiplicity-weighted sum of charges over all
left-handed Weyl fermions must vanish,

    Tr(Y) = Σᵢ dim(Rᵢ) · Yᵢ = 0.

For non-abelian factors the condition holds automatically because
Tr(Tᵃ) = 0 for every generator. For one SM generation (equivalently
the 5̄ ⊕ 10 of SU(5)) the hypercharge trace vanishes — proved below
in `gravitational_anomaly_cancels'`.

## Main definitions

* `AnomalyCoefficient` — the cubic anomaly number A(R)
* `anomaly_cancels_su5` — A(5̄) + A(10) = 0
* `gravitational_anomaly_cancels` — Tr(Y) = 0 for SM hypercharges
* `Spin10SpinorAnomalyFreeHolds` — actual sixteen-dimensional irreducible chiral
  Spin(10) representations with vanishing cubic trace on the standard real so(10)

## References

* Adler (1969), Bell & Jackiw (1969) — discovery of chiral anomaly
* Georgi & Glashow (1974) — anomaly cancellation in SU(5)
* Bilal, *Lectures on Anomalies*, arXiv:0802.0634
-/

/- NARRATIVE
Gauge anomaly cancellation is the quantum consistency condition for chiral gauge
theories: if the cubic anomaly coefficient A = sum_i Tr_Ri(T^a {T^b, T^c}) does
not vanish, gauge invariance is destroyed at the quantum level and the theory is
mathematically inconsistent. For the Georgi-Glashow SU(5) model, the fermion
content 5-bar + 10 is anomaly-free: A(5-bar) = -1 and A(10) = +1 cancel exactly.
This cancellation is automatic once SM fermions are assigned to SU(5) multiplets
-- it is a group-theoretic consequence, not a tuning. In the Standard Model, the
analogous cancellation requires a mysterious relation between quark and lepton
hypercharges; SU(5) explains this mystery. Built atop the ported arXiv:2205.03428
unitary Lie algebra representation library, this file proves the universal antisymmetric
cubic trace formula cubicTrace_suAntisymRep (Tr_{Lambda^2}(X{Y,Z}) = (N - 4) Tr_N(X{Y,Z}))
and upgrades both anomaly_cancels_su5 (PP-0009) and gravitational_anomaly_cancels (PP-0010)
to genuine SU(5) 5-bar + 10 representation-theoretic cancellation theorems (with explicit
non-degeneracy witnesses on su(5) and the SM hypercharge generator su5HyperchargeGen).
For Spin(10), actual Clifford chiral representations
have proved dimension sixteen, group irreducibility and vanishing cubic trace for
the genuine standard real so(10) Lie action. The former opaque target is explicitly
refined to this algebraic statement; its old placeholder name is now a proved theorem.
-/

/- PLAIN
Think of each kind of particle as an entry in a ledger, where a deep rule of symmetry fixes how much each entry is worth; the theory is only allowed to exist if all the entries add up to exactly zero. This file checks that the books balance for grand unification: the two bundles of particles in the SU(5) scheme weigh -1 and +1, so the scale sits perfectly level and they cancel, and a separate column of electric-charge-like numbers also sums to zero — what physicists call **anomaly cancellation**. For the single-bundle Spin(10) scheme, the actual sixteen-dimensional chiral representations are constructed and their cubic traces are proved to vanish.
confidence: 70
breaks: the balance image makes the -1 and +1 look like freely chosen weights, but they are fixed group-theory invariants (cubic Casimirs) recorded from the literature — the Spin(10) result concerns the specific algebraic cubic anomaly, not every possible obstruction to a quantum theory
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <line x1="40" y1="24" x2="40" y2="55" stroke="var(--text2)"/>
  <line x1="33" y1="55" x2="47" y2="55" stroke="var(--text2)"/>
  <line x1="15" y1="24" x2="65" y2="24" stroke="var(--green)" stroke-width="2.4"/>
  <circle cx="40" cy="24" r="2.2" fill="var(--green)" stroke="var(--green)"/>
  <line x1="15" y1="24" x2="15" y2="37" stroke="var(--text2)"/>
  <path d="M 9 37 Q 15 45 21 37" stroke="var(--text2)"/>
  <line x1="12" y1="33" x2="18" y2="33" stroke="var(--text2)"/>
  <line x1="65" y1="24" x2="65" y2="37" stroke="var(--text2)"/>
  <path d="M 59 37 Q 65 45 71 37" stroke="var(--text2)"/>
  <line x1="65" y1="30" x2="65" y2="36" stroke="var(--text2)"/>
  <line x1="62" y1="33" x2="68" y2="33" stroke="var(--text2)"/>
  <rect x="29" y="62" width="22" height="13" rx="2" stroke="var(--amber)" stroke-dasharray="3 3"/>
  <circle cx="40" cy="68.5" r="2.4" stroke="var(--amber)"/>
</svg>
-/

/- REFERENCES
PAPER: Adler, "Axial-Vector Vertex in Spinor Electrodynamics", Phys. Rev. 177 (1969) 2426
  url: https://doi.org/10.1103/PhysRev.177.2426
  doi: 10.1103/PhysRev.177.2426
  cited_by: 4500
  "Discovery of the axial anomaly in perturbative QED"

PAPER: Bilal, "Lectures on Anomalies", arXiv:0802.0634
  url: https://arxiv.org/abs/0802.0634
  arxiv: 0802.0634
  cited_by: 320
  "Modern pedagogical review of gauge and gravitational anomalies"

PAPER: Georgi & Glashow, "Unity of All Elementary-Particle Forces", PRL 32 (1974) 438
  url: https://doi.org/10.1103/PhysRevLett.32.438
  doi: 10.1103/PhysRevLett.32.438
  cited_by: 3800
  "Original SU(5) GUT paper establishing anomaly cancellation"
-/

import Mathlib.Tactic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Instances.Matrix
import PhysProof.Physics.GUT.StandardModelGroup
import PhysProof.Physics.GUT.GeorgiGlashow
import PhysProof.Algebra.LieGroup.Representations
import PhysProof.Algebra.LieGroup.EuclideanSpin10LieAction
import PhysProof.ThirdParty.DeepMind.GUTAnomaly.ConcreteReps
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry

noncomputable section

namespace PhysProof

/-!
### Anomaly coefficients

The anomaly coefficient A(R) for a representation R of SU(N) is defined
by the trace of the totally symmetric cubic invariant:

    Tr_R(T^a {T^b, T^c}) = A(R) · d^{abc}

where d^{abc} is the totally symmetric structure constant of the Lie
algebra. For SU(N), A(R) is uniquely determined by the representation.
-/

/-- The anomaly coefficient A(R) of a representation R.

    This is defined as the ratio of the cubic Casimir of R to the
    cubic Casimir of the fundamental representation:
    A(R) = Tr_R(T^a{T^b,T^c}) / Tr_fund(T^a{T^b,T^c})

    Standard values for SU(N):
    - A(fundamental) = 1 (by normalization)
    - A(anti-fundamental) = -1
    - A(adjoint) = 0 (self-conjugate, so the cubic anomaly vanishes)
    - A(antisymmetric ∧²) = N - 4
    - A(symmetric S²) = N + 4

    Reference: Bilal, §4.1 -/
structure AnomalyCoefficient where
  /-- The cubic anomaly coefficient -/
  value : ℤ

/-- Anomaly coefficient of the fundamental representation of SU(N). -/
def anomaly_fundamental : AnomalyCoefficient := ⟨1⟩

/-- Anomaly coefficient of the anti-fundamental representation of SU(N).

    A(N̄) = -A(N) = -1. The sign flip is because charge conjugation
    reverses the orientation of the fermion loop in the triangle diagram. -/
def anomaly_antifundamental : AnomalyCoefficient := ⟨-1⟩

/-- Anomaly coefficient of the antisymmetric representation ∧²(ℂᴺ) of SU(N).

    A(∧²) = N - 4. For SU(5): A(∧²ℂ⁵) = A(10) = 5 - 4 = 1.

    Reference: Bilal, Table 1 -/
def anomaly_antisymmetric (N : ℕ) : AnomalyCoefficient := ⟨(N : ℤ) - 4⟩

/-- Anomaly coefficient of the adjoint representation of SU(N).

    A(adj) = 0. The adjoint is a real (self-conjugate) representation,
    and any self-conjugate representation has vanishing cubic anomaly:
    charge conjugation gives A(R̄) = -A(R), and adj ≅ adj̄ forces
    A(adj) = -A(adj) = 0.

    (Corrected in the s647 audit: the previous value 2N was the
    normalization-dependent Dynkin index of the adjoint, not its anomaly
    coefficient, and the "Bilal, Table 1" citation belonged to that index.)

    Reference: Bilal, §4.1 (anomaly-free real representations) -/
def anomaly_adjoint (_N : ℕ) : AnomalyCoefficient := ⟨0⟩

/-!
### Genuine representation-theoretic `SU(5)` anomaly cancellation (`5̄ ⊕ 10`)

Using the ported unitary representations `suFundRep`, `suAntiFundRep`, and `suAntisymRep`
of `𝔰𝔲(N)` from `PhysProof.ThirdParty.DeepMind.GUTAnomaly`, we derive the universal
exterior-square trace and cubic anomaly identities directly from the matrices acting on
`ℂ^N` and `Λ²(ℂ^N)`:
- `Tr_{Λ²}(A) = (N - 1) Tr(A)`
- `cubicTrace (suAntisymRep N) X Y Z = (N - 4) · cubicTrace (suFundRep N) X Y Z`

Specializing to `N = 5` gives exact cancellation `A(5̄) + A(10) = (-1) + (5 - 4) = 0` on every
triple of `𝔰𝔲(5)` generators together with an explicit non-degeneracy witness, and evaluates
the Standard Model hypercharge generator `Y ∈ 𝔰𝔲(5)` on `5̄ ⊕ 10` for mixed gauge-gravitational
and `U(1)_Y³` anomaly cancellation.
-/

section SU5GenuineRepresentations

open Matrix Papers.arxiv_2205_03428 LieAlgebra.Unitary
open scoped Matrix BigOperators Kronecker

private def antisymMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (AntisymIdx N) (AntisymIdx N) ℂ :=
  Matrix.of fun a b =>
    (if a.1.1 = b.1.1 then A a.1.2 b.1.2 else 0) +
    (if a.1.2 = b.1.2 then A a.1.1 b.1.1 else 0) -
    (if a.1.1 = b.1.2 then A a.1.2 b.1.1 else 0) -
    (if a.1.2 = b.1.1 then A a.1.1 b.1.2 else 0)

private lemma coe_suAntisymRep_eq_antisymMat (N : ℕ) (X : su (Fin N)) :
    (suAntisymRep N X : Matrix (AntisymIdx N) (AntisymIdx N) ℂ) =
      antisymMat (X : Matrix (Fin N) (Fin N) ℂ) := rfl

private def tensorDer {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A + A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)

private def swapMat (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

private def antisymEmbed (N : ℕ) : Matrix (Fin N × Fin N) (AntisymIdx N) ℂ :=
  Matrix.of fun p a => (if p = a.1 then 1 else 0) - (if p.swap = a.1 then 1 else 0)

private def antisymProj (N : ℕ) : Matrix (AntisymIdx N) (Fin N × Fin N) ℂ :=
  Matrix.of fun a p =>
    (1 / 2 : ℂ) * ((if a.1 = p then 1 else 0) - (if a.1 = p.swap then 1 else 0))

private lemma antisymIdx_ne_swap {N : ℕ} (a b : AntisymIdx N) : a.1 ≠ b.1.swap := by
  intro h
  have h1 : a.1.1 = b.1.2 := congrArg Prod.fst h
  have h2 : a.1.2 = b.1.1 := congrArg Prod.snd h
  exact lt_asymm a.2 (h1 ▸ h2 ▸ b.2)

private lemma antisymProj_mul_antisymEmbed (N : ℕ) :
    antisymProj N * antisymEmbed N = 1 := by
  ext a b
  simp only [Matrix.mul_apply, antisymProj, antisymEmbed, Matrix.of_apply, Matrix.one_apply]
  have hmul : ∀ p : Fin N × Fin N,
      (1 / 2 : ℂ) * ((if a.1 = p then (1 : ℂ) else 0) - (if a.1 = p.swap then 1 else 0)) *
        ((if p = b.1 then 1 else 0) - (if p.swap = b.1 then 1 else 0)) =
      (1 / 2 : ℂ) *
        ((if a.1 = p then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0) -
         (if a.1 = p then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0) -
         (if a.1 = p.swap then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0) +
         (if a.1 = p.swap then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0)) := by
    intro p; ring
  simp_rw [hmul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ p : Fin N × Fin N,
      (if a.1 = p then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0)) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a.1]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hab, hne]
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ p : Fin N × Fin N,
      (if a.1 = p then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0)) = 0 := by
    rw [Finset.sum_eq_single a.1]
    · have hne : a.1.swap ≠ b.1 := fun h => antisymIdx_ne_swap b a h.symm
      simp [hne]
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ p : Fin N × Fin N,
      (if a.1 = p.swap then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0)) = 0 := by
    rw [Finset.sum_eq_single b.1]
    · simp [antisymIdx_ne_swap a b]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ p : Fin N × Fin N,
      (if a.1 = p.swap then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0)) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a.1.swap]
    · simp only [Prod.swap_swap, ↓reduceIte, one_mul]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hab, hne]
    · intro p _ hp
      have hne : a.1 ≠ p.swap := fun h => hp (by rw [h, Prod.swap_swap])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, h3, h4]
  split_ifs <;> ring

private lemma antisymEmbed_mul_antisymProj (N : ℕ) :
    antisymEmbed N * antisymProj N = (1 / 2 : ℂ) • (1 - swapMat N) := by
  ext p q
  simp only [Matrix.mul_apply, antisymEmbed, antisymProj, swapMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · let a₀ : AntisymIdx N := ⟨p, hlt⟩
    rw [Finset.sum_eq_single a₀]
    · have hswap : p.swap ≠ p := fun h => hlt.ne (congrArg Prod.fst h).symm
      simp [a₀, hswap]
    · intro a _ ha
      have hne1 : p ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      have hne2 : p.swap ≠ a.1 := fun h => lt_asymm hlt (by
        have h1 : p.2 = a.1.1 := congrArg Prod.fst h
        have h2 : p.1 = a.1.2 := congrArg Prod.snd h
        exact h1 ▸ h2 ▸ a.2)
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hps : p.swap = p := Prod.ext heq.symm heq
    have h0 : (∑ a : AntisymIdx N,
        ((if p = a.1 then (1 : ℂ) else 0) - (if p.swap = a.1 then 1 else 0)) *
        ((1 / 2 : ℂ) * ((if a.1 = q then 1 else 0) - (if a.1 = q.swap then 1 else 0)))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hps, sub_self, zero_mul]
    rw [h0]
    have hiff : p = q ↔ p = q.swap := by
      constructor
      · intro h; rw [← hps, h]
      · intro h; rw [← Prod.swap_swap q, ← h, hps]
    by_cases hpq : p = q
    · rw [if_pos hpq, if_pos (hiff.mp hpq)]; ring
    · rw [if_neg hpq, if_neg (mt hiff.mpr hpq)]; ring
  · let a₀ : AntisymIdx N := ⟨p.swap, hgt⟩
    rw [Finset.sum_eq_single a₀]
    · have hne1 : p ≠ p.swap := fun h => hgt.ne (congrArg Prod.fst h).symm
      have heq1 : (p.swap = q) ↔ (p = q.swap) :=
        ⟨fun h => by rw [← Prod.swap_swap p, h], fun h => by rw [h, Prod.swap_swap]⟩
      have heq2 : (p.swap = q.swap) ↔ (p = q) := Prod.swap_injective.eq_iff
      dsimp only [a₀]
      rw [if_neg hne1, if_pos (rfl : p.swap = p.swap)]
      by_cases h1 : p = q <;> by_cases h2 : p = q.swap
      · rw [if_pos (heq1.mpr h2), if_pos (heq2.mpr h1), if_pos h1, if_pos h2]; ring
      · rw [if_neg (mt heq1.mp h2), if_pos (heq2.mpr h1), if_pos h1, if_neg h2]; ring
      · rw [if_pos (heq1.mpr h2), if_neg (mt heq2.mp h1), if_neg h1, if_pos h2]; ring
      · rw [if_neg (mt heq1.mp h2), if_neg (mt heq2.mp h1), if_neg h1, if_neg h2]; ring
    · intro a _ ha
      have hne1 : p ≠ a.1 := fun h => lt_asymm hgt (h ▸ a.2)
      have hne2 : p.swap ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      rw [if_neg hne1, if_neg hne2, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma tensorDer_mul_antisymEmbed {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    tensorDer A * antisymEmbed N = antisymEmbed N * antisymMat A := by
  ext ⟨i₁, i₂⟩ b
  simp only [Matrix.mul_apply, antisymEmbed, Matrix.of_apply]
  have hlhs : (∑ p : Fin N × Fin N,
      tensorDer A (i₁, i₂) p *
        ((if p = b.1 then (1 : ℂ) else 0) - (if p.swap = b.1 then 1 else 0))) =
      tensorDer A (i₁, i₂) b.1 - tensorDer A (i₁, i₂) b.1.swap := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single b.1]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single b.1.swap]
      · simp
      · intro p _ hp
        have hne : p.swap ≠ b.1 := fun h => hp (by rw [← Prod.swap_swap p, h])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  have htd : ∀ j₁ j₂ : Fin N,
      tensorDer A (i₁, i₂) (j₁, j₂) =
        (if i₁ = j₁ then A i₂ j₂ else 0) + (if i₂ = j₂ then A i₁ j₁ else 0) := by
    intro j₁ j₂
    simp only [tensorDer, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> ring
  have hlhs2 : tensorDer A (i₁, i₂) b.1 - tensorDer A (i₁, i₂) b.1.swap =
      (if i₁ = b.1.1 then A i₂ b.1.2 else 0) +
      (if i₂ = b.1.2 then A i₁ b.1.1 else 0) -
      (if i₁ = b.1.2 then A i₂ b.1.1 else 0) -
      (if i₂ = b.1.1 then A i₁ b.1.2 else 0) := by
    have h1 := htd b.1.1 b.1.2
    have h2 := htd b.1.2 b.1.1
    change tensorDer A (i₁, i₂) (b.1.1, b.1.2) - tensorDer A (i₁, i₂) (b.1.2, b.1.1) = _
    rw [h1, h2]
    ring
  rw [hlhs2]
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · let a₀ : AntisymIdx N := ⟨(i₁, i₂), hlt⟩
    rw [Finset.sum_eq_single a₀]
    · have hswap : (i₁, i₂).swap ≠ (i₁, i₂) := fun h => hlt.ne (congrArg Prod.fst h).symm
      dsimp only [a₀]
      rw [if_pos (rfl : (i₁, i₂) = (i₁, i₂)), if_neg hswap]
      simp only [sub_zero, one_mul, antisymMat, Matrix.of_apply]
    · intro a _ ha
      have hne1 : (i₁, i₂) ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      have hne2 : (i₁, i₂).swap ≠ a.1 := fun h => lt_asymm hlt (by
        have h1 : i₂ = a.1.1 := congrArg Prod.fst h
        have h2 : i₁ = a.1.2 := congrArg Prod.snd h
        exact h1 ▸ h2 ▸ a.2)
      rw [if_neg hne1, if_neg hne2, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hrhs : (∑ a : AntisymIdx N,
        ((if (i₁, i₁) = a.1 then (1 : ℂ) else 0) - (if (i₁, i₁).swap = a.1 then 1 else 0)) *
          antisymMat A a b) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp
    rw [hrhs]
    ring
  · let a₀ : AntisymIdx N := ⟨(i₂, i₁), hgt⟩
    rw [Finset.sum_eq_single a₀]
    · have hne1 : (i₁, i₂) ≠ (i₂, i₁) := fun h => hgt.ne (congrArg Prod.fst h).symm
      dsimp only [a₀]
      rw [if_neg hne1, Prod.swap_prod_mk, if_pos (rfl : (i₂, i₁) = (i₂, i₁))]
      simp only [zero_sub, neg_mul, one_mul, antisymMat, Matrix.of_apply]
      ring
    · intro a _ ha
      have hne1 : (i₁, i₂) ≠ a.1 := fun h => lt_asymm hgt (by
        have h1 : i₁ = a.1.1 := congrArg Prod.fst h
        have h2 : i₂ = a.1.2 := congrArg Prod.snd h
        exact h1 ▸ h2 ▸ a.2)
      have hne2 : (i₁, i₂).swap ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      rw [if_neg hne1, if_neg hne2, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma antisymMat_eq_conj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    antisymMat A = antisymProj N * tensorDer A * antisymEmbed N := by
  rw [Matrix.mul_assoc, tensorDer_mul_antisymEmbed, ← Matrix.mul_assoc,
    antisymProj_mul_antisymEmbed, Matrix.one_mul]

private lemma antisymMat_mul_three_eq_conj {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    antisymMat A * antisymMat B * antisymMat C =
      antisymProj N * (tensorDer A * tensorDer B * tensorDer C) * antisymEmbed N := by
  calc antisymMat A * antisymMat B * antisymMat C
      = (antisymProj N * antisymEmbed N) * (antisymMat A * antisymMat B * antisymMat C) := by
          rw [antisymProj_mul_antisymEmbed, Matrix.one_mul]
    _ = antisymProj N * (antisymEmbed N * antisymMat A) * antisymMat B * antisymMat C := by
          simp only [Matrix.mul_assoc]
    _ = antisymProj N * (tensorDer A * antisymEmbed N) * antisymMat B * antisymMat C := by
          rw [tensorDer_mul_antisymEmbed]
    _ = antisymProj N * tensorDer A * (antisymEmbed N * antisymMat B) * antisymMat C := by
          simp only [Matrix.mul_assoc]
    _ = antisymProj N * tensorDer A * (tensorDer B * antisymEmbed N) * antisymMat C := by
          rw [tensorDer_mul_antisymEmbed]
    _ = antisymProj N * tensorDer A * tensorDer B * (antisymEmbed N * antisymMat C) := by
          simp only [Matrix.mul_assoc]
    _ = antisymProj N * tensorDer A * tensorDer B * (tensorDer C * antisymEmbed N) := by
          rw [tensorDer_mul_antisymEmbed]
    _ = antisymProj N * (tensorDer A * tensorDer B * tensorDer C) * antisymEmbed N := by
          simp only [Matrix.mul_assoc]

private lemma trace_kronecker_mul_swapMat {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace ((X ⊗ₖ Y) * swapMat N) = Matrix.trace (X * Y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    swapMat, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (l, k) ≠ (j, i) := fun h => hl (congrArg Prod.fst h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Linear trace on the exterior-square representation `Λ²(ℂ^N)`:
`Tr_{Λ²}(A) = (N - 1) · Tr(A)`. -/
theorem trace_antisymMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (antisymMat A) = ((N : ℂ) - 1) * Matrix.trace A := by
  rw [antisymMat_eq_conj, Matrix.trace_mul_cycle, antisymEmbed_mul_antisymProj,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_mul_comm (swapMat N)]
  simp only [tensorDer, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_fin, Matrix.add_mul, trace_kronecker_mul_swapMat, Matrix.one_mul,
    Matrix.mul_one, smul_eq_mul]
  ring

/-- Triple-product trace on `Λ²(ℂ^N)` for traceless matrices `A, B, C`:
`Tr_{Λ²}(ABC) = (N - 3) Tr(ABC) - Tr(ACB)`. -/
private lemma trace_antisymMat_mul_three {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℂ}
    (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) (hC : Matrix.trace C = 0) :
    Matrix.trace (antisymMat A * antisymMat B * antisymMat C) =
      ((N : ℂ) - 3) * Matrix.trace (A * B * C) - Matrix.trace (A * C * B) := by
  rw [antisymMat_mul_three_eq_conj, Matrix.trace_mul_cycle, antisymEmbed_mul_antisymProj,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_mul_comm (swapMat N)]
  have hexp : tensorDer A * tensorDer B * tensorDer C =
      (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (A * B * C) +
      C ⊗ₖ (A * B) + B ⊗ₖ (A * C) + (B * C) ⊗ₖ A +
      A ⊗ₖ (B * C) + (A * C) ⊗ₖ B + (A * B) ⊗ₖ C +
      (A * B * C) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [tensorDer, add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hexp]
  have htr1 : Matrix.trace
      ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (A * B * C) +
       C ⊗ₖ (A * B) + B ⊗ₖ (A * C) + (B * C) ⊗ₖ A +
       A ⊗ₖ (B * C) + (A * C) ⊗ₖ B + (A * B) ⊗ₖ C +
       (A * B * C) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) =
      2 * (N : ℂ) * Matrix.trace (A * B * C) := by
    simp only [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
      hA, hB, hC, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have htr2 : Matrix.trace
      (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (A * B * C) +
        C ⊗ₖ (A * B) + B ⊗ₖ (A * C) + (B * C) ⊗ₖ A +
        A ⊗ₖ (B * C) + (A * C) ⊗ₖ B + (A * B) ⊗ₖ C +
        (A * B * C) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * swapMat N) =
      6 * Matrix.trace (A * B * C) + 2 * Matrix.trace (A * C * B) := by
    simp only [Matrix.add_mul, Matrix.trace_add, trace_kronecker_mul_swapMat,
      Matrix.one_mul, Matrix.mul_one]
    have hc1 : Matrix.trace (C * (A * B)) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm]
    have hc2 : Matrix.trace (B * (A * C)) = Matrix.trace (A * C * B) := by
      rw [Matrix.trace_mul_comm]
    have hc3 : Matrix.trace (B * C * A) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc4 : Matrix.trace (A * (B * C)) = Matrix.trace (A * B * C) := by
      rw [Matrix.mul_assoc]
    rw [hc1, hc2, hc3, hc4]
    ring
  rw [htr1, htr2, smul_eq_mul]
  ring

/-- **Universal exterior-square cubic anomaly formula for `𝔰𝔲(N)`**:
for every `N : ℕ` and all generators `X, Y, Z ∈ 𝔰𝔲(N)`,
`cubicTrace (suAntisymRep N) X Y Z = (N - 4) · cubicTrace (suFundRep N) X Y Z`. -/
theorem cubicTrace_suAntisymRep (N : ℕ) (X Y Z : su (Fin N)) :
    cubicTrace (suAntisymRep N) X Y Z = ((N : ℝ) - 4) * cubicTrace (suFundRep N) X Y Z := by
  rw [cubicTrace_def, cubicTrace_def]
  set A : Matrix (Fin N) (Fin N) ℂ := X.1
  set B : Matrix (Fin N) (Fin N) ℂ := Y.1
  set C : Matrix (Fin N) (Fin N) ℂ := Z.1
  have hA : Matrix.trace A = 0 := trace_eq_zero_of_mem_su X.2
  have hB : Matrix.trace B = 0 := trace_eq_zero_of_mem_su Y.2
  have hC : Matrix.trace C = 0 := trace_eq_zero_of_mem_su Z.2
  have hfund : (suFundRep N X : Matrix (Fin N) (Fin N) ℂ) = A := rfl
  have hfundY : (suFundRep N Y : Matrix (Fin N) (Fin N) ℂ) = B := rfl
  have hfundZ : (suFundRep N Z : Matrix (Fin N) (Fin N) ℂ) = C := rfl
  rw [hfund, hfundY, hfundZ, coe_suAntisymRep_eq_antisymMat, coe_suAntisymRep_eq_antisymMat,
    coe_suAntisymRep_eq_antisymMat]
  have htr : Matrix.trace (antisymMat A * (antisymMat B * antisymMat C +
        antisymMat C * antisymMat B)) =
      ((N : ℂ) - 4) * Matrix.trace (A * (B * C + C * B)) := by
    rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_antisymMat_mul_three hA hB hC, trace_antisymMat_mul_three hA hC hB,
      Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    ring
  rw [htr]
  have hcast : ((N : ℂ) - 4) = (((N : ℝ) - 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.im_ofReal_mul]

/-- Explicit `𝔰𝔲(5)` generator `i · diag(1, 1, 1, 1, -4)` witnessing that the cubic anomaly
of `5̄` (and `10`) is individually nonzero before cancellation (`cubicTrace = -120 ≠ 0`). -/
private def su5AnomalyWitness : su (Fin 5) :=
  ⟨Matrix.diagonal ![Complex.I, Complex.I, Complex.I, Complex.I, -(4 * Complex.I)], by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
    · simp [Matrix.trace_diagonal, Fin.sum_univ_five]
      ring⟩

/-- Concrete Standard Model hypercharge generator `Y ∈ 𝔰𝔲(5)` embedded as
`i · diag(-1/3, -1/3, -1/3, 1/2, 1/2)` (skew-Hermitian and traceless). -/
def su5HyperchargeGen : su (Fin 5) :=
  ⟨Matrix.diagonal ![-(Complex.I / 3), -(Complex.I / 3), -(Complex.I / 3),
                     Complex.I / 2, Complex.I / 2], by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
    · simp [Matrix.trace_diagonal, Fin.sum_univ_five]
      ring⟩

end SU5GenuineRepresentations

/-!
### Anomaly cancellation in SU(5)
-/

/-- Legacy recorded-coefficient arithmetic helper (`A(5̄) + A(10) = (-1) + (5 - 4) = 0`).
    Retained for bookkeeping; the genuine representation-theoretic theorem is
    `anomaly_cancels_su5` below. -/
theorem anomaly_cancels_su5_bookkeeping :
    anomaly_antifundamental.value + (anomaly_antisymmetric 5).value = 0 := by
  simp [anomaly_antifundamental, anomaly_antisymmetric]

/-- **Anomaly cancellation for the Georgi-Glashow `SU(5)` GUT (`5̄ ⊕ 10`).**

    On the genuine unitary representations `suAntiFundRep 5` (`5̄`, dimension 5) and
    `suAntisymRep 5` (`10 = Λ²ℂ⁵`, dimension 10) of the real Lie algebra `𝔰𝔲(5)`:
    1. `dim(5̄) = 5` and `dim(10) = 10`;
    2. For EVERY triple of generators `X, Y, Z ∈ 𝔰𝔲(5)`, the symmetrized cubic anomaly
       trace cancels identically:
         `cubicTrace (suAntiFundRep 5) X Y Z + cubicTrace (suAntisymRep 5) X Y Z = 0`;
    3. Cancellation is non-trivial: `suAntiFundRep 5` has nonzero cubic anomaly on the
       explicit `𝔰𝔲(5)` generator `i · diag(1, 1, 1, 1, -4)` (`cubicTrace = -120 ≠ 0`).

    Reference: Georgi & Glashow, PRL 32 (1974) 438; Podo & Revello, arXiv:2205.03428. -/
theorem anomaly_cancels_su5 :
    Papers.arxiv_2205_03428.repDim (Papers.arxiv_2205_03428.suAntiFundRep 5) = 5 ∧
    Papers.arxiv_2205_03428.repDim (Papers.arxiv_2205_03428.suAntisymRep 5) = 10 ∧
    (∀ X Y Z : LieAlgebra.Unitary.su (Fin 5),
      Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntiFundRep 5) X Y Z +
        Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntisymRep 5) X Y Z = 0) ∧
    (∃ X : LieAlgebra.Unitary.su (Fin 5),
      Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntiFundRep 5) X X X ≠ 0) := by
  refine ⟨Papers.arxiv_2205_03428.repDim_suAntiFundRep 5, ?_, ?_, ?_⟩
  · rw [Papers.arxiv_2205_03428.repDim_suAntisymRep 5]; decide
  · intro X Y Z
    rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.cubicTrace_conjRep,
      cubicTrace_suAntisymRep]
    norm_num
  · refine ⟨su5AnomalyWitness, ?_⟩
    rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.cubicTrace_conjRep,
      Papers.arxiv_2205_03428.cubicTrace_def]
    have hdiag :
        (Papers.arxiv_2205_03428.suFundRep 5 su5AnomalyWitness : Matrix (Fin 5) (Fin 5) ℂ) =
          Matrix.diagonal ![Complex.I, Complex.I, Complex.I, Complex.I, -(4 * Complex.I)] := rfl
    rw [hdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_five]
    have hval :
        ((Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          -(4 * Complex.I) * (-(4 * Complex.I) * -(4 * Complex.I) +
            -(4 * Complex.I) * -(4 * Complex.I))) : ℂ) = 120 * Complex.I := by
      ring_nf
      simp only [Complex.I_sq, Complex.I_pow_three]
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, hval, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one,
      Complex.im_ofNat, Complex.I_re, mul_zero, add_zero]
    norm_num

/-- Anomaly cancellation for SU(5), with the explicit coefficient values
    pinned: A(5̄) = -1, A(10) = A(∧²ℂ⁵) = 5 - 4 = 1, and their sum vanishes.

    (Strengthened in the s647 audit: the previous statement was the bare
    numeral identity `(-1 : ℤ) + 1 = 0`, which referenced no formal
    definition; this version checks the values of the actual
    `AnomalyCoefficient` terms used in `anomaly_cancels_su5_bookkeeping`.) -/
theorem anomaly_cancels_su5' :
    anomaly_antifundamental.value = -1 ∧
    (anomaly_antisymmetric 5).value = 1 ∧
    anomaly_antifundamental.value + (anomaly_antisymmetric 5).value = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [anomaly_antifundamental, anomaly_antisymmetric]

/-!
### Gravitational anomaly cancellation

The mixed gravitational-gauge anomaly cancels when the trace of the hypercharge generator `Y`
over all left-handed Weyl fermions vanishes. Inside `SU(5)`, the Standard Model hypercharge
generator `Y = i · diag(-1/3, -1/3, -1/3, 1/2, 1/2)` lives directly in `𝔰𝔲(5)`, so its linear
trace on `5̄ ⊕ 10`, its cubic `U(1)_Y³` anomaly on `5̄ ⊕ 10`, and its non-degenerate quadratic
normalization `Tr_{5̄}(Y²) = -5/6 ≠ 0` are all derived directly from the representation
matrices `suAntiFundRep 5` and `suAntisymRep 5`.
-/

/-- **Mixed gauge-gravitational and `U(1)_Y³` anomaly cancellation on `SU(5)` `5̄ ⊕ 10`.**

    For the concrete Standard Model hypercharge generator `su5HyperchargeGen ∈ 𝔰𝔲(5)` acting
    on one generation `5̄ ⊕ 10`:
    1. Mixed gauge-gravitational trace vanishes: `Tr_{5̄}(Y) + Tr_{10}(Y) = 0`;
    2. Cubic hypercharge anomaly vanishes: `cubicTrace_{5̄}(Y,Y,Y) + cubicTrace_{10}(Y,Y,Y) = 0`;
    3. Non-degeneracy witness: `Tr_{5̄}(Y²) = -5/6 ≠ 0`.

    Reference: Georgi & Glashow, PRL 32 (1974) 438; Bilal, arXiv:0802.0634. -/
theorem gravitational_anomaly_cancels :
    Matrix.trace (Papers.arxiv_2205_03428.suAntiFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ) +
      Matrix.trace (Papers.arxiv_2205_03428.suAntisymRep 5 su5HyperchargeGen :
        Matrix (Papers.arxiv_2205_03428.AntisymIdx 5)
          (Papers.arxiv_2205_03428.AntisymIdx 5) ℂ) = 0 ∧
    Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntiFundRep 5)
        su5HyperchargeGen su5HyperchargeGen su5HyperchargeGen +
      Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntisymRep 5)
        su5HyperchargeGen su5HyperchargeGen su5HyperchargeGen = 0 ∧
    Matrix.trace ((Papers.arxiv_2205_03428.suAntiFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ) ^ 2) ≠ 0 := by
  refine ⟨?_, anomaly_cancels_su5.2.2.1 su5HyperchargeGen su5HyperchargeGen su5HyperchargeGen, ?_⟩
  · have htrY : Matrix.trace (su5HyperchargeGen : Matrix (Fin 5) (Fin 5) ℂ) = 0 :=
      LieAlgebra.Unitary.trace_eq_zero_of_mem_su su5HyperchargeGen.2
    have htr5 : Matrix.trace (Papers.arxiv_2205_03428.suAntiFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ) = 0 := by
      rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.coe_conjRep_apply]
      have hmap : Matrix.trace ((Papers.arxiv_2205_03428.suFundRep 5 su5HyperchargeGen :
          Matrix (Fin 5) (Fin 5) ℂ).map star) =
          star (Matrix.trace (su5HyperchargeGen : Matrix (Fin 5) (Fin 5) ℂ)) := by
        simpa [Papers.arxiv_2205_03428.suFundRep] using (AddMonoidHom.map_trace (starRingEnd ℂ)
          (su5HyperchargeGen : Matrix (Fin 5) (Fin 5) ℂ)).symm
      rw [hmap, htrY, star_zero]
    have htr10 : Matrix.trace (Papers.arxiv_2205_03428.suAntisymRep 5 su5HyperchargeGen :
        Matrix (Papers.arxiv_2205_03428.AntisymIdx 5)
          (Papers.arxiv_2205_03428.AntisymIdx 5) ℂ) = 0 := by
      rw [coe_suAntisymRep_eq_antisymMat, trace_antisymMat, htrY, mul_zero]
    rw [htr5, htr10, add_zero]
  · rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.coe_conjRep_apply, sq]
    have hmap : (Papers.arxiv_2205_03428.suFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ).map star =
        Matrix.diagonal ![Complex.I / 3, Complex.I / 3, Complex.I / 3,
                          -(Complex.I / 2), -(Complex.I / 2)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [su5HyperchargeGen, Papers.arxiv_2205_03428.suFundRep, map_ofNat] <;> ring
    rw [hmap, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    intro h0
    simp [Fin.sum_univ_five] at h0
    have h1 : (0 : ℂ) = -(5 / 6 : ℂ) := by
      rw [← h0]
      ring_nf
      simp only [Complex.I_sq]
      ring
    norm_num at h1

/-- The gravitational anomaly also cancels using the hypercharge function.

    Sum over all field types with their color × isospin multiplicity. -/
theorem gravitational_anomaly_cancels' :
    (↑(colorDim .quarkDoubletL) * ↑(weakIsospinDim .quarkDoubletL) * hypercharge .quarkDoubletL) +
    (↑(colorDim .upQuarkR) * ↑(weakIsospinDim .upQuarkR) * hypercharge .upQuarkR) +
    (↑(colorDim .downQuarkR) * ↑(weakIsospinDim .downQuarkR) * hypercharge .downQuarkR) +
    (↑(colorDim .leptonDoubletL) * ↑(weakIsospinDim .leptonDoubletL) * hypercharge .leptonDoubletL) +
    (↑(colorDim .electronR) * ↑(weakIsospinDim .electronR) * hypercharge .electronR) +
    (↑(colorDim .neutrinoR) * ↑(weakIsospinDim .neutrinoR) * hypercharge .neutrinoR) = 0 := by
  simp [colorDim, weakIsospinDim, hypercharge]
  norm_num

/-!
### Cubic gauge anomaly cancellation for the actual Spin(10) chiral spinors

The real Clifford construction supplies two sixteen-dimensional irreducible
complex chiral representations of `EuclideanSpin.Spin 10`. The standard real
skew-matrix Lie algebra acts on these same subspaces. Its symmetric cubic trace
vanishes for every triple, with the normalization checked against actual Spin
rotation curves and a nonzero quadratic trace.

The earlier opaque proposition is concretized below. This is an explicit
specification refinement of its documented specific chiral cubic claim, not a
formal equivalence to the old inaccessible opaque meaning. The suggested
weights/no-invariant proof route was not a separate universal conclusion.
No canonical manifold tangent identification, cancellation for every
representation, branching rule or global anomaly statement is inferred.
-/

/-- Recorded standard-table value A(16) = 0. This remains bookkeeping only;
    the actual representation-theoretic result is proved separately below.
    Reference: Georgi (1982), Lie Algebras in Particle Physics, Ch. 29. -/
def anomaly_spin10_spinor16 : AnomalyCoefficient := ⟨0⟩

/-- The recorded value unfolds as expected; this is true by construction. -/
example : anomaly_spin10_spinor16.value = 0 := rfl

/-- The specific chiral cubic anomaly for the actual Clifford Spin(10) model.
Both chiralities have proved complex dimension sixteen and actual group
irreducibility. The cubic tensor uses their genuine standard real so(10) Lie
homomorphisms in the constructed chiral bases; it is not a recorded coefficient.
This explicitly refines the former opaque proposition. -/
def Spin10SpinorAnomalyFreeHolds : Prop :=
  ∀ b : Bool,
    Module.finrank ℂ (EuclideanSpin10Spinor.chiral b) = 16 ∧
    Representation.IsIrreducible (EuclideanSpin10Spinor.chiralRep b) ∧
    ∀ A B C : EuclideanSpin10LieAction.So10,
      Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction b A *
        (EuclideanSpin10LieAction.chiralMatrixAction b B *
          EuclideanSpin10LieAction.chiralMatrixAction b C +
        EuclideanSpin10LieAction.chiralMatrixAction b C *
          EuclideanSpin10LieAction.chiralMatrixAction b B)) = 0

/-- The actual sixteen-dimensional irreducible chiral spinors have zero cubic
    gauge anomaly. Each conjunct is supplied by the constructed representation,
    not by the table value `anomaly_spin10_spinor16`. -/
theorem anomaly_cancels_spin10_spinor : Spin10SpinorAnomalyFreeHolds := by
  intro b
  exact ⟨EuclideanSpin10Spinor.chiral_dimension b,
    EuclideanSpin10SpinorIrreducible.chiralRep_isIrreducible b,
    EuclideanSpin10LieAction.chiralMatrixAction_cubic b⟩

/-- Compatibility theorem for the former named axiom. The public name and
    proposition are retained, but the body is now the concrete proved result.
    This declaration introduces no assumption. -/
theorem Spin10SpinorAnomalyFreeHolds.placeholder : Spin10SpinorAnomalyFreeHolds :=
  anomaly_cancels_spin10_spinor

/-- Nonzero normalized coordinate action: cubic vanishing is not a zero-action artifact. -/
theorem spin10_anomaly_quadratic_control (b : Bool) (i j : Fin 10) (hij : i ≠ j) :
    Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction b
      (EuclideanSpin10LieAction.coordinateSkew i j) *
      EuclideanSpin10LieAction.chiralMatrixAction b
      (EuclideanSpin10LieAction.coordinateSkew i j)) = -4 :=
  EuclideanSpin10LieAction.chiral_quadratic_control b i j hij

open scoped Matrix.Norms.Operator
attribute [local instance] EuclideanSpin10BivectorTrace.realComplex_isBoundedSMul
  EuclideanSpin10BivectorTrace.chiralMatrix_normedSpace
  EuclideanSpin10BivectorTrace.chiralMatrix_isBoundedSMul

/-- The normalized standard generator is the derivative of the actual constructed
    Spin rotation in this same chiral group representation. -/
theorem spin10_anomaly_coordinate_derivative (b : Bool) (i j : Fin 10) (hij : i ≠ j) :
    HasDerivAt (fun t : ℝ => EuclideanSpin10SpinorUnitary.chiralMatrix b
      (EuclideanSpin10BivectorTrace.rotationSpin i j hij (t / 2)))
      (EuclideanSpin10LieAction.chiralMatrixAction b
        (EuclideanSpin10LieAction.coordinateSkew i j)) 0 :=
  EuclideanSpin10LieAction.chiral_rotation_derivative b i j hij

example : Module.finrank ℂ (EuclideanSpin10Spinor.chiral false) = 16 :=
  (anomaly_cancels_spin10_spinor false).1
example : Representation.IsIrreducible (EuclideanSpin10Spinor.chiralRep true) :=
  (anomaly_cancels_spin10_spinor true).2.1
example : Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction false
    (EuclideanSpin10LieAction.coordinateSkew 0 1) *
    EuclideanSpin10LieAction.chiralMatrixAction false
    (EuclideanSpin10LieAction.coordinateSkew 0 1)) = -4 :=
  spin10_anomaly_quadratic_control false 0 1 (by decide)
example : Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction true
    (EuclideanSpin10LieAction.coordinateSkew 0 1) *
    EuclideanSpin10LieAction.chiralMatrixAction true
    (EuclideanSpin10LieAction.coordinateSkew 0 1)) = -4 :=
  spin10_anomaly_quadratic_control true 0 1 (by decide)

assert_pure_kernel anomaly_cancels_su5
assert_pure_kernel gravitational_anomaly_cancels
assert_pure_kernel Spin10SpinorAnomalyFreeHolds
assert_pure_kernel anomaly_cancels_spin10_spinor
assert_pure_kernel Spin10SpinorAnomalyFreeHolds.placeholder
assert_pure_kernel spin10_anomaly_quadratic_control
assert_pure_kernel spin10_anomaly_coordinate_derivative
#print axioms anomaly_cancels_su5
#print axioms gravitational_anomaly_cancels
#print axioms anomaly_cancels_spin10_spinor
#print axioms Spin10SpinorAnomalyFreeHolds.placeholder
#print axioms spin10_anomaly_coordinate_derivative

/-- Three generations times 16 = 48 Weyl fermions total.

    Each generation contributes 16 Weyl fermions from the Spin(10) spinor.
    Three generations (as observed experimentally): 3 × 16 = 48 total.

    NOTE (s647 audit): dimension bookkeeping only — this records the
    arithmetic 3 × 16 = 48 against no formal representation object; the
    generation count 3 is an experimental input, not a derived fact. -/
theorem three_gen_fermion_count : 3 * 16 = 48 := by norm_num

#check anomaly_cancels_su5
#check anomaly_cancels_su5'
#check gravitational_anomaly_cancels
#check gravitational_anomaly_cancels'
#check Spin10SpinorAnomalyFreeHolds
#check anomaly_cancels_spin10_spinor

end PhysProof

-- ============================================================
-- Sorry regression guards (auto-generated from .sorry-db)
namespace PhysProof
assert_no_sorry anomaly_cancels_su5
assert_no_sorry gravitational_anomaly_cancels
assert_no_sorry anomaly_cancels_spin10_spinor
end PhysProof
-- ============================================================
