import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Pendulum Cell Soundness — General real-ODE reach-and-stay soundness for quantized pendulum cell certificates on an idealised frictionless zero-delay ZOH pendulum model. -/

namespace PhysProof.NeuralControl

noncomputable def decisionPeriod : ℝ := 1 / 5

noncomputable def substepPeriod : ℝ := 1 / 20

noncomputable def omegaMax : ℝ := 5 / 2

noncomputable def startRadius : ℝ := 1 / 20

noncomputable def targetRadius : ℝ := 3 / 20

noncomputable def stayRadius : ℝ := 3 / 10

noncomputable def rhoTheta : ℝ := 1 / 2048

noncomputable def rhoOmega : ℝ := 1 / 2048

noncomputable def torqueReal (k : Fin 9) : ℝ :=
  ((k.val : ℝ) - 4) / 10

def q411Scale : Int := 2048

def q30Scale : Int := 1073741824

def piLoNum : Int := 3141592

def piHiNum : Int := 3141593

def piDen : Int := 1000000

def piLoQ30 : Int := 3373258724

def piHiQ30 : Int := 3373259799

def piMidQ30 : Int := 3373259262

def halfPiQ30 : Int := 1686629631

def piRadQ30 : Int := 538

def wMaxQ30 : Int := 2684354560

def coshTauQ30 : Int := 1075084281

def sinhTauQ30 : Int := 53709464

def coshTauMinus1Q30 : Int := 1342457

def rThSubQ30 : Int := 3200

def rWSubQ30 : Int := 12000

def sagThQ30 : Int := 469763

def sagWShiftQ30 : Int := 75161928

def maxCenterOmegaQ30 : Int := 2931315179

def stayRadiusQ30 : Int := 322122547

def cInv2Q30 : Int := 536870912

def cInv6Q30 : Int := 178956971

def cInv24Q30 : Int := 44739243

def cInv120Q30 : Int := 8947849

def cInv720Q30 : Int := 1491308

def cInv5040Q30 : Int := 213044

def cInv40320Q30 : Int := 26631

noncomputable def toRealQ411 (x : Int) : ℝ :=
  (x : ℝ) / 2048

noncomputable def toRealQ30 (x : Int) : ℝ :=
  (x : ℝ) / (q30Scale : ℝ)

def iabsInt (x : Int) : Int :=
  if x < 0 then -x else x

def qabs (q : ℚ) : ℚ :=
  if q < 0 then -q else q

def fdivInt (a b : Int) : Int :=
  a / b

def cdivInt (a b : Int) : Int :=
  (a + b - 1) / b

def tdivInt (a b : Int) : Int :=
  if a < 0 then -((-a) / b) else a / b

def qmulQ30 (a b : Int) : Int :=
  tdivInt (a * b) q30Scale

def foldFinAux {n : ℕ} {α : Type} (f : α → Fin n → α) : (k : ℕ) → k ≤ n → α → α
  | 0, _, acc => acc
  | k + 1, hk, acc =>
      f (foldFinAux f k (Nat.le_of_succ_le hk) acc) ⟨k, hk⟩

def foldFin (n : ℕ) {α : Type} (f : α → Fin n → α) (init : α) : α :=
  foldFinAux f n (Nat.le_refl n) init

def sumFin (n : ℕ) (f : Fin n → Int) : Int :=
  foldFin n (fun acc i => acc + f i) 0

def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def wrapMod (m : ℕ) (hm : 0 < m) (z : Int) : Fin m :=
  ⟨(z.emod (m : Int)).toNat, by
    have hm0 : (0 : Int) < (m : Int) := by omega
    have h1 : 0 ≤ z.emod (m : Int) := Int.emod_nonneg z (Int.ne_of_gt hm0)
    have h2 : z.emod (m : Int) < (m : Int) := Int.emod_lt_of_pos z hm0
    omega⟩

def PendulumIntervalODE (θ ω : ℝ → ℝ) (t₀ t₁ u δ : ℝ) : Prop :=
  ContinuousOn θ (Set.Icc t₀ t₁) ∧
  ContinuousOn ω (Set.Icc t₀ t₁) ∧
  ∀ t ∈ Set.Ioo t₀ t₁,
    HasDerivAt θ (ω t) t ∧
    ∃ a : ℝ, HasDerivAt ω a t ∧ |a - (Real.sin (θ t) + u)| ≤ δ

def PendulumZOHSolution (θ ω : ℝ → ℝ) (δ : ℝ) (u : ℕ → Fin 9) : Prop :=
  ∀ k : ℕ,
    PendulumIntervalODE θ ω
      ((k : ℝ) * decisionPeriod)
      (((k : ℝ) + 1) * decisionPeriod)
      (torqueReal (u k))
      δ

def InAngleCellWithShift (nθ : ℕ) (i : Fin nθ) (kShift : Int) (θ : ℝ) : Prop :=
  Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) ≤ (nθ : ℝ) * (θ - (kShift : ℝ) * (2 * Real.pi)) ∧
  (nθ : ℝ) * (θ - (kShift : ℝ) * (2 * Real.pi)) ≤ Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ))

def InAngleCell (nθ : ℕ) (i : Fin nθ) (θ : ℝ) : Prop :=
  ∃ kShift : Int, InAngleCellWithShift nθ i kShift θ

def InVelCell (nω : ℕ) (j : Fin nω) (ω : ℝ) : Prop :=
  omegaMax * (2 * (j.val : ℝ) - (nω : ℝ)) ≤ (nω : ℝ) * ω ∧
  (nω : ℝ) * ω ≤ omegaMax * (2 * ((j.val : ℝ) + 1) - (nω : ℝ))

def InCell (nθ nω : ℕ) (i : Fin nθ) (j : Fin nω) (θ ω : ℝ) : Prop :=
  InAngleCell nθ i θ ∧ InVelCell nω j ω

def isStartAngleCell (nθ : ℕ) (i : Fin nθ) : Bool :=
  let nt : Int := nθ
  let iv : Int := i.val
  decide (2 * iv * 20 * piLoNum ≤ nt * piDen ∨
    2 * (nt - 1 - iv) * 20 * piLoNum ≤ nt * piDen)

def isStartVelCell (nω : ℕ) (j : Fin nω) : Bool :=
  let nw : Int := nω
  let jv : Int := j.val
  decide (50 * (2 * jv - nw) ≤ nw ∧ -nw ≤ 50 * (2 * (jv + 1) - nw))

def isStartCell (nθ nω : ℕ) (i : Fin nθ) (j : Fin nω) : Bool :=
  isStartAngleCell nθ i && isStartVelCell nω j

def isTargetAngleCell (nθ : ℕ) (i : Fin nθ) : Bool :=
  let nt : Int := nθ
  let iv : Int := i.val
  decide (-3 * nt * piDen ≤ 20 * piHiNum * (2 * iv - nt) ∧
    20 * piHiNum * (2 * (iv + 1) - nt) ≤ 3 * nt * piDen)

def isTargetVelCell (nω : ℕ) (j : Fin nω) : Bool :=
  let nw : Int := nω
  let jv : Int := j.val
  decide (-3 * nw ≤ 50 * (2 * jv - nw) ∧ 50 * (2 * (jv + 1) - nw) ≤ 3 * nw)

def isTargetCell (nθ nω : ℕ) (i : Fin nθ) (j : Fin nω) : Bool :=
  isTargetAngleCell nθ i && isTargetVelCell nω j

def isTargetHitAngleCell (nθ : ℕ) (i : Fin nθ) : Bool :=
  let nt : Int := nθ
  let iv : Int := i.val
  decide (20 * piLoNum * (2 * iv - nt) ≤ 3 * nt * piDen ∧
    -3 * nt * piDen ≤ 20 * piLoNum * (2 * (iv + 1) - nt))

def isTargetHitVelCell (nω : ℕ) (j : Fin nω) : Bool :=
  let nw : Int := nω
  let jv : Int := j.val
  decide (50 * (2 * jv - nw) ≤ 3 * nw ∧ -3 * nw ≤ 50 * (2 * (jv + 1) - nw))

def isTargetHitCell (nθ nω : ℕ) (i : Fin nθ) (j : Fin nω) : Bool :=
  isTargetHitAngleCell nθ i && isTargetHitVelCell nω j

def isStayOuterAngleCell (nθ : ℕ) (i : Fin nθ) : Bool :=
  let nt : Int := nθ
  let iv : Int := i.val
  decide (-6 * nt * piDen ≤ 20 * piHiNum * (2 * iv - nt) ∧
    20 * piHiNum * (2 * (iv + 1) - nt) ≤ 6 * nt * piDen)

def isStayOuterVelCell (nω : ℕ) (j : Fin nω) : Bool :=
  let nw : Int := nω
  let jv : Int := j.val
  decide (-6 * nw ≤ 50 * (2 * jv - nw) ∧ 50 * (2 * (jv + 1) - nw) ≤ 6 * nw)

def isStayOuterCell (nθ nω : ℕ) (i : Fin nθ) (j : Fin nω) : Bool :=
  isStayOuterAngleCell nθ i && isStayOuterVelCell nω j

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure TrigTable (mTrig : ℕ) where
  sinTab : Fin mTrig → Int
  cosTab : Fin mTrig → Int

noncomputable def trigBinCenter (mTrig : ℕ) (m : Fin mTrig) : ℝ :=
  Real.pi * ((2 * (m.val : ℝ) + 1) / (mTrig : ℝ) - 1)

noncomputable def trigBinHalfWidth (mTrig : ℕ) : ℝ :=
  Real.pi / (mTrig : ℝ)

def TrigTableValid {mTrig : ℕ} (tbl : TrigTable mTrig) (entryTol : ℝ) : Prop :=
  0 < mTrig ∧
  ∀ m : Fin mTrig,
    |toRealQ411 (tbl.sinTab m) - Real.sin (trigBinCenter mTrig m)| ≤ entryTol ∧
    |toRealQ411 (tbl.cosTab m) - Real.cos (trigBinCenter mTrig m)| ≤ entryTol

def sinTaylor21Rat (x : ℚ) : ℚ :=
  foldFin 11 (fun acc k =>
    let n := 2 * k.val + 1
    let term := x ^ n / (factNat n : ℚ)
    if k.val % 2 = 0 then acc + term else acc - term) 0

def cosTaylor20Rat (x : ℚ) : ℚ :=
  foldFin 11 (fun acc k =>
    let n := 2 * k.val
    let term := x ^ n / (factNat n : ℚ)
    if k.val % 2 = 0 then acc + term else acc - term) 0

def checkTrigTableEntry {mTrig : ℕ} (tbl : TrigTable mTrig) (m : Fin mTrig) : Bool :=
  let alpha : ℚ := (2 * (m.val : ℚ) + 1) / (mTrig : ℚ) - 1
  let phiMid : ℚ := (31415925 / 10000000 : ℚ) * alpha
  let dPhi : ℚ := qabs alpha * (5 / 10000000 : ℚ)
  let remS : ℚ := qabs phiMid ^ 23 / (factNat 23 : ℚ)
  let remC : ℚ := qabs phiMid ^ 22 / (factNat 22 : ℚ)
  let tol : ℚ := 1 / 4096 + 1 / 1000000
  decide (qabs ((tbl.sinTab m : ℚ) / 2048 - sinTaylor21Rat phiMid) + remS + dPhi ≤ tol ∧
    qabs ((tbl.cosTab m : ℚ) / 2048 - cosTaylor20Rat phiMid) + remC + dPhi ≤ tol)

def AngleBinConsistent (mTrig : ℕ) (ρθ θ : ℝ) (m : Fin mTrig) : Prop :=
  ∃ θHat : ℝ,
    (∃ kShift : Int, |θHat - θ - (kShift : ℝ) * (2 * Real.pi)| ≤ ρθ) ∧
    InAngleCell mTrig m θHat

def VelSensorConsistent (ρω ω : ℝ) (wQ : Int) : Prop :=
  |omegaMax * toRealQ411 wQ - ω| ≤ omegaMax * ρω

def SensorConsistent (mTrig : ℕ) (ρθ ρω θ ω : ℝ) (m : Fin mTrig) (wQ : Int) : Prop :=
  AngleBinConsistent mTrig ρθ θ m ∧ VelSensorConsistent ρω ω wQ

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Q411Net (h1 h2 : ℕ) where
  w1 : Fin h1 → Fin 3 → Int
  b1 : Fin h1 → Int
  w2 : Fin h2 → Fin h1 → Int
  b2 : Fin h2 → Int
  w3 : Fin 9 → Fin h2 → Int
  b3 : Fin 9 → Int

def inputVec3 (sQ cQ wQ : Int) (c : Fin 3) : Int :=
  if c.val = 0 then sQ else if c.val = 1 then cQ else wQ

def evalQ411Hidden1 {h1 h2 : ℕ} (net : Q411Net h1 h2) (sQ cQ wQ : Int) (r : Fin h1) : Int :=
  let pre := net.b1 r * q411Scale + sumFin 3 (fun c => net.w1 r c * inputVec3 sQ cQ wQ c)
  max 0 (fdivInt pre q411Scale)

def evalQ411Hidden2 {h1 h2 : ℕ} (net : Q411Net h1 h2) (sQ cQ wQ : Int) (r : Fin h2) : Int :=
  let z1 := evalQ411Hidden1 net sQ cQ wQ
  let pre := net.b2 r * q411Scale + sumFin h1 (fun c => net.w2 r c * z1 c)
  max 0 (fdivInt pre q411Scale)

def evalQ411Logits {h1 h2 : ℕ} (net : Q411Net h1 h2) (sQ cQ wQ : Int) (k : Fin 9) : Int :=
  let z2 := evalQ411Hidden2 net sQ cQ wQ
  net.b3 k * q411Scale + sumFin h2 (fun c => net.w3 k c * z2 c)

def argmaxFin9 (y : Fin 9 → Int) : Fin 9 :=
  foldFin 8 (fun best i =>
    let cand : Fin 9 := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    if y best < y cand then cand else best) ⟨0, Nat.zero_lt_succ 8⟩

def evalQ411Net {h1 h2 : ℕ} (net : Q411Net h1 h2) (sQ cQ wQ : Int) : Fin 9 :=
  argmaxFin9 (evalQ411Logits net sQ cQ wQ)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure InputBox3 where
  sLo : Int
  sHi : Int
  cLo : Int
  cHi : Int
  wLo : Int
  wHi : Int

def boxLoVec3 (box : InputBox3) (c : Fin 3) : Int :=
  if c.val = 0 then box.sLo else if c.val = 1 then box.cLo else box.wLo

def boxHiVec3 (box : InputBox3) (c : Fin 3) : Int :=
  if c.val = 0 then box.sHi else if c.val = 1 then box.cHi else box.wHi

def ibpTermLo (w lo hi : Int) : Int :=
  if 0 ≤ w then w * lo else w * hi

def ibpTermHi (w lo hi : Int) : Int :=
  if 0 ≤ w then w * hi else w * lo

def q411BoxHidden1Lo {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3) (r : Fin h1) : Int :=
  let pre := net.b1 r * q411Scale +
    sumFin 3 (fun c => ibpTermLo (net.w1 r c) (boxLoVec3 box c) (boxHiVec3 box c))
  max 0 (fdivInt pre q411Scale)

def q411BoxHidden1Hi {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3) (r : Fin h1) : Int :=
  let pre := net.b1 r * q411Scale +
    sumFin 3 (fun c => ibpTermHi (net.w1 r c) (boxLoVec3 box c) (boxHiVec3 box c))
  max 0 (fdivInt pre q411Scale)

def q411BoxHidden2Lo {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3) (r : Fin h2) : Int :=
  let z1Lo := q411BoxHidden1Lo net box
  let z1Hi := q411BoxHidden1Hi net box
  let pre := net.b2 r * q411Scale +
    sumFin h1 (fun c => ibpTermLo (net.w2 r c) (z1Lo c) (z1Hi c))
  max 0 (fdivInt pre q411Scale)

def q411BoxHidden2Hi {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3) (r : Fin h2) : Int :=
  let z1Lo := q411BoxHidden1Lo net box
  let z1Hi := q411BoxHidden1Hi net box
  let pre := net.b2 r * q411Scale +
    sumFin h1 (fun c => ibpTermHi (net.w2 r c) (z1Lo c) (z1Hi c))
  max 0 (fdivInt pre q411Scale)

def q411BoxDiffLb {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3) (j k : Fin 9) : Int :=
  let z2Lo := q411BoxHidden2Lo net box
  let z2Hi := q411BoxHidden2Hi net box
  (net.b3 j - net.b3 k) * q411Scale +
    sumFin h2 (fun c => ibpTermLo (net.w3 j c - net.w3 k c) (z2Lo c) (z2Hi c))

def q411BoxIbpAllowed {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3) (k : Fin 9) : Bool :=
  !(foldFin 9 (fun ruled j =>
    let d := q411BoxDiffLb net box j k
    ruled || decide (j.val < k.val ∧ 0 ≤ d) || decide (k.val < j.val ∧ 0 < d)) false)

def q411BoxIbpStrictAllowed {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3) (k : Fin 9) :
    Bool :=
  !(foldFin 9 (fun ruled j =>
    let d := q411BoxDiffLb net box j k
    ruled || decide (j ≠ k ∧ 0 < d)) false)

def mirrorFin9 (k : Fin 9) : Fin 9 :=
  ⟨8 - k.val, by have hk := k.isLt; omega⟩

def mirrorBox (box : InputBox3) : InputBox3 :=
  ⟨-box.sHi, -box.sLo, box.cLo, box.cHi, -box.wHi, -box.wLo⟩

def IsMirrorPairedNet {p1 p2 : ℕ} (net : Q411Net (2 * p1) (2 * p2)) : Prop :=
  (∀ p : Fin p1,
    let e : Fin (2 * p1) := ⟨2 * p.val, by have hp := p.isLt; omega⟩
    let o : Fin (2 * p1) := ⟨2 * p.val + 1, by have hp := p.isLt; omega⟩
    net.w1 o ⟨0, by omega⟩ = -net.w1 e ⟨0, by omega⟩ ∧
    net.w1 o ⟨1, by omega⟩ = net.w1 e ⟨1, by omega⟩ ∧
    net.w1 o ⟨2, by omega⟩ = -net.w1 e ⟨2, by omega⟩ ∧
    net.b1 o = net.b1 e) ∧
  (∀ r : Fin p2,
    let er : Fin (2 * p2) := ⟨2 * r.val, by have hr := r.isLt; omega⟩
    let or_ : Fin (2 * p2) := ⟨2 * r.val + 1, by have hr := r.isLt; omega⟩
    net.b2 or_ = net.b2 er ∧
    ∀ q : Fin p1,
      let eq_ : Fin (2 * p1) := ⟨2 * q.val, by have hq := q.isLt; omega⟩
      let oq : Fin (2 * p1) := ⟨2 * q.val + 1, by have hq := q.isLt; omega⟩
      net.w2 or_ eq_ = net.w2 er oq ∧
      net.w2 or_ oq = net.w2 er eq_) ∧
  (∀ k : Fin 9,
    net.b3 (mirrorFin9 k) = net.b3 k ∧
    ∀ r : Fin p2,
      let er : Fin (2 * p2) := ⟨2 * r.val, by have hr := r.isLt; omega⟩
      let or_ : Fin (2 * p2) := ⟨2 * r.val + 1, by have hr := r.isLt; omega⟩
      net.w3 (mirrorFin9 k) er = net.w3 k or_ ∧
      net.w3 (mirrorFin9 k) or_ = net.w3 k er)

def mCellLo (mTrig nθ i : ℕ) : Int :=
  fdivInt ((mTrig : Int) * ((i : Int) * 201061888 - (nθ : Int) * 15625))
    ((nθ : Int) * 201061888)

def mCellHi (mTrig nθ i : ℕ) : Int :=
  fdivInt ((mTrig : Int) * (((i : Int) + 1) * 201061888 + (nθ : Int) * 15625))
    ((nθ : Int) * 201061888)

def wQMin (nω j : ℕ) : Int :=
  fdivInt (q411Scale * (2 * (j : Int) - (nω : Int))) (nω : Int) - 1

def wQMax (nω j : ℕ) : Int :=
  cdivInt (q411Scale * (2 * ((j : Int) + 1) - (nω : Int))) (nω : Int) + 1

def cellInputBox {mTrig : ℕ} (tbl : TrigTable mTrig) (nθ nω : ℕ)
    (i : Fin nθ) (j : Fin nω) : InputBox3 :=
  if hm : 0 < mTrig then
    let mLo := mCellLo mTrig nθ i.val
    let mHi := mCellHi mTrig nθ i.val
    let m0 := wrapMod mTrig hm mLo
    let cnt := (mHi - mLo).toNat
    let sc0 : Int × Int × Int × Int :=
      (tbl.sinTab m0, tbl.sinTab m0, tbl.cosTab m0, tbl.cosTab m0)
    let sc := foldFin cnt (fun acc t =>
      let idx := wrapMod mTrig hm (mLo + (t.val : Int) + 1)
      let sv := tbl.sinTab idx
      let cv := tbl.cosTab idx
      (min acc.1 sv, max acc.2.1 sv, min acc.2.2.1 cv, max acc.2.2.2 cv)) sc0
    ⟨sc.1, sc.2.1, sc.2.2.1, sc.2.2.2, wQMin nω j.val, wQMax nω j.val⟩
  else
    ⟨0, 0, 0, 0, 0, 0⟩

def CellAllowedSound {h1 h2 mTrig : ℕ} (net : Q411Net h1 h2) (tbl : TrigTable mTrig)
    (nθ nω : ℕ) (ρθ ρω : ℝ) (allowed : Fin nθ → Fin nω → Fin 9 → Bool) : Prop :=
  ∀ (i : Fin nθ) (j : Fin nω) (θ ω : ℝ) (m : Fin mTrig) (wQ : Int),
    InCell nθ nω i j θ ω →
    SensorConsistent mTrig ρθ ρω θ ω m wQ →
    allowed i j (evalQ411Net net (tbl.sinTab m) (tbl.cosTab m) wQ) = true

def CellAllowedByBoxIbp {h1 h2 mTrig nθ nω : ℕ}
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig)
    (allowed : Fin nθ → Fin nω → Fin 9 → Bool) : Prop :=
  ∀ (i : Fin nθ) (j : Fin nω) (k : Fin 9),
    q411BoxIbpAllowed net (cellInputBox tbl nθ nω i j) k = true →
    allowed i j k = true

def sinCosQ30Nonneg (x : Int) : Option (Int × Int) :=
  let q := fdivInt (x + fdivInt halfPiQ30 2) halfPiQ30
  if 3 < q then none
  else
    let r := x - q * halfPiQ30
    let r2 := qmulQ30 r r
    let sR :=
      r - qmulQ30 r
        (qmulQ30 r2 (cInv6Q30 - qmulQ30 r2 (cInv120Q30 - qmulQ30 r2 cInv5040Q30)))
    let cR :=
      q30Scale - qmulQ30 r2
        (cInv2Q30 - qmulQ30 r2 (cInv24Q30 - qmulQ30 r2 (cInv720Q30 - qmulQ30 r2 cInv40320Q30)))
    if q = 0 then some (sR, cR)
    else if q = 1 then some (cR, -sR)
    else if q = 2 then some (-sR, -cR)
    else some (-cR, sR)

def sinCosQ30 (x : Int) : Option (Int × Int) :=
  if x < 0 then
    match sinCosQ30Nonneg (-x) with
    | none => none
    | some (s, c) => some (-s, c)
  else
    sinCosQ30Nonneg x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Q30SubstepState where
  ok : Bool
  cTh : Int
  rTh : Int
  cW : Int
  rW : Int
  thHullLo : Int
  thHullHi : Int
  wHullLo : Int
  wHullHi : Int

def q30Substep (deltaQ30 uQ : Int) (st : Q30SubstepState) : Q30SubstepState :=
  if !st.ok then st
  else if maxCenterOmegaQ30 < iabsInt st.cW then { st with ok := false }
  else
    match sinCosQ30 st.cTh with
    | none => { st with ok := false }
    | some (sHat, cHat) =>
        let a1 := sHat + uQ
        let a2 := qmulQ30 cHat st.cW
        let w2 := qmulQ30 st.cW st.cW
        let a3 := -qmulQ30 sHat w2 + qmulQ30 cHat a1
        let cTh' := st.cTh + tdivInt st.cW 20 + tdivInt a1 800 + tdivInt a2 48000
        let cW' := st.cW + tdivInt a1 20 + tdivInt a2 800 + tdivInt a3 48000
        let rTh' :=
          cdivInt
            (st.rTh * coshTauQ30 + st.rW * sinhTauQ30 + deltaQ30 * coshTauMinus1Q30)
            q30Scale + rThSubQ30
        let rW' :=
          cdivInt
            (st.rTh * sinhTauQ30 + st.rW * coshTauQ30 + deltaQ30 * sinhTauQ30)
            q30Scale + rWSubQ30
        let sagW := cdivInt (iabsInt st.cW + sagWShiftQ30) 3200
        { ok := true
          cTh := cTh'
          rTh := rTh'
          cW := cW'
          rW := rW'
          thHullLo := min st.thHullLo (min st.cTh cTh' - rTh' - sagThQ30)
          thHullHi := max st.thHullHi (max st.cTh cTh' + rTh' + sagThQ30)
          wHullLo := min st.wHullLo (min st.cW cW' - rW' - sagW)
          wHullHi := max st.wHullHi (max st.cW cW' + rW' + sagW) }

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Q30FlowResult where
  ok : Bool
  pLo : Int
  pHi : Int
  jLo : Int
  jHi : Int
  thetaHullLo : Int
  thetaHullHi : Int
  omegaHullLo : Int
  omegaHullHi : Int

def q30FlowStep (nθ nω : ℕ) (deltaQ30 : Int) (i : Fin nθ) (j : Fin nω) (k : Fin 9) :
    Q30FlowResult :=
  let nt : Int := nθ
  let nw : Int := nω
  let cTh0 := tdivInt (piMidQ30 * (2 * (i.val : Int) + 1 - nt)) nt
  let rTh0 := cdivInt piHiQ30 nt + piRadQ30 + 1
  let cW0 := tdivInt (wMaxQ30 * (2 * (j.val : Int) + 1 - nw)) nw
  let rW0 := cdivInt wMaxQ30 nw + 1
  let uQ := tdivInt (((k.val : Int) - 4) * q30Scale) 10
  let st0 : Q30SubstepState :=
    { ok := decide (0 ≤ deltaQ30)
      cTh := cTh0
      rTh := rTh0
      cW := cW0
      rW := rW0
      thHullLo := cTh0 - rTh0
      thHullHi := cTh0 + rTh0
      wHullLo := cW0 - rW0
      wHullHi := cW0 + rW0 }
  let st4 := foldFin 4 (fun st _ => q30Substep deltaQ30 uQ st) st0
  let thEndLo := st4.cTh - st4.rTh
  let thEndHi := st4.cTh + st4.rTh
  let wEndLo := st4.cW - st4.rW
  let wEndHi := st4.cW + st4.rW
  let oob := decide (wEndLo < -wMaxQ30 ∨ wMaxQ30 < wEndHi)
  let jLo := fdivInt (nw * (wEndLo + wMaxQ30)) (2 * wMaxQ30)
  let jHi := cdivInt (nw * (wEndHi + wMaxQ30)) (2 * wMaxQ30) - 1
  let pLo :=
    if 0 ≤ thEndLo then fdivInt (nt * (piHiQ30 + thEndLo)) (2 * piHiQ30)
    else fdivInt (nt * (piLoQ30 + thEndLo)) (2 * piLoQ30)
  let pHi :=
    if 0 ≤ thEndHi then cdivInt (nt * (piLoQ30 + thEndHi)) (2 * piLoQ30) - 1
    else cdivInt (nt * (piHiQ30 + thEndHi)) (2 * piHiQ30) - 1
  { ok := st4.ok && !oob
    pLo := pLo
    pHi := pHi
    jLo := jLo
    jHi := jHi
    thetaHullLo := st4.thHullLo
    thetaHullHi := st4.thHullHi
    omegaHullLo := st4.wHullLo
    omegaHullHi := st4.wHullHi }

def InFlowEndCells (nθ nω : ℕ) (res : Q30FlowResult) (i' : Fin nθ) (j' : Fin nω) : Prop :=
  (∃ p : Int, res.pLo ≤ p ∧ p ≤ res.pHi ∧ p.emod (nθ : Int) = (i'.val : Int)) ∧
  res.jLo ≤ (j'.val : Int) ∧ (j'.val : Int) ≤ res.jHi

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure CellCert (nθ nω : ℕ) where
  deltaQ30 : Int
  maxRank : ℕ
  allowed : Fin nθ → Fin nω → Fin 9 → Bool
  good : Fin nθ → Fin nω → Bool
  rank : Fin nθ → Fin nω → ℕ
  stay : Fin nθ → Fin nω → Bool

def CellCertValid {nθ nω : ℕ} (cert : CellCert nθ nω) : Prop :=
  (∀ (i : Fin nθ) (j : Fin nω), cert.good i j = true →
    cert.rank i j ≤ cert.maxRank ∧
    (isTargetCell nθ nω i j = true ∨
      ∀ k : Fin 9, cert.allowed i j k = true →
        let res := q30FlowStep nθ nω cert.deltaQ30 i j k
        res.ok = true ∧
        ∀ (i' : Fin nθ) (j' : Fin nω), InFlowEndCells nθ nω res i' j' →
          cert.good i' j' = true ∧ cert.rank i' j' < cert.rank i j)) ∧
  (∀ (i : Fin nθ) (j : Fin nω), isTargetHitCell nθ nω i j = true → cert.stay i j = true) ∧
  (∀ (i : Fin nθ) (j : Fin nω), cert.stay i j = true →
    ∀ k : Fin 9, cert.allowed i j k = true →
      let res := q30FlowStep nθ nω cert.deltaQ30 i j k
      res.ok = true ∧
      -stayRadiusQ30 ≤ res.thetaHullLo ∧ res.thetaHullHi ≤ stayRadiusQ30 ∧
      -stayRadiusQ30 ≤ res.omegaHullLo ∧ res.omegaHullHi ≤ stayRadiusQ30 ∧
      ∀ (i' : Fin nθ) (j' : Fin nω), InFlowEndCells nθ nω res i' j' →
        cert.stay i' j' = true)

private lemma le_of_exists_hasDerivAt_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hCont : ContinuousOn f (Set.Icc a b))
    (hDeriv : ∀ x ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ d ≤ 0) :
    f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hCont (fun x hx => by
      obtain ⟨d, hd, _⟩ := hDeriv x hx
      simpa [hd.deriv] using hd)
    obtain ⟨d, hd, hd0⟩ := hDeriv c hc
    rw [hd.deriv] at hslope
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hdiv : (f b - f a) / (b - a) ≤ 0 := hslope ▸ hd0
    have hsub : f b - f a ≤ 0 :=
      (div_nonpos_iff.mp hdiv).elim (fun h => by linarith) (fun h => h.1)
    linarith

private lemma ge_of_exists_hasDerivAt_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hCont : ContinuousOn f (Set.Icc a b))
    (hDeriv : ∀ x ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  have h := le_of_exists_hasDerivAt_nonpos hab hCont.neg (fun x hx => by
    obtain ⟨d, hd, hd0⟩ := hDeriv x hx
    exact ⟨-d, hd.neg, by linarith⟩)
  simp only [Pi.neg_apply] at h
  linarith

private lemma second_order_chord_sag {θ ω : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hContθ : ContinuousOn θ (Set.Icc a b))
    (hContω : ContinuousOn ω (Set.Icc a b))
    (hDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt θ (ω t) t ∧ ∃ acc : ℝ, HasDerivAt ω acc t ∧ |acc| ≤ M) :
    ∀ t ∈ Set.Icc a b,
      |θ t - (((b - t) / (b - a)) * θ a + ((t - a) / (b - a)) * θ b)| ≤
        (M / 2) * (t - a) * (b - t) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    simp [hba]
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · have hba : t - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      simp [hba]
    · have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hba : b - a ≠ 0 := ne_of_gt hba_pos
      have hta_ne : t - a ≠ 0 := ne_of_gt (sub_pos.mpr hta)
      have htb_ne : t - b ≠ 0 := ne_of_lt (sub_neg.mpr htb)
      have hprod_pos : 0 < (t - a) * (b - t) := mul_pos (sub_pos.mpr hta) (sub_pos.mpr htb)
      have hprod_ne : (t - a) * (t - b) ≠ 0 := mul_ne_zero hta_ne htb_ne
      let slope : ℝ := (θ b - θ a) / (b - a)
      let chord : ℝ → ℝ := fun x => ((b - x) / (b - a)) * θ a + ((x - a) / (b - a)) * θ b
      let K : ℝ := (θ t - chord t) / ((t - a) * (t - b))
      let g : ℝ → ℝ := fun x => θ x - chord x - K * ((x - a) * (x - b))
      have hchord_deriv : ∀ x : ℝ, HasDerivAt chord slope x := by
        intro x
        have h1 : HasDerivAt (fun x => ((b - x) / (b - a)) * θ a)
            (((0 - 1) / (b - a)) * θ a) x :=
          (((hasDerivAt_const x b).sub (hasDerivAt_id x)).div_const (b - a)).mul_const (θ a)
        have h2 : HasDerivAt (fun x => ((x - a) / (b - a)) * θ b)
            (((1 - 0) / (b - a)) * θ b) x :=
          (((hasDerivAt_id x).sub (hasDerivAt_const x a)).div_const (b - a)).mul_const (θ b)
        convert h1.add h2 using 1
        dsimp [slope]
        ring
      have hquad_deriv : ∀ x : ℝ,
          HasDerivAt (fun x => K * ((x - a) * (x - b))) (K * (2 * x - a - b)) x := by
        intro x
        have h1 : HasDerivAt (fun x => x - a) 1 x := (hasDerivAt_id x).sub_const a
        have h2 : HasDerivAt (fun x => x - b) 1 x := (hasDerivAt_id x).sub_const b
        convert (h1.mul h2).const_mul K using 1
        ring
      have hg_cont : ContinuousOn g (Set.Icc a b) := by
        have hc1 : Continuous chord := by
          unfold chord
          fun_prop
        have hc2 : Continuous (fun x => K * ((x - a) * (x - b))) := by fun_prop
        exact (hContθ.sub hc1.continuousOn).sub hc2.continuousOn
      have hg_deriv : ∀ x ∈ Set.Ioo a b,
          HasDerivAt g (ω x - slope - K * (2 * x - a - b)) x := by
        intro x hx
        exact ((hDeriv x hx).1.sub (hchord_deriv x)).sub (hquad_deriv x)
      have hga : g a = 0 := by
        dsimp [g, chord]
        field_simp [hba]
        ring
      have hgb : g b = 0 := by
        dsimp [g, chord]
        field_simp [hba]
        ring
      have hgt : g t = 0 := by
        dsimp [g, K]
        field_simp [hta_ne, htb_ne]
        ring
      obtain ⟨c₁, hc₁, hsc₁⟩ := exists_hasDerivAt_eq_slope g
        (fun x => ω x - slope - K * (2 * x - a - b)) hta
        (hg_cont.mono (Set.Icc_subset_Icc_right (le_of_lt htb)))
        (fun x hx => hg_deriv x ⟨hx.1, lt_trans hx.2 htb⟩)
      obtain ⟨c₂, hc₂, hsc₂⟩ := exists_hasDerivAt_eq_slope g
        (fun x => ω x - slope - K * (2 * x - a - b)) htb
        (hg_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hta)))
        (fun x hx => hg_deriv x ⟨lt_trans hta hx.1, hx.2⟩)
      have hc₁_zero : ω c₁ - slope - K * (2 * c₁ - a - b) = 0 := by
        rw [hsc₁, hgt, hga]
        simp
      have hc₂_zero : ω c₂ - slope - K * (2 * c₂ - a - b) = 0 := by
        rw [hsc₂, hgb, hgt]
        simp
      have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
      let g' : ℝ → ℝ := fun x => ω x - slope - K * (2 * x - a - b)
      have hg'_cont : ContinuousOn g' (Set.Icc c₁ c₂) := by
        have hsub : Set.Icc c₁ c₂ ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (le_of_lt hc₁.1) (le_of_lt hc₂.2)
        have hlin : Continuous (fun x => slope + K * (2 * x - a - b)) := by fun_prop
        have hcont_sub : ContinuousOn (fun x => ω x - (slope + K * (2 * x - a - b)))
            (Set.Icc c₁ c₂) := (hContω.mono hsub).sub hlin.continuousOn
        refine hcont_sub.congr (fun x _ => by dsimp [g']; ring)
      have hg'_deriv_at : ∀ x ∈ Set.Ioo a b, ∀ acc : ℝ, HasDerivAt ω acc x →
          HasDerivAt g' (acc - 2 * K) x := by
        intro x _ acc hacc
        have h1 : HasDerivAt (fun x : ℝ => 2 * x - a - b) 2 x := by
          have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
            simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
          simpa using (h2x.sub_const a).sub_const b
        have hlin : HasDerivAt (fun x : ℝ => K * (2 * x - a - b)) (2 * K) x := by
          convert h1.const_mul K using 1
          ring
        exact (hacc.sub_const slope).sub hlin
      obtain ⟨c₃, hc₃, hsc₃⟩ := exists_hasDerivAt_eq_slope g' (deriv g') hc12 hg'_cont
        (fun x hx => by
          have hxab : x ∈ Set.Ioo a b := ⟨lt_trans hc₁.1 hx.1, lt_trans hx.2 hc₂.2⟩
          obtain ⟨_, acc, hacc, _⟩ := hDeriv x hxab
          have hgd := hg'_deriv_at x hxab acc hacc
          simpa [hgd.deriv] using hgd)
      have hc₃ab : c₃ ∈ Set.Ioo a b := ⟨lt_trans hc₁.1 hc₃.1, lt_trans hc₃.2 hc₂.2⟩
      obtain ⟨_, acc, hacc, hacc_le⟩ := hDeriv c₃ hc₃ab
      have hgd₃ := hg'_deriv_at c₃ hc₃ab acc hacc
      have hzero : acc - 2 * K = 0 := by
        rw [← hgd₃.deriv, hsc₃]
        dsimp [g']
        rw [hc₂_zero, hc₁_zero]
        simp
      have hK_le : |K| ≤ M / 2 := by
        have hK_eq : K = acc / 2 := by linarith
        rw [hK_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hdiff_eq : θ t - chord t = -K * ((t - a) * (b - t)) := by
        dsimp [K]
        field_simp [hta_ne, htb_ne]
        ring
      have habs_eq : |θ t - chord t| = |K| * ((t - a) * (b - t)) := by
        rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos hprod_pos]
      change |θ t - chord t| ≤ (M / 2) * (t - a) * (b - t)
      rw [habs_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK_le (le_of_lt hprod_pos)

private lemma sin_cos_taylor_bound_nonneg : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
    |Real.cos x - ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      x ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
    |Real.sin x - ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro x hx
      refine ⟨?_, ?_⟩
      · simpa using Real.abs_cos_le_one x
      · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, zero_add, pow_one,
          Nat.factorial_one, Nat.cast_one, div_one]
        have h1 := le_of_exists_hasDerivAt_nonpos hx
          (Real.continuous_sin.sub continuous_id).continuousOn
          (fun t _ => ⟨Real.cos t - 1, (Real.hasDerivAt_sin t).sub (hasDerivAt_id t), by
            have := Real.cos_le_one t; linarith⟩)
        have h2 := le_of_exists_hasDerivAt_nonpos hx
          (Real.continuous_sin.neg.sub continuous_id).continuousOn
          (fun t _ => ⟨-Real.cos t - 1, (Real.hasDerivAt_sin t).neg.sub (hasDerivAt_id t), by
            have := Real.neg_one_le_cos t; linarith⟩)
        simp only [Pi.sub_apply, Pi.neg_apply, id_eq, Real.sin_zero, sub_zero, neg_zero] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ n ih =>
      intro x hx
      have hcos_sum_deriv : ∀ t : ℝ,
          HasDerivAt (fun t => ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ))
            (-∑ k ∈ Finset.range n,
              (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) t := by
        intro t
        have hsplit : (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) =
            (fun t : ℝ => (1 : ℝ) + ∑ k ∈ Finset.range n,
              (-1 : ℝ) ^ (k + 1) * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) := by
          funext s
          rw [Finset.sum_range_succ', add_comm]
          simp only [mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
          apply congrArg ((1 : ℝ) + ·)
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [mul_add, mul_one]
        rw [hsplit]
        have hterm : ∀ k ∈ Finset.range n,
            HasDerivAt (fun t : ℝ =>
              (-1 : ℝ) ^ (k + 1) * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
              (-((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) t := by
          intro k _
          have hp : HasDerivAt (fun t : ℝ => t ^ (2 * k + 2))
              (((2 * k + 2 : ℕ) : ℝ) * t ^ (2 * k + 1)) t := by
            simpa using hasDerivAt_pow (2 * k + 2) t
          have hd := (hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (((2 * k + 2).factorial : ℝ))
          convert hd using 1
          have hfac : ((2 * k + 2).factorial : ℝ) =
              ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ (2 * k + 1)
          have hne1 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
          rw [hfac]
          field_simp [hne1, hne2]
          rw [pow_succ (-1 : ℝ) k]
          ring
        have hsum := HasDerivAt.fun_sum hterm
        convert (hasDerivAt_const t (1 : ℝ)).add hsum using 1
        simp [Finset.sum_neg_distrib]
      have hcos_at0 : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) = 1 := by
        rw [Finset.sum_range_succ']
        simp
      have hcos_bound : ∀ y : ℝ, 0 ≤ y →
          |Real.cos y - ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
            y ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
        intro y hy
        have hpow_deriv : ∀ t : ℝ,
            HasDerivAt (fun t : ℝ => t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ))
              (t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) t := by
          intro t
          have hp := (hasDerivAt_pow (2 * (n + 1)) t).div_const (((2 * (n + 1)).factorial : ℝ))
          convert hp using 1
          have hfac : ((2 * (n + 1)).factorial : ℝ) =
              ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
            have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
            rw [heq]
            exact_mod_cast Nat.factorial_succ (2 * n + 1)
          have heq2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
          have heq3 : 2 * (n + 1) = 2 * n + 2 := by omega
          rw [hfac, heq2, heq3]
          have hne1 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp [hne1, hne2]
        have hcont_c : Continuous (fun t : ℝ => Real.cos t - ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
          refine Real.continuous_cos.sub ?_
          exact continuous_finsetSum _ (fun k _ => by fun_prop)
        have hcont_p : Continuous (fun t : ℝ =>
            t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) := by fun_prop
        have h1 := le_of_exists_hasDerivAt_nonpos hy (hcont_c.sub hcont_p).continuousOn
          (fun t ht => by
            have hsin_b := (ih t (le_of_lt ht.1)).2
            have hd := ((Real.hasDerivAt_cos t).sub (hcos_sum_deriv t)).sub (hpow_deriv t)
            refine ⟨_, hd, ?_⟩
            have hab := abs_le.mp hsin_b
            linarith)
        have h2 := le_of_exists_hasDerivAt_nonpos hy (hcont_c.neg.sub hcont_p).continuousOn
          (fun t ht => by
            have hsin_b := (ih t (le_of_lt ht.1)).2
            have hd := ((Real.hasDerivAt_cos t).sub (hcos_sum_deriv t)).neg.sub (hpow_deriv t)
            refine ⟨_, hd, ?_⟩
            have hab := abs_le.mp hsin_b
            linarith)
        simp only [Pi.sub_apply, Pi.neg_apply, Real.cos_zero, hcos_at0, sub_self, neg_zero,
          zero_pow (by omega : 2 * (n + 1) ≠ 0), zero_div] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨hcos_bound x hx, ?_⟩
      have hsin_sum_deriv : ∀ t : ℝ,
          HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
            (∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) t := by
        intro t
        have hterm : ∀ k ∈ Finset.range (n + 1),
            HasDerivAt (fun t : ℝ =>
              (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
              ((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) t := by
          intro k _
          have hp := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const
            (((2 * k + 1).factorial : ℝ))
          convert hp using 1
          have hfac : ((2 * k + 1).factorial : ℝ) =
              ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ (2 * k)
          have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
          rw [hfac, Nat.add_sub_cancel]
          field_simp [hne1, hne2]
        exact HasDerivAt.fun_sum hterm
      have hpow_deriv2 : ∀ t : ℝ,
          HasDerivAt (fun t : ℝ => t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))
            (t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) t := by
        intro t
        have hp := (hasDerivAt_pow (2 * (n + 1) + 1) t).div_const
          (((2 * (n + 1) + 1).factorial : ℝ))
        convert hp using 1
        have hfac : ((2 * (n + 1) + 1).factorial : ℝ) =
            ((2 * (n + 1) + 1 : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (2 * (n + 1))
        have hne1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * (n + 1)).factorial : ℝ) ≠ 0 := by positivity
        rw [hfac, Nat.add_sub_cancel]
        field_simp [hne1, hne2]
      have hcont_s : Continuous (fun t : ℝ => Real.sin t - ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
        refine Real.continuous_sin.sub ?_
        exact continuous_finsetSum _ (fun k _ => by fun_prop)
      have hcont_p2 : Continuous (fun t : ℝ =>
          t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)) := by fun_prop
      have h1 := le_of_exists_hasDerivAt_nonpos hx (hcont_s.sub hcont_p2).continuousOn
        (fun t ht => by
          have hcb := abs_le.mp (hcos_bound t (le_of_lt ht.1))
          have hd := ((Real.hasDerivAt_sin t).sub (hsin_sum_deriv t)).sub (hpow_deriv2 t)
          exact ⟨_, hd, by linarith⟩)
      have h2 := le_of_exists_hasDerivAt_nonpos hx (hcont_s.neg.sub hcont_p2).continuousOn
        (fun t ht => by
          have hcb := abs_le.mp (hcos_bound t (le_of_lt ht.1))
          have hd := ((Real.hasDerivAt_sin t).sub (hsin_sum_deriv t)).neg.sub (hpow_deriv2 t)
          exact ⟨_, hd, by linarith⟩)
      have hsin_at0 : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
      simp only [Pi.sub_apply, Pi.neg_apply, Real.sin_zero, hsin_at0, sub_self, neg_zero,
        zero_pow (by omega : 2 * (n + 1) + 1 ≠ 0), zero_div] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sin_cos_taylor_bound (n : ℕ) (x : ℝ) :
    |Real.cos x - ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      |x| ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
    |Real.sin x - ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact sin_cos_taylor_bound_nonneg n x hx
  · have hnx : 0 ≤ -x := by linarith
    have hb := sin_cos_taylor_bound_nonneg n (-x) hnx
    rw [abs_of_neg (lt_of_not_ge hx)]
    refine ⟨?_, ?_⟩
    · have hc := hb.1
      rw [Real.cos_neg] at hc
      have hsum : (∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (-x) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
          ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [pow_mul, neg_sq, ← pow_mul]
      simpa [hsum] using hc
    · have hs := hb.2
      rw [Real.sin_neg] at hs
      have hsum : (∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (-x) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
          -(∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
        ring
      rw [hsum] at hs
      have heq : |-Real.sin x - -(∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))| =
          |Real.sin x - ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| := by
        rw [← abs_neg]
        congr 1
        ring
      rwa [heq] at hs

private lemma cosh_sinh_tau_bounds :
    Real.cosh (1 / 20 : ℝ) ≤ toRealQ30 coshTauQ30 ∧
    Real.sinh (1 / 20 : ℝ) ≤ toRealQ30 sinhTauQ30 ∧
    Real.cosh (1 / 20 : ℝ) - 1 ≤ toRealQ30 coshTauMinus1Q30 := by
  have hexp_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp x ≤ 2 := by
    intro x hx hx2
    have h1 := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ => (1 - t) * Real.exp t)).continuousOn
      (fun t ht => by
        have hd : HasDerivAt (fun t : ℝ => (1 - t) * Real.exp t) (-t * Real.exp t) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul
            (Real.hasDerivAt_exp t) using 1
          simp only [Pi.sub_apply]
          ring
        refine ⟨_, hd, ?_⟩
        have he : 0 < Real.exp t := Real.exp_pos t
        nlinarith [ht.1])
    simp only [sub_zero, Real.exp_zero, mul_one] at h1
    nlinarith
  have hcosh0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.cosh x ≤ 3 / 2 := by
    intro x hx hx2
    rw [Real.cosh_eq]
    have h1 := hexp_le x hx hx2
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hsinh1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.sinh x ≤ (3 / 2) * x := by
    intro x hx hx2
    have h := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ => Real.sinh t - (3 / 2) * t)).continuousOn
      (fun t ht => ⟨Real.cosh t - 3 / 2,
        (Real.hasDerivAt_sinh t).sub (by simpa using (hasDerivAt_id' t).const_mul (3 / 2 : ℝ)),
        by have := hcosh0 t (le_of_lt ht.1) (le_trans (le_of_lt ht.2) hx2); linarith⟩)
    simp only [Real.sinh_zero, mul_zero, sub_zero] at h
    linarith
  have hcosh2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.cosh x ≤ 1 + (3 / 4) * x ^ 2 := by
    intro x hx hx2
    have h := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ => Real.cosh t - (1 + (3 / 4) * t ^ 2))).continuousOn
      (fun t ht => by
        have hd : HasDerivAt (fun t : ℝ => Real.cosh t - (1 + (3 / 4) * t ^ 2))
            (Real.sinh t - (3 / 2) * t) t := by
          have hp : HasDerivAt (fun t : ℝ => 1 + (3 / 4) * t ^ 2) ((3 / 2) * t) t := by
            convert (hasDerivAt_const t (1 : ℝ)).add
              ((hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ)) using 1
            norm_num; ring
          exact (Real.hasDerivAt_cosh t).sub hp
        exact ⟨_, hd, by
          have := hsinh1 t (le_of_lt ht.1) (le_trans (le_of_lt ht.2) hx2); linarith⟩)
    simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, sub_self] at h
    linarith
  have hsinh3 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.sinh x ≤ x + (1 / 4) * x ^ 3 := by
    intro x hx hx2
    have h := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ => Real.sinh t - (t + (1 / 4) * t ^ 3))).continuousOn
      (fun t ht => by
        have hd : HasDerivAt (fun t : ℝ => Real.sinh t - (t + (1 / 4) * t ^ 3))
            (Real.cosh t - (1 + (3 / 4) * t ^ 2)) t := by
          have hp : HasDerivAt (fun t : ℝ => t + (1 / 4) * t ^ 3) (1 + (3 / 4) * t ^ 2) t := by
            convert (hasDerivAt_id' t).add
              ((hasDerivAt_pow 3 t).const_mul (1 / 4 : ℝ)) using 1
            norm_num; ring
          exact (Real.hasDerivAt_sinh t).sub hp
        exact ⟨_, hd, by
          have := hcosh2 t (le_of_lt ht.1) (le_trans (le_of_lt ht.2) hx2); linarith⟩)
    simp only [Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, sub_self] at h
    linarith
  have hcosh4 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      Real.cosh x ≤ 1 + x ^ 2 / 2 + (1 / 16) * x ^ 4 := by
    intro x hx hx2
    have h := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ =>
        Real.cosh t - (1 + t ^ 2 / 2 + (1 / 16) * t ^ 4))).continuousOn
      (fun t ht => by
        have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 2 + (1 / 16) * t ^ 4)
            (t + (1 / 4) * t ^ 3) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).const_mul (1 / 16 : ℝ)) using 1
          norm_num; ring
        exact ⟨_, (Real.hasDerivAt_cosh t).sub hp, by
          have := hsinh3 t (le_of_lt ht.1) (le_trans (le_of_lt ht.2) hx2); linarith⟩)
    simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, add_zero, sub_self] at h
    linarith
  have hsinh5 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      Real.sinh x ≤ x + x ^ 3 / 6 + (1 / 80) * x ^ 5 := by
    intro x hx hx2
    have h := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ =>
        Real.sinh t - (t + t ^ 3 / 6 + (1 / 80) * t ^ 5))).continuousOn
      (fun t ht => by
        have hp : HasDerivAt (fun t : ℝ => t + t ^ 3 / 6 + (1 / 80) * t ^ 5)
            (1 + t ^ 2 / 2 + (1 / 16) * t ^ 4) t := by
          convert ((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).const_mul (1 / 80 : ℝ)) using 1
          norm_num; ring
        exact ⟨_, (Real.hasDerivAt_sinh t).sub hp, by
          have := hcosh4 t (le_of_lt ht.1) (le_trans (le_of_lt ht.2) hx2); linarith⟩)
    simp only [Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, add_zero, sub_self] at h
    linarith
  have hcosh6 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 24 + (1 / 480) * x ^ 6 := by
    intro x hx hx2
    have h := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ =>
        Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24 + (1 / 480) * t ^ 6))).continuousOn
      (fun t ht => by
        have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 2 + t ^ 4 / 24 + (1 / 480) * t ^ 6)
            (t + t ^ 3 / 6 + (1 / 80) * t ^ 5) t := by
          convert (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).add
            ((hasDerivAt_pow 6 t).const_mul (1 / 480 : ℝ)) using 1
          norm_num; ring
        exact ⟨_, (Real.hasDerivAt_cosh t).sub hp, by
          have := hsinh5 t (le_of_lt ht.1) (le_trans (le_of_lt ht.2) hx2); linarith⟩)
    simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, add_zero, sub_self] at h
    linarith
  have hsinh7 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      Real.sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 120 + (1 / 3360) * x ^ 7 := by
    intro x hx hx2
    have h := le_of_exists_hasDerivAt_nonpos hx
      (by fun_prop : Continuous (fun t : ℝ =>
        Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120 + (1 / 3360) * t ^ 7))).continuousOn
      (fun t ht => by
        have hp : HasDerivAt (fun t : ℝ => t + t ^ 3 / 6 + t ^ 5 / 120 + (1 / 3360) * t ^ 7)
            (1 + t ^ 2 / 2 + t ^ 4 / 24 + (1 / 480) * t ^ 6) t := by
          convert (((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).add
            ((hasDerivAt_pow 7 t).const_mul (1 / 3360 : ℝ)) using 1
          norm_num; ring
        exact ⟨_, (Real.hasDerivAt_sinh t).sub hp, by
          have := hcosh6 t (le_of_lt ht.1) (le_trans (le_of_lt ht.2) hx2); linarith⟩)
    simp only [Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, add_zero, sub_self] at h
    linarith
  have hc := hcosh6 (1 / 20) (by norm_num) (by norm_num)
  have hs := hsinh7 (1 / 20) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold toRealQ30 coshTauQ30 q30Scale
    norm_num at hc ⊢
    linarith
  · unfold toRealQ30 sinhTauQ30 q30Scale
    norm_num at hs ⊢
    linarith
  · unfold toRealQ30 coshTauMinus1Q30 q30Scale
    norm_num at hc ⊢
    linarith

private lemma pendulum_gronwall_poly_barrier
    (eθ eω : ℝ → ℝ) (t₀ τ rθ rω M C C' : ℝ)
    (hInitθ : |eθ t₀| ≤ rθ)
    (hInitω : |eω t₀| ≤ rω)
    (hDom : ∀ s : ℝ, 0 ≤ s → s ≤ τ → C * s ^ 3 / 6 ≤ C' * (s ^ 3 / 6 - s ^ 5 / 120))
    (hContθ : ContinuousOn eθ (Set.Icc t₀ (t₀ + τ)))
    (hContω : ContinuousOn eω (Set.Icc t₀ (t₀ + τ)))
    (hDeriv : ∀ t ∈ Set.Ioo t₀ (t₀ + τ),
      HasDerivAt eθ (eω t) t ∧
      ∃ b : ℝ, HasDerivAt eω b t ∧ |b| ≤ |eθ t| + M + C * (t - t₀) ^ 3 / 6) :
    ∀ t ∈ Set.Icc t₀ (t₀ + τ),
      |eθ t| ≤
        rθ * Real.cosh (t - t₀) + rω * Real.sinh (t - t₀) +
          M * (Real.cosh (t - t₀) - 1) + C' * (t - t₀) ^ 5 / 120 ∧
      |eω t| ≤
        rθ * Real.sinh (t - t₀) + rω * Real.cosh (t - t₀) +
          M * Real.sinh (t - t₀) + C' * (t - t₀) ^ 4 / 24 := by
  have hstrict : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc t₀ (t₀ + τ),
      |eθ t| <
        (rθ + ε) * Real.cosh (t - t₀) + (rω + ε) * Real.sinh (t - t₀) +
          (M + ε) * (Real.cosh (t - t₀) - 1) + C' * (t - t₀) ^ 5 / 120 ∧
      |eω t| <
        (rθ + ε) * Real.sinh (t - t₀) + (rω + ε) * Real.cosh (t - t₀) +
          (M + ε) * Real.sinh (t - t₀) + C' * (t - t₀) ^ 4 / 24 := by
    intro ε hε
    let Bθ : ℝ → ℝ := fun t =>
      (rθ + ε) * Real.cosh (t - t₀) + (rω + ε) * Real.sinh (t - t₀) +
        (M + ε) * (Real.cosh (t - t₀) - 1) + C' * (t - t₀) ^ 5 / 120
    let Bω : ℝ → ℝ := fun t =>
      (rθ + ε) * Real.sinh (t - t₀) + (rω + ε) * Real.cosh (t - t₀) +
        (M + ε) * Real.sinh (t - t₀) + C' * (t - t₀) ^ 4 / 24
    have hBθ_cont : Continuous Bθ := by
      unfold Bθ
      fun_prop
    have hBω_cont : Continuous Bω := by
      unfold Bω
      fun_prop
    have hBθ_deriv : ∀ t : ℝ, HasDerivAt Bθ (Bω t) t := by
      intro t
      have hsub : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have hc : HasDerivAt (fun t : ℝ => Real.cosh (t - t₀)) (Real.sinh (t - t₀)) t := by
        simpa using hsub.cosh
      have hs : HasDerivAt (fun t : ℝ => Real.sinh (t - t₀)) (Real.cosh (t - t₀)) t := by
        simpa using hsub.sinh
      have hp5 : HasDerivAt (fun t : ℝ => C' * (t - t₀) ^ 5 / 120)
          (C' * (t - t₀) ^ 4 / 24) t := by
        have h1 := ((hsub.pow 5).const_mul C').div_const 120
        convert h1 using 1
        norm_num; ring
      have hsum := ((hc.const_mul (rθ + ε)).add (hs.const_mul (rω + ε))).add
        ((hc.sub_const (1 : ℝ)).const_mul (M + ε))
      exact hsum.add hp5
    have hBω_deriv : ∀ t : ℝ,
        HasDerivAt Bω (Bθ t + (M + ε) + C' * ((t - t₀) ^ 3 / 6 - (t - t₀) ^ 5 / 120)) t := by
      intro t
      have hsub : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have hc : HasDerivAt (fun t : ℝ => Real.cosh (t - t₀)) (Real.sinh (t - t₀)) t := by
        simpa using hsub.cosh
      have hs : HasDerivAt (fun t : ℝ => Real.sinh (t - t₀)) (Real.cosh (t - t₀)) t := by
        simpa using hsub.sinh
      have hp4 : HasDerivAt (fun t : ℝ => C' * (t - t₀) ^ 4 / 24)
          (C' * (t - t₀) ^ 3 / 6) t := by
        have h1 := ((hsub.pow 4).const_mul C').div_const 24
        convert h1 using 1
        norm_num; ring
      have hsum := ((hs.const_mul (rθ + ε)).add (hc.const_mul (rω + ε))).add
        (hs.const_mul (M + ε))
      convert hsum.add hp4 using 1
      dsimp [Bθ]
      ring
    let S : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + τ) | Bθ t ≤ |eθ t| ∨ Bω t ≤ |eω t|}
    have hS_empty : S = ∅ := by
      by_contra hne
      have hne' : S.Nonempty := Set.ne_empty_iff_nonempty.mp hne
      let g : ℝ → ℝ := fun t => max (|eθ t| - Bθ t) (|eω t| - Bω t)
      have hg_cont : ContinuousOn g (Set.Icc t₀ (t₀ + τ)) :=
        ContinuousOn.sup (hContθ.abs.sub hBθ_cont.continuousOn)
          (hContω.abs.sub hBω_cont.continuousOn)
      have hS_eq : S = Set.Icc t₀ (t₀ + τ) ∩ g ⁻¹' Set.Ici 0 := by
        ext t
        simp only [S, g, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
          le_max_iff, sub_nonneg]
      have hS_closed : IsClosed S := by
        rw [hS_eq]
        exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_compact : IsCompact S :=
        isCompact_Icc.of_isClosed_subset hS_closed (fun t ht => ht.1)
      obtain ⟨tStar, htStar_mem, htStar_min⟩ := hS_compact.exists_isLeast hne'
      have ht0_not_mem : t₀ ∉ S := by
        intro ht0
        have hBθ0 : Bθ t₀ = rθ + ε := by simp [Bθ]
        have hBω0 : Bω t₀ = rω + ε := by simp [Bω]
        rcases ht0.2 with h1 | h2 <;> linarith
      have ht0_lt : t₀ < tStar :=
        lt_of_le_of_ne htStar_mem.1.1 (fun h => ht0_not_mem (h ▸ htStar_mem))
      have hsub_Icc : Set.Icc t₀ tStar ⊆ Set.Icc t₀ (t₀ + τ) :=
        Set.Icc_subset_Icc_right htStar_mem.1.2
      have hbelow : ∀ t ∈ Set.Ioo t₀ tStar, |eθ t| < Bθ t ∧ |eω t| < Bω t := by
        intro t ht
        have ht_not : t ∉ S := fun hm => not_le_of_gt ht.2 (htStar_min hm)
        have ht_icc : t ∈ Set.Icc t₀ (t₀ + τ) := hsub_Icc ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hnot_or : ¬ (Bθ t ≤ |eθ t| ∨ Bω t ≤ |eω t|) := fun h => ht_not ⟨ht_icc, h⟩
        push Not at hnot_or
        exact hnot_or
      have hθ_pos : eθ tStar - Bθ tStar ≤ eθ t₀ - Bθ t₀ :=
        le_of_exists_hasDerivAt_nonpos (le_of_lt ht0_lt)
          ((hContθ.mono hsub_Icc).sub hBθ_cont.continuousOn)
          (fun t ht => by
            have ht_ioo : t ∈ Set.Ioo t₀ (t₀ + τ) := ⟨ht.1, lt_of_lt_of_le ht.2 htStar_mem.1.2⟩
            have hlt := (hbelow t ht).2
            have hab := abs_lt.mp hlt
            exact ⟨eω t - Bω t, (hDeriv t ht_ioo).1.sub (hBθ_deriv t), by linarith⟩)
      have hθ_neg : -eθ tStar - Bθ tStar ≤ -eθ t₀ - Bθ t₀ :=
        le_of_exists_hasDerivAt_nonpos (le_of_lt ht0_lt)
          ((hContθ.mono hsub_Icc).neg.sub hBθ_cont.continuousOn)
          (fun t ht => by
            have ht_ioo : t ∈ Set.Ioo t₀ (t₀ + τ) := ⟨ht.1, lt_of_lt_of_le ht.2 htStar_mem.1.2⟩
            have hlt := (hbelow t ht).2
            have hab := abs_lt.mp hlt
            exact ⟨-eω t - Bω t, (hDeriv t ht_ioo).1.neg.sub (hBθ_deriv t), by linarith⟩)
      have hω_pos : eω tStar - Bω tStar ≤ eω t₀ - Bω t₀ :=
        le_of_exists_hasDerivAt_nonpos (le_of_lt ht0_lt)
          ((hContω.mono hsub_Icc).sub hBω_cont.continuousOn)
          (fun t ht => by
            have ht_ioo : t ∈ Set.Ioo t₀ (t₀ + τ) := ⟨ht.1, lt_of_lt_of_le ht.2 htStar_mem.1.2⟩
            have hlt := (hbelow t ht).1
            obtain ⟨_, b, hb, hb_le⟩ := hDeriv t ht_ioo
            have hdom := hDom (t - t₀) (by linarith [ht.1]) (by linarith [ht_ioo.2])
            have hab := abs_le.mp hb_le
            exact ⟨_, hb.sub (hBω_deriv t), by linarith⟩)
      have hω_neg : -eω tStar - Bω tStar ≤ -eω t₀ - Bω t₀ :=
        le_of_exists_hasDerivAt_nonpos (le_of_lt ht0_lt)
          ((hContω.mono hsub_Icc).neg.sub hBω_cont.continuousOn)
          (fun t ht => by
            have ht_ioo : t ∈ Set.Ioo t₀ (t₀ + τ) := ⟨ht.1, lt_of_lt_of_le ht.2 htStar_mem.1.2⟩
            have hlt := (hbelow t ht).1
            obtain ⟨_, b, hb, hb_le⟩ := hDeriv t ht_ioo
            have hdom := hDom (t - t₀) (by linarith [ht.1]) (by linarith [ht_ioo.2])
            have hab := abs_le.mp hb_le
            exact ⟨_, hb.neg.sub (hBω_deriv t), by linarith⟩)
      have hBθ0 : Bθ t₀ = rθ + ε := by simp [Bθ]
      have hBω0 : Bω t₀ = rω + ε := by simp [Bω]
      have hInitθ' := abs_le.mp hInitθ
      have hInitω' := abs_le.mp hInitω
      have hltθ : |eθ tStar| < Bθ tStar := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hltω : |eω tStar| < Bω tStar := abs_lt.mpr ⟨by linarith, by linarith⟩
      rcases htStar_mem.2 with h1 | h2 <;> linarith
    intro t ht
    have ht_not : t ∉ S := by rw [hS_empty]; exact Set.notMem_empty t
    have hnot_or : ¬ (Bθ t ≤ |eθ t| ∨ Bω t ≤ |eω t|) := fun h => ht_not ⟨ht, h⟩
    push Not at hnot_or
    exact hnot_or
  intro t ht
  have hs0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
  have hcosh1 : 1 ≤ Real.cosh (t - t₀) := Real.one_le_cosh (t - t₀)
  have hsinh0 : 0 ≤ Real.sinh (t - t₀) := Real.sinh_nonneg_iff.mpr hs0
  refine ⟨?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    let coeff : ℝ := 2 * Real.cosh (t - t₀) + Real.sinh (t - t₀) - 1
    have hcoeff_pos : 0 < coeff := by dsimp [coeff]; linarith
    let ε : ℝ := (|eθ t| - (rθ * Real.cosh (t - t₀) + rω * Real.sinh (t - t₀) +
        M * (Real.cosh (t - t₀) - 1) + C' * (t - t₀) ^ 5 / 120)) / (2 * coeff)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by linarith)
    have hs := (hstrict ε hε_pos t ht).1
    have hmul : ε * coeff = (|eθ t| - (rθ * Real.cosh (t - t₀) + rω * Real.sinh (t - t₀) +
        M * (Real.cosh (t - t₀) - 1) + C' * (t - t₀) ^ 5 / 120)) / 2 := by
      dsimp [ε]
      field_simp [ne_of_gt hcoeff_pos]
    have hlin : (rθ + ε) * Real.cosh (t - t₀) + (rω + ε) * Real.sinh (t - t₀) +
        (M + ε) * (Real.cosh (t - t₀) - 1) + C' * (t - t₀) ^ 5 / 120 =
        (rθ * Real.cosh (t - t₀) + rω * Real.sinh (t - t₀) +
          M * (Real.cosh (t - t₀) - 1) + C' * (t - t₀) ^ 5 / 120) + ε * coeff := by
      dsimp [coeff]; ring
    linarith
  · by_contra hgt
    push Not at hgt
    let coeff : ℝ := Real.cosh (t - t₀) + 2 * Real.sinh (t - t₀)
    have hcoeff_pos : 0 < coeff := by dsimp [coeff]; linarith
    let ε : ℝ := (|eω t| - (rθ * Real.sinh (t - t₀) + rω * Real.cosh (t - t₀) +
        M * Real.sinh (t - t₀) + C' * (t - t₀) ^ 4 / 24)) / (2 * coeff)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by linarith)
    have hs := (hstrict ε hε_pos t ht).2
    have hmul : ε * coeff = (|eω t| - (rθ * Real.sinh (t - t₀) + rω * Real.cosh (t - t₀) +
        M * Real.sinh (t - t₀) + C' * (t - t₀) ^ 4 / 24)) / 2 := by
      dsimp [ε]
      field_simp [ne_of_gt hcoeff_pos]
    have hlin : (rθ + ε) * Real.sinh (t - t₀) + (rω + ε) * Real.cosh (t - t₀) +
        (M + ε) * Real.sinh (t - t₀) + C' * (t - t₀) ^ 4 / 24 =
        (rθ * Real.sinh (t - t₀) + rω * Real.cosh (t - t₀) +
          M * Real.sinh (t - t₀) + C' * (t - t₀) ^ 4 / 24) + ε * coeff := by
      dsimp [coeff]; ring
    linarith

private lemma fdivInt_real_bounds (a b : Int) (hb : 0 < b) :
    (fdivInt a b : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) < (fdivInt a b : ℝ) + 1 := by
  unfold fdivInt
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmod1 : 0 ≤ a % b := Int.emod_nonneg a (Int.ne_of_gt hb)
  have hmod2 : a % b < b := Int.emod_lt_of_pos a hb
  have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have hdivR : (b : ℝ) * ((a / b : Int) : ℝ) + ((a % b : Int) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdiv
  have hmod1R : (0 : ℝ) ≤ ((a % b : Int) : ℝ) := by exact_mod_cast hmod1
  have hmod2R : ((a % b : Int) : ℝ) < (b : ℝ) := by exact_mod_cast hmod2
  refine ⟨(le_div_iff₀ hb0).mpr (by nlinarith), (div_lt_iff₀ hb0).mpr (by nlinarith)⟩

private lemma cdivInt_real_bounds (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivInt a b : ℝ) ∧ (cdivInt a b : ℝ) < (a : ℝ) / (b : ℝ) + 1 := by
  unfold cdivInt
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 := fdivInt_real_bounds (a + b - 1) b hb
  unfold fdivInt at h1
  have hcast : ((a + b - 1 : Int) : ℝ) = (a : ℝ) + (b : ℝ) - 1 := by push_cast; ring
  rw [hcast] at h1
  have hle : (a : ℝ) ≤ (((a + b - 1) / b : Int) : ℝ) * (b : ℝ) := by
    have hmod2 : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
    have hdiv : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hge : a ≤ ((a + b - 1) / b) * b := by nlinarith
    exact_mod_cast hge
  refine ⟨(div_le_iff₀ hb0).mpr hle, ?_⟩
  have hle2 := (le_div_iff₀ hb0).mp h1.1
  have hlt2 : ((((a + b - 1) / b : Int) : ℝ) - 1) * (b : ℝ) < (a : ℝ) := by linarith
  have hlt3 := (lt_div_iff₀ hb0).mpr hlt2
  linarith

private lemma factNat_eq_factorial : ∀ n : ℕ, factNat n = n.factorial
  | 0 => rfl
  | n + 1 => by simp only [factNat, Nat.factorial_succ, factNat_eq_factorial n]

private lemma qabs_cast_real (q : ℚ) : ((qabs q : ℚ) : ℝ) = |(q : ℝ)| := by
  unfold qabs
  by_cases hq : q < 0
  · simp only [hq, ↓reduceIte, Rat.cast_neg]
    have hqR : (q : ℝ) < 0 := by exact_mod_cast hq
    exact (abs_of_neg hqR).symm
  · simp only [hq, ↓reduceIte]
    have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (not_lt.mp hq)
    exact (abs_of_nonneg hqR).symm

private lemma sinTaylor21Rat_cast (x : ℚ) :
    ((sinTaylor21Rat x : ℚ) : ℝ) =
      ∑ k ∈ Finset.range 11,
        (-1 : ℝ) ^ k * (x : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  unfold sinTaylor21Rat foldFin
  suffices ∀ (m : ℕ) (hm : m ≤ 11),
      ((foldFinAux (fun acc (k : Fin 11) =>
          let n := 2 * k.val + 1
          let term := x ^ n / (factNat n : ℚ)
          if k.val % 2 = 0 then acc + term else acc - term) m hm 0 : ℚ) : ℝ) =
        ∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ k * (x : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) from
    this 11 (Nat.le_refl 11)
  intro m
  induction m with
  | zero =>
    intro _
    simp [foldFinAux]
  | succ m ih =>
    intro hm
    simp only [foldFinAux, Finset.sum_range_succ]
    rw [← ih (Nat.le_of_succ_le hm)]
    by_cases hpar : m % 2 = 0
    · simp only [hpar, ↓reduceIte, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
        factNat_eq_factorial]
      have hpow : (-1 : ℝ) ^ m = 1 := by
        have hm2 : m = 2 * (m / 2) := by omega
        rw [hm2, pow_mul]; norm_num
      rw [hpow, one_mul]
    · simp only [hpar, ↓reduceIte, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
        factNat_eq_factorial]
      have hpow : (-1 : ℝ) ^ m = -1 := by
        have hm2 : m = 2 * (m / 2) + 1 := by omega
        rw [hm2, pow_succ, pow_mul]; norm_num
      rw [hpow]; ring

private lemma cosTaylor20Rat_cast (x : ℚ) :
    ((cosTaylor20Rat x : ℚ) : ℝ) =
      ∑ k ∈ Finset.range 11,
        (-1 : ℝ) ^ k * (x : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  unfold cosTaylor20Rat foldFin
  suffices ∀ (m : ℕ) (hm : m ≤ 11),
      ((foldFinAux (fun acc (k : Fin 11) =>
          let n := 2 * k.val
          let term := x ^ n / (factNat n : ℚ)
          if k.val % 2 = 0 then acc + term else acc - term) m hm 0 : ℚ) : ℝ) =
        ∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ k * (x : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) from
    this 11 (Nat.le_refl 11)
  intro m
  induction m with
  | zero =>
    intro _
    simp [foldFinAux]
  | succ m ih =>
    intro hm
    simp only [foldFinAux, Finset.sum_range_succ]
    rw [← ih (Nat.le_of_succ_le hm)]
    by_cases hpar : m % 2 = 0
    · simp only [hpar, ↓reduceIte, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
        factNat_eq_factorial]
      have hpow : (-1 : ℝ) ^ m = 1 := by
        have hm2 : m = 2 * (m / 2) := by omega
        rw [hm2, pow_mul]; norm_num
      rw [hpow, one_mul]
    · simp only [hpar, ↓reduceIte, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
        factNat_eq_factorial]
      have hpow : (-1 : ℝ) ^ m = -1 := by
        have hm2 : m = 2 * (m / 2) + 1 := by omega
        rw [hm2, pow_succ, pow_mul]; norm_num
      rw [hpow]; ring

private lemma trigTableValid_angleBin_err {mTrig : ℕ} {tbl : TrigTable mTrig}
    {entryTol ρθ θ : ℝ} {m : Fin mTrig}
    (hValid : TrigTableValid tbl entryTol)
    (hBin : AngleBinConsistent mTrig ρθ θ m) :
    |toRealQ411 (tbl.sinTab m) - Real.sin θ| ≤
      entryTol + trigBinHalfWidth mTrig + ρθ ∧
    |toRealQ411 (tbl.cosTab m) - Real.cos θ| ≤
      entryTol + trigBinHalfWidth mTrig + ρθ := by
  have hmR : (0 : ℝ) < (mTrig : ℝ) := by exact_mod_cast hValid.1
  obtain ⟨θHat, ⟨k1, hk1⟩, k2, hk2⟩ := hBin
  have hlow := (div_le_iff₀ hmR).mpr (by linarith [hk2.1] :
    Real.pi * (2 * (m.val : ℝ) - (mTrig : ℝ)) ≤
      (θHat - (k2 : ℝ) * (2 * Real.pi)) * (mTrig : ℝ))
  have hhigh := (le_div_iff₀ hmR).mpr (by linarith [hk2.2] :
    (θHat - (k2 : ℝ) * (2 * Real.pi)) * (mTrig : ℝ) ≤
      Real.pi * (2 * ((m.val : ℝ) + 1) - (mTrig : ℝ)))
  have hlo_eq : Real.pi * (2 * (m.val : ℝ) - (mTrig : ℝ)) / (mTrig : ℝ) =
      trigBinCenter mTrig m - trigBinHalfWidth mTrig := by
    unfold trigBinCenter trigBinHalfWidth
    field_simp [ne_of_gt hmR]; ring
  have hhi_eq : Real.pi * (2 * ((m.val : ℝ) + 1) - (mTrig : ℝ)) / (mTrig : ℝ) =
      trigBinCenter mTrig m + trigBinHalfWidth mTrig := by
    unfold trigBinCenter trigBinHalfWidth
    field_simp [ne_of_gt hmR]; ring
  have hbin_err : |trigBinCenter mTrig m - (θHat - (k2 : ℝ) * (2 * Real.pi))| ≤
      trigBinHalfWidth mTrig := abs_le.mpr ⟨by linarith, by linarith⟩
  let θWrap : ℝ := θ + ((k1 - k2 : Int) : ℝ) * (2 * Real.pi)
  have hwrap_err : |(θHat - (k2 : ℝ) * (2 * Real.pi)) - θWrap| ≤ ρθ := by
    have heq : (θHat - (k2 : ℝ) * (2 * Real.pi)) - θWrap =
        θHat - θ - (k1 : ℝ) * (2 * Real.pi) := by
      dsimp [θWrap]; push_cast; ring
    rw [heq]; exact hk1
  have htot_err : |trigBinCenter mTrig m - θWrap| ≤ trigBinHalfWidth mTrig + ρθ :=
    le_trans (abs_sub_le (trigBinCenter mTrig m) (θHat - (k2 : ℝ) * (2 * Real.pi)) θWrap)
      (add_le_add hbin_err hwrap_err)
  have hsin_wrap : Real.sin θWrap = Real.sin θ := Real.sin_add_int_mul_two_pi θ (k1 - k2)
  have hcos_wrap : Real.cos θWrap = Real.cos θ := Real.cos_add_int_mul_two_pi θ (k1 - k2)
  have hsin_lip : |Real.sin (trigBinCenter mTrig m) - Real.sin θ| ≤
      trigBinHalfWidth mTrig + ρθ := by
    rw [← hsin_wrap]
    exact le_trans (Real.abs_sin_sub_sin_le (trigBinCenter mTrig m) θWrap) htot_err
  have hcos_lip : |Real.cos (trigBinCenter mTrig m) - Real.cos θ| ≤
      trigBinHalfWidth mTrig + ρθ := by
    rw [← hcos_wrap]
    exact le_trans (Real.abs_cos_sub_cos_le (trigBinCenter mTrig m) θWrap) htot_err
  have htab := hValid.2 m
  refine ⟨?_, ?_⟩
  · have htri := abs_sub_le (toRealQ411 (tbl.sinTab m))
      (Real.sin (trigBinCenter mTrig m)) (Real.sin θ)
    linarith
  · have htri := abs_sub_le (toRealQ411 (tbl.cosTab m))
      (Real.cos (trigBinCenter mTrig m)) (Real.cos θ)
    linarith

theorem checkTrigTable_sound {mTrig : ℕ} (tbl : TrigTable mTrig) (hm : 0 < mTrig)
    (hChk : ∀ m : Fin mTrig, checkTrigTableEntry tbl m = true) :
    TrigTableValid tbl (1 / 4096 + 1 / 1000000) ∧
    ∀ (ρθ θ : ℝ) (m : Fin mTrig), AngleBinConsistent mTrig ρθ θ m →
      |toRealQ411 (tbl.sinTab m) - Real.sin θ| ≤
        1 / 4096 + 1 / 1000000 + trigBinHalfWidth mTrig + ρθ ∧
      |toRealQ411 (tbl.cosTab m) - Real.cos θ| ≤
        1 / 4096 + 1 / 1000000 + trigBinHalfWidth mTrig + ρθ := by
  have hValid : TrigTableValid tbl (1 / 4096 + 1 / 1000000) := by
    refine ⟨hm, fun m => ?_⟩
    have hcm := hChk m
    unfold checkTrigTableEntry at hcm
    simp only [decide_eq_true_eq] at hcm
    set alpha : ℚ := (2 * (m.val : ℚ) + 1) / (mTrig : ℚ) - 1
    set phiMid : ℚ := (31415925 / 10000000 : ℚ) * alpha
    set dPhi : ℚ := qabs alpha * (5 / 10000000 : ℚ)
    set remS : ℚ := qabs phiMid ^ 23 / (factNat 23 : ℚ)
    set remC : ℚ := qabs phiMid ^ 22 / (factNat 22 : ℚ)
    have hsinQ : ((qabs ((tbl.sinTab m : ℚ) / 2048 - sinTaylor21Rat phiMid) + remS + dPhi : ℚ) :
        ℝ) ≤ (((1 / 4096 + 1 / 1000000 : ℚ) : ℝ)) := by exact_mod_cast hcm.1
    have hcosQ : ((qabs ((tbl.cosTab m : ℚ) / 2048 - cosTaylor20Rat phiMid) + remC + dPhi : ℚ) :
        ℝ) ≤ (((1 / 4096 + 1 / 1000000 : ℚ) : ℝ)) := by exact_mod_cast hcm.2
    have hpi_err : |Real.pi - 31415925 / 10000000| ≤ 5 / 10000000 :=
      abs_le.mpr ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩
    have hphi_err : |trigBinCenter mTrig m - (phiMid : ℝ)| ≤ (dPhi : ℝ) := by
      have heq : trigBinCenter mTrig m - (phiMid : ℝ) =
          (alpha : ℝ) * (Real.pi - 31415925 / 10000000) := by
        unfold trigBinCenter; dsimp [phiMid, alpha]; push_cast; ring
      rw [heq, abs_mul]
      have hd : (dPhi : ℝ) = |(alpha : ℝ)| * (5 / 10000000 : ℝ) := by
        dsimp [dPhi]; rw [Rat.cast_mul, qabs_cast_real]; norm_num
      rw [hd]
      exact mul_le_mul_of_nonneg_left hpi_err (abs_nonneg _)
    have htay := sin_cos_taylor_bound 11 (phiMid : ℝ)
    have hremS_eq : (remS : ℝ) = |(phiMid : ℝ)| ^ (2 * 11 + 1) / ((2 * 11 + 1).factorial : ℝ) := by
      dsimp [remS]
      rw [Rat.cast_div, Rat.cast_pow, qabs_cast_real, Rat.cast_natCast, factNat_eq_factorial]
    have hremC_eq : (remC : ℝ) = |(phiMid : ℝ)| ^ (2 * 11) / ((2 * 11).factorial : ℝ) := by
      dsimp [remC]
      rw [Rat.cast_div, Rat.cast_pow, qabs_cast_real, Rat.cast_natCast, factNat_eq_factorial]
    have hs_lip : |Real.sin (phiMid : ℝ) - Real.sin (trigBinCenter mTrig m)| ≤ (dPhi : ℝ) := by
      rw [abs_sub_comm]
      exact le_trans (Real.abs_sin_sub_sin_le (trigBinCenter mTrig m) (phiMid : ℝ)) hphi_err
    have hc_lip : |Real.cos (phiMid : ℝ) - Real.cos (trigBinCenter mTrig m)| ≤ (dPhi : ℝ) := by
      rw [abs_sub_comm]
      exact le_trans (Real.abs_cos_sub_cos_le (trigBinCenter mTrig m) (phiMid : ℝ)) hphi_err
    have hs_tay : |(sinTaylor21Rat phiMid : ℝ) - Real.sin (phiMid : ℝ)| ≤ (remS : ℝ) := by
      rw [abs_sub_comm, sinTaylor21Rat_cast, hremS_eq]
      exact htay.2
    have hc_tay : |(cosTaylor20Rat phiMid : ℝ) - Real.cos (phiMid : ℝ)| ≤ (remC : ℝ) := by
      rw [abs_sub_comm, cosTaylor20Rat_cast, hremC_eq]
      exact htay.1
    have hs_tab : |toRealQ411 (tbl.sinTab m) - (sinTaylor21Rat phiMid : ℝ)| =
        ((qabs ((tbl.sinTab m : ℚ) / 2048 - sinTaylor21Rat phiMid) : ℚ) : ℝ) := by
      rw [qabs_cast_real]; unfold toRealQ411; push_cast; rfl
    have hc_tab : |toRealQ411 (tbl.cosTab m) - (cosTaylor20Rat phiMid : ℝ)| =
        ((qabs ((tbl.cosTab m : ℚ) / 2048 - cosTaylor20Rat phiMid) : ℚ) : ℝ) := by
      rw [qabs_cast_real]; unfold toRealQ411; push_cast; rfl
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hsinQ hcosQ
    refine ⟨?_, ?_⟩
    · have ht1 := abs_sub_le (toRealQ411 (tbl.sinTab m))
        (sinTaylor21Rat phiMid : ℝ) (Real.sin (trigBinCenter mTrig m))
      have ht2 := abs_sub_le (sinTaylor21Rat phiMid : ℝ)
        (Real.sin (phiMid : ℝ)) (Real.sin (trigBinCenter mTrig m))
      linarith
    · have ht1 := abs_sub_le (toRealQ411 (tbl.cosTab m))
        (cosTaylor20Rat phiMid : ℝ) (Real.cos (trigBinCenter mTrig m))
      have ht2 := abs_sub_le (cosTaylor20Rat phiMid : ℝ)
        (Real.cos (phiMid : ℝ)) (Real.cos (trigBinCenter mTrig m))
      linarith
  exact ⟨hValid, fun _ _ _ hBin => trigTableValid_angleBin_err hValid hBin⟩

private lemma foldFinAux_add_le {n : ℕ} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    ∀ (k : ℕ) (hk : k ≤ n) (a b : Int), a ≤ b →
      foldFinAux (fun acc i => acc + f i) k hk a ≤
        foldFinAux (fun acc i => acc + g i) k hk b
  | 0, _, _, _, hab => hab
  | k + 1, hk, a, b, hab => by
    simp only [foldFinAux]
    exact Int.add_le_add (foldFinAux_add_le h k (Nat.le_of_succ_le hk) a b hab) (h ⟨k, hk⟩)

private lemma sumFin_le_sumFin {n : ℕ} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g :=
  foldFinAux_add_le h n (Nat.le_refl n) 0 0 le_rfl

private lemma foldFinAux_add_shift {n : ℕ} (f : Fin n → Int) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : Int),
      foldFinAux (fun acc i => acc + f i) k hk a =
        a + foldFinAux (fun acc i => acc + f i) k hk 0
  | 0, _, a => by simp [foldFinAux]
  | k + 1, hk, a => by
    simp only [foldFinAux]
    rw [foldFinAux_add_shift f k (Nat.le_of_succ_le hk) a]
    omega

private lemma sumFin_sub {n : ℕ} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  unfold sumFin foldFin
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      foldFinAux (fun acc i => acc + (f i - g i)) k hk 0 =
        foldFinAux (fun acc i => acc + f i) k hk 0 -
          foldFinAux (fun acc i => acc + g i) k hk 0 from
    this n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; simp [foldFinAux]
  | succ k ih =>
    intro hk
    simp only [foldFinAux]
    rw [ih (Nat.le_of_succ_le hk)]
    omega

private lemma ibpTermLo_le (w lo hi x : Int) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ibpTermLo w lo hi ≤ w * x := by
  unfold ibpTermLo
  by_cases hw : 0 ≤ w
  · simp only [hw, ↓reduceIte]; nlinarith
  · simp only [hw, ↓reduceIte]; nlinarith

private lemma le_ibpTermHi (w lo hi x : Int) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    w * x ≤ ibpTermHi w lo hi := by
  unfold ibpTermHi
  by_cases hw : 0 ≤ w
  · simp only [hw, ↓reduceIte]; nlinarith
  · simp only [hw, ↓reduceIte]; nlinarith

private lemma fdivInt_mono {a b d : Int} (hd : 0 < d) (h : a ≤ b) :
    fdivInt a d ≤ fdivInt b d :=
  Int.ediv_le_ediv (by omega) h

private lemma q411BoxDiffLb_le {h1 h2 : ℕ} (net : Q411Net h1 h2)
    (box : InputBox3) (sQ cQ wQ : Int)
    (hs : box.sLo ≤ sQ ∧ sQ ≤ box.sHi)
    (hc : box.cLo ≤ cQ ∧ cQ ≤ box.cHi)
    (hw : box.wLo ≤ wQ ∧ wQ ≤ box.wHi) :
    ∀ j k : Fin 9,
      q411BoxDiffLb net box j k ≤
        evalQ411Logits net sQ cQ wQ j - evalQ411Logits net sQ cQ wQ k := by
  have hin : ∀ c : Fin 3,
      boxLoVec3 box c ≤ inputVec3 sQ cQ wQ c ∧ inputVec3 sQ cQ wQ c ≤ boxHiVec3 box c := by
    intro c
    unfold boxLoVec3 boxHiVec3 inputVec3
    by_cases h0 : c.val = 0
    · simp [h0, hs]
    · by_cases h1 : c.val = 1
      · simp [h1, hc]
      · simp [h0, h1, hw]
  have hz1 : ∀ r : Fin h1,
      q411BoxHidden1Lo net box r ≤ evalQ411Hidden1 net sQ cQ wQ r ∧
      evalQ411Hidden1 net sQ cQ wQ r ≤ q411BoxHidden1Hi net box r := by
    intro r
    unfold q411BoxHidden1Lo q411BoxHidden1Hi evalQ411Hidden1
    have hsumLo := sumFin_le_sumFin (fun c => ibpTermLo_le (net.w1 r c) _ _ _ (hin c).1 (hin c).2)
    have hsumHi := sumFin_le_sumFin (fun c => le_ibpTermHi (net.w1 r c) _ _ _ (hin c).1 (hin c).2)
    have hq : (0 : Int) < q411Scale := by decide
    refine ⟨max_le_max_left 0 (fdivInt_mono hq (by omega)),
      max_le_max_left 0 (fdivInt_mono hq (by omega))⟩
  have hz2 : ∀ r : Fin h2,
      q411BoxHidden2Lo net box r ≤ evalQ411Hidden2 net sQ cQ wQ r ∧
      evalQ411Hidden2 net sQ cQ wQ r ≤ q411BoxHidden2Hi net box r := by
    intro r
    unfold q411BoxHidden2Lo q411BoxHidden2Hi evalQ411Hidden2
    have hsumLo := sumFin_le_sumFin (fun c => ibpTermLo_le (net.w2 r c) _ _ _ (hz1 c).1 (hz1 c).2)
    have hsumHi := sumFin_le_sumFin (fun c => le_ibpTermHi (net.w2 r c) _ _ _ (hz1 c).1 (hz1 c).2)
    have hq : (0 : Int) < q411Scale := by decide
    refine ⟨max_le_max_left 0 (fdivInt_mono hq (by omega)),
      max_le_max_left 0 (fdivInt_mono hq (by omega))⟩
  intro j k
  unfold q411BoxDiffLb evalQ411Logits
  dsimp only
  have hdiff_sum :
      sumFin h2 (fun c => (net.w3 j c - net.w3 k c) * evalQ411Hidden2 net sQ cQ wQ c) =
      sumFin h2 (fun c => net.w3 j c * evalQ411Hidden2 net sQ cQ wQ c) -
      sumFin h2 (fun c => net.w3 k c * evalQ411Hidden2 net sQ cQ wQ c) := by
    have hcongr : (fun c => (net.w3 j c - net.w3 k c) * evalQ411Hidden2 net sQ cQ wQ c) =
        (fun c => net.w3 j c * evalQ411Hidden2 net sQ cQ wQ c -
          net.w3 k c * evalQ411Hidden2 net sQ cQ wQ c) := by
      funext c; ring
    rw [hcongr, sumFin_sub]
  have hsum := sumFin_le_sumFin (fun c =>
    ibpTermLo_le (net.w3 j c - net.w3 k c) _ _ _ (hz2 c).1 (hz2 c).2)
  have hbias : (net.b3 j - net.b3 k) * q411Scale =
      net.b3 j * q411Scale - net.b3 k * q411Scale := by ring
  omega

private lemma argmaxFin9_spec (y : Fin 9 → Int) :
    let k := argmaxFin9 y
    ∀ j : Fin 9, (j.val < k.val → y j < y k) ∧ (k.val ≤ j.val → y j ≤ y k) := by
  unfold argmaxFin9 foldFin
  suffices ∀ (m : ℕ) (hm : m ≤ 8),
      let b := foldFinAux (fun best (i : Fin 8) =>
        let cand : Fin 9 := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        if y best < y cand then cand else best) m hm ⟨0, Nat.zero_lt_succ 8⟩
      b.val ≤ m ∧ ∀ j : Fin 9, j.val ≤ m →
        (j.val < b.val → y j < y b) ∧ (b.val ≤ j.val → y j ≤ y b) by
    intro k j
    exact (this 8 (Nat.le_refl 8)).2 j (by have := j.isLt; omega)
  intro m
  induction m with
  | zero =>
    intro _
    simp only [foldFinAux, Fin.val_mk]
    refine ⟨le_rfl, fun j hj => ⟨fun hlt => by omega, fun _ => ?_⟩⟩
    have hj0 : j = ⟨0, Nat.zero_lt_succ 8⟩ := Fin.ext (by dsimp only; omega)
    rw [hj0]
  | succ m ih =>
    intro hm
    simp only [foldFinAux]
    set b := foldFinAux (fun best (i : Fin 8) =>
      let cand : Fin 9 := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      if y best < y cand then cand else best) m (Nat.le_of_succ_le hm) ⟨0, Nat.zero_lt_succ 8⟩
    have hb := ih (Nat.le_of_succ_le hm)
    set cand : Fin 9 := ⟨m + 1, Nat.succ_lt_succ hm⟩
    by_cases hlt : y b < y cand
    · simp only [hlt, ↓reduceIte]
      refine ⟨le_rfl, fun j hj => ⟨fun hjlt => ?_, fun hjge => ?_⟩⟩
      · have hjm : j.val ≤ m := by dsimp [cand] at hjlt; omega
        have hjb := hb.2 j hjm
        by_cases h1 : j.val < b.val
        · exact lt_trans (hjb.1 h1) hlt
        · exact lt_of_le_of_lt (hjb.2 (by omega)) hlt
      · have hjeq : j = cand := Fin.ext (by dsimp [cand] at hjge ⊢; omega)
        rw [hjeq]
    · simp only [hlt, ↓reduceIte]
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases hjm : j.val ≤ m
      · exact hb.2 j hjm
      · have hjeq : j = cand := Fin.ext (by dsimp [cand]; omega)
        rw [hjeq]
        refine ⟨fun h1 => by dsimp [cand] at h1; omega, fun _ => by omega⟩

private lemma foldFin_or_eq_false {n : ℕ} (f : Bool → Fin n → Bool) (p : Fin n → Bool)
    (hf : ∀ r i, f r i = (r || p i)) :
    foldFin n f false = false ↔ ∀ i : Fin n, p i = false := by
  unfold foldFin
  suffices ∀ (k : ℕ) (hk : k ≤ n) (init : Bool),
      foldFinAux f k hk init = false ↔
        init = false ∧ ∀ i : Fin n, i.val < k → p i = false by
    simpa using this n (Nat.le_refl n) false
  intro k
  induction k with
  | zero =>
    intro _ init
    simp [foldFinAux]
  | succ k ih =>
    intro hk init
    simp only [foldFinAux, hf, Bool.or_eq_false_iff, ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro ⟨⟨hi, hall⟩, hpk⟩
      refine ⟨hi, fun i hilt => ?_⟩
      by_cases hlt : i.val < k
      · exact hall i hlt
      · have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; exact hpk
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, fun i hilt => hall i (by omega)⟩, hall ⟨k, hk⟩ (by dsimp only; omega)⟩

private lemma cellInputBox_mem {mTrig nθ nω : ℕ} (tbl : TrigTable mTrig)
    (i : Fin nθ) (j : Fin nω) (θ ω : ℝ) (m : Fin mTrig) (wQ : Int)
    (hCell : InCell nθ nω i j θ ω)
    (hSens : SensorConsistent mTrig rhoTheta rhoOmega θ ω m wQ) :
    let box := cellInputBox tbl nθ nω i j
    box.sLo ≤ tbl.sinTab m ∧ tbl.sinTab m ≤ box.sHi ∧
    box.cLo ≤ tbl.cosTab m ∧ tbl.cosTab m ≤ box.cHi ∧
    box.wLo ≤ wQ ∧ wQ ≤ box.wHi := by
  have hm : 0 < mTrig := Nat.lt_of_le_of_lt (Nat.zero_le m.val) m.isLt
  have hnθ : 0 < nθ := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hnω : 0 < nω := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hmR : (0 : ℝ) < (mTrig : ℝ) := by exact_mod_cast hm
  have hnθR : (0 : ℝ) < (nθ : ℝ) := by exact_mod_cast hnθ
  have hnωR : (0 : ℝ) < (nω : ℝ) := by exact_mod_cast hnω
  have hpi_pos : 0 < Real.pi := by linarith [Real.pi_gt_d6]
  have hwBounds : wQMin nω j.val ≤ wQ ∧ wQ ≤ wQMax nω j.val := by
    have hvel := hCell.2
    have hvs := hSens.2
    unfold VelSensorConsistent toRealQ411 rhoOmega at hvs
    have hom : (0 : ℝ) < omegaMax := by unfold omegaMax; norm_num
    have hab := abs_le.mp hvs
    have hlo_w : omegaMax * (2 * (j.val : ℝ) - (nω : ℝ)) ≤ (nω : ℝ) * ω := hvel.1
    have hhi_w : (nω : ℝ) * ω ≤ omegaMax * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)) := hvel.2
    have hlo_q : (q411Scale * (2 * (j.val : Int) - (nω : Int)) : Int) / (nω : ℝ) - 1 ≤
        (wQ : ℝ) := by
      have h1 : 2048 * (2 * (j.val : ℝ) - (nω : ℝ)) ≤ (nω : ℝ) * ((wQ : ℝ) + 1) := by
        nlinarith [hab.2, hlo_w, hom]
      have h2 := (div_le_iff₀ hnωR).mpr (by linarith :
        2048 * (2 * (j.val : ℝ) - (nω : ℝ)) ≤ ((wQ : ℝ) + 1) * (nω : ℝ))
      unfold q411Scale; push_cast; linarith
    have hhi_q : (wQ : ℝ) ≤
        (q411Scale * (2 * ((j.val : Int) + 1) - (nω : Int)) : Int) / (nω : ℝ) + 1 := by
      have h1 : (nω : ℝ) * ((wQ : ℝ) - 1) ≤ 2048 * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)) := by
        nlinarith [hab.1, hhi_w, hom]
      have h2 := (le_div_iff₀ hnωR).mpr (by linarith :
        ((wQ : ℝ) - 1) * (nω : ℝ) ≤ 2048 * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)))
      unfold q411Scale; push_cast; linarith
    have hf := (fdivInt_real_bounds (q411Scale * (2 * (j.val : Int) - (nω : Int))) (nω : Int)
      (by exact_mod_cast hnω)).1
    have hc := (cdivInt_real_bounds (q411Scale * (2 * ((j.val : Int) + 1) - (nω : Int))) (nω : Int)
      (by exact_mod_cast hnω)).1
    have hloR : (wQMin nω j.val : ℝ) ≤ (wQ : ℝ) := by
      unfold wQMin; push_cast at hlo_q hf ⊢; linarith
    have hhiR : (wQ : ℝ) ≤ (wQMax nω j.val : ℝ) := by
      unfold wQMax; push_cast at hhi_q hc ⊢; linarith
    exact ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR⟩
  obtain ⟨k1, hk1⟩ := hCell.1
  obtain ⟨θHat, ⟨k2, hk2⟩, k3, hk3⟩ := hSens.1
  let kTot : Int := k1 + k2 - k3
  let p : Int := (m.val : Int) - kTot * (mTrig : Int)
  have hwrap : wrapMod mTrig hm p = m := by
    apply Fin.ext
    dsimp [wrapMod]
    have hp_eq : p = (m.val : Int) + (-kTot) * (mTrig : Int) := by dsimp [p]; ring
    have hmod : p.emod (mTrig : Int) = (m.val : Int) := by
      change p % (mTrig : Int) = (m.val : Int)
      rw [hp_eq, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by have := m.isLt; omega)
    rw [hmod]
    exact Int.toNat_natCast m.val
  have hpBounds : mCellLo mTrig nθ i.val ≤ p ∧ p ≤ mCellHi mTrig nθ i.val := by
    let u : ℝ := (θHat - (k3 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) - (kTot : ℝ) + 1 / 2
    have h2pi_pos : 0 < 2 * Real.pi := by linarith
    have hpu_lo : (p : ℝ) ≤ (mTrig : ℝ) * u := by
      have h1 : Real.pi * (2 * (m.val : ℝ) - (mTrig : ℝ)) ≤
          (mTrig : ℝ) * (θHat - (k3 : ℝ) * (2 * Real.pi)) := hk3.1
      have h2 := div_le_div_of_nonneg_right (by linarith :
        (m.val : ℝ) * (2 * Real.pi) - (mTrig : ℝ) * Real.pi ≤
          (mTrig : ℝ) * (θHat - (k3 : ℝ) * (2 * Real.pi))) (le_of_lt h2pi_pos)
      have heq : ((m.val : ℝ) * (2 * Real.pi) - (mTrig : ℝ) * Real.pi) / (2 * Real.pi) =
          (m.val : ℝ) - (mTrig : ℝ) / 2 := by field_simp [ne_of_gt hpi_pos]
      have heq2 : (mTrig : ℝ) * (θHat - (k3 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
          (mTrig : ℝ) * ((θHat - (k3 : ℝ) * (2 * Real.pi)) / (2 * Real.pi)) := by ring
      dsimp [p, u]; push_cast; linarith
    have hpu_hi : (mTrig : ℝ) * u ≤ (p : ℝ) + 1 := by
      have h1 : (mTrig : ℝ) * (θHat - (k3 : ℝ) * (2 * Real.pi)) ≤
          Real.pi * (2 * ((m.val : ℝ) + 1) - (mTrig : ℝ)) := hk3.2
      have h2 := div_le_div_of_nonneg_right (by linarith :
        (mTrig : ℝ) * (θHat - (k3 : ℝ) * (2 * Real.pi)) ≤
          ((m.val : ℝ) + 1) * (2 * Real.pi) - (mTrig : ℝ) * Real.pi) (le_of_lt h2pi_pos)
      have heq : (((m.val : ℝ) + 1) * (2 * Real.pi) - (mTrig : ℝ) * Real.pi) / (2 * Real.pi) =
          (m.val : ℝ) + 1 - (mTrig : ℝ) / 2 := by field_simp [ne_of_gt hpi_pos]
      have heq2 : (mTrig : ℝ) * (θHat - (k3 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
          (mTrig : ℝ) * ((θHat - (k3 : ℝ) * (2 * Real.pi)) / (2 * Real.pi)) := by ring
      dsimp [p, u]; push_cast; linarith
    have hu_split : u = ((θ - (k1 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) +
        (θHat - θ - (k2 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) := by
      dsimp [u, kTot]; push_cast; field_simp [ne_of_gt hpi_pos]; ring
    have hcell_lo : (i.val : ℝ) / (nθ : ℝ) ≤
        (θ - (k1 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2 := by
      have h1 := hk1.1
      have h2 : (i.val : ℝ) * (2 * Real.pi) ≤
          (nθ : ℝ) * (θ - (k1 : ℝ) * (2 * Real.pi) + Real.pi) := by linarith
      have hrhs : ((θ - (k1 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) *
          ((nθ : ℝ) * (2 * Real.pi)) =
          (nθ : ℝ) * (θ - (k1 : ℝ) * (2 * Real.pi) + Real.pi) := by
        field_simp [ne_of_gt hpi_pos]
      have h3 := (div_le_iff₀ (mul_pos hnθR h2pi_pos)).mpr (by linarith :
        (i.val : ℝ) * (2 * Real.pi) ≤
          ((θ - (k1 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) *
            ((nθ : ℝ) * (2 * Real.pi)))
      have heq : (i.val : ℝ) * (2 * Real.pi) / ((nθ : ℝ) * (2 * Real.pi)) =
          (i.val : ℝ) / (nθ : ℝ) := by field_simp [ne_of_gt hpi_pos, ne_of_gt hnθR]
      linarith
    have hcell_hi : (θ - (k1 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2 ≤
        ((i.val : ℝ) + 1) / (nθ : ℝ) := by
      have h1 := hk1.2
      have h2 : (nθ : ℝ) * (θ - (k1 : ℝ) * (2 * Real.pi) + Real.pi) ≤
          ((i.val : ℝ) + 1) * (2 * Real.pi) := by linarith
      have hlhs : ((θ - (k1 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) *
          ((nθ : ℝ) * (2 * Real.pi)) =
          (nθ : ℝ) * (θ - (k1 : ℝ) * (2 * Real.pi) + Real.pi) := by
        field_simp [ne_of_gt hpi_pos]
      have h3 := (le_div_iff₀ (mul_pos hnθR h2pi_pos)).mpr (by linarith :
        ((θ - (k1 : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) *
            ((nθ : ℝ) * (2 * Real.pi)) ≤ ((i.val : ℝ) + 1) * (2 * Real.pi))
      have heq : ((i.val : ℝ) + 1) * (2 * Real.pi) / ((nθ : ℝ) * (2 * Real.pi)) =
          ((i.val : ℝ) + 1) / (nθ : ℝ) := by field_simp [ne_of_gt hpi_pos, ne_of_gt hnθR]
      linarith
    have hrho_lt : |(θHat - θ - (k2 : ℝ) * (2 * Real.pi)) / (2 * Real.pi)| <
        15625 / 201061888 := by
      rw [abs_div, abs_of_pos h2pi_pos]
      have h1 : |θHat - θ - (k2 : ℝ) * (2 * Real.pi)| / (2 * Real.pi) ≤
          (1 / 2048 : ℝ) / (2 * Real.pi) := by
        unfold rhoTheta at hk2
        exact div_le_div_of_nonneg_right hk2 (le_of_lt h2pi_pos)
      have h2 : (1 / 2048 : ℝ) / (2 * Real.pi) < 15625 / 201061888 := by
        rw [div_lt_iff₀ h2pi_pos]
        linarith [Real.pi_gt_d6]
      exact lt_of_le_of_lt h1 h2
    have hrho_ab := abs_lt.mp hrho_lt
    have hu_lo : (i.val : ℝ) / (nθ : ℝ) - 15625 / 201061888 < u := by linarith
    have hu_hi : u < ((i.val : ℝ) + 1) / (nθ : ℝ) + 15625 / 201061888 := by linarith
    have hden_pos : (0 : Int) < (nθ : Int) * 201061888 := by omega
    have hlo_lt : (mCellLo mTrig nθ i.val : ℝ) < (p : ℝ) + 1 := by
      have hf := (fdivInt_real_bounds
        ((mTrig : Int) * ((i.val : Int) * 201061888 - (nθ : Int) * 15625))
        ((nθ : Int) * 201061888) hden_pos).1
      have hrat : (((mTrig : Int) * ((i.val : Int) * 201061888 - (nθ : Int) * 15625) : Int) : ℝ) /
          (((nθ : Int) * 201061888 : Int) : ℝ) =
          (mTrig : ℝ) * ((i.val : ℝ) / (nθ : ℝ) - 15625 / 201061888) := by
        push_cast; field_simp [ne_of_gt hnθR]
      have hmul := mul_lt_mul_of_pos_left hu_lo hmR
      unfold mCellLo; linarith
    have hhi_lt : (p : ℝ) < (mCellHi mTrig nθ i.val : ℝ) + 1 := by
      have hf := (fdivInt_real_bounds
        ((mTrig : Int) * (((i.val : Int) + 1) * 201061888 + (nθ : Int) * 15625))
        ((nθ : Int) * 201061888) hden_pos).2
      have hrat : (((mTrig : Int) * (((i.val : Int) + 1) * 201061888 + (nθ : Int) * 15625) :
          Int) : ℝ) / (((nθ : Int) * 201061888 : Int) : ℝ) =
          (mTrig : ℝ) * (((i.val : ℝ) + 1) / (nθ : ℝ) + 15625 / 201061888) := by
        push_cast; field_simp [ne_of_gt hnθR]
      have hmul := mul_lt_mul_of_pos_left hu_hi hmR
      unfold mCellHi; linarith
    have hlo_int : mCellLo mTrig nθ i.val < p + 1 := by exact_mod_cast hlo_lt
    have hhi_int : p < mCellHi mTrig nθ i.val + 1 := by exact_mod_cast hhi_lt
    exact ⟨by omega, by omega⟩
  dsimp only [cellInputBox]
  simp only [hm, ↓reduceDIte]
  set mLo := mCellLo mTrig nθ i.val
  set mHi := mCellHi mTrig nθ i.val
  set cnt := (mHi - mLo).toNat
  set sc0 : Int × Int × Int × Int :=
    (tbl.sinTab (wrapMod mTrig hm mLo), tbl.sinTab (wrapMod mTrig hm mLo),
     tbl.cosTab (wrapMod mTrig hm mLo), tbl.cosTab (wrapMod mTrig hm mLo))
  let step : Int × Int × Int × Int → Fin cnt → Int × Int × Int × Int := fun acc t =>
    let idx := wrapMod mTrig hm (mLo + (t.val : Int) + 1)
    let sv := tbl.sinTab idx
    let cv := tbl.cosTab idx
    (min acc.1 sv, max acc.2.1 sv, min acc.2.2.1 cv, max acc.2.2.2 cv)
  have hloop : ∀ (k : ℕ) (hk : k ≤ cnt) (d : ℕ), d ≤ k →
      let sc := foldFinAux step k hk sc0
      let idx := wrapMod mTrig hm (mLo + (d : Int))
      sc.1 ≤ tbl.sinTab idx ∧ tbl.sinTab idx ≤ sc.2.1 ∧
      sc.2.2.1 ≤ tbl.cosTab idx ∧ tbl.cosTab idx ≤ sc.2.2.2 := by
    intro k
    induction k with
    | zero =>
      intro _ d hd
      have hd0 : d = 0 := by omega
      subst hd0
      simp only [foldFinAux, sc0, Int.ofNat_zero, add_zero]
      exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    | succ k ih =>
      intro hk d hd
      simp only [foldFinAux, step]
      by_cases hdk : d ≤ k
      · have hprev := ih (Nat.le_of_succ_le hk) d hdk
        exact ⟨le_trans (min_le_left _ _) hprev.1, le_trans hprev.2.1 (le_max_left _ _),
          le_trans (min_le_left _ _) hprev.2.2.1, le_trans hprev.2.2.2 (le_max_left _ _)⟩
      · have hdeq : (d : Int) = (k : Int) + 1 := by omega
        have heq : mLo + (d : Int) = mLo + (k : Int) + 1 := by omega
        rw [heq]
        exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
  have hd_le : (p - mLo).toNat ≤ cnt := by
    dsimp [cnt]; omega
  have hpd : mLo + ((p - mLo).toNat : Int) = p := by omega
  have hres := hloop cnt (Nat.le_refl cnt) (p - mLo).toNat hd_le
  rw [hpd, hwrap] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, hwBounds.1, hwBounds.2⟩

theorem q411_box_ibp_cell_allowed_sound {h1 h2 mTrig nθ nω : ℕ}
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig)
    (allowed : Fin nθ → Fin nω → Fin 9 → Bool)
    (hBox : CellAllowedByBoxIbp net tbl allowed) :
    CellAllowedSound net tbl nθ nω rhoTheta rhoOmega allowed := by
  intro i j θ ω m wQ hCell hSens
  apply hBox i j
  have hmem := cellInputBox_mem tbl i j θ ω m wQ hCell hSens
  set box := cellInputBox tbl nθ nω i j
  set k := evalQ411Net net (tbl.sinTab m) (tbl.cosTab m) wQ
  have hdiff := q411BoxDiffLb_le net box (tbl.sinTab m) (tbl.cosTab m) wQ
    ⟨hmem.1, hmem.2.1⟩ ⟨hmem.2.2.1, hmem.2.2.2.1⟩ ⟨hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩
  have harg := argmaxFin9_spec (evalQ411Logits net (tbl.sinTab m) (tbl.cosTab m) wQ)
  unfold q411BoxIbpAllowed
  rw [Bool.not_eq_true']
  rw [foldFin_or_eq_false _ (fun j9 =>
    decide (j9.val < k.val ∧ 0 ≤ q411BoxDiffLb net box j9 k) ||
    decide (k.val < j9.val ∧ 0 < q411BoxDiffLb net box j9 k))
    (fun r j9 => Bool.or_assoc _ _ _)]
  intro j9
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  have hd := hdiff j9 k
  have hk_eq : k = argmaxFin9 (evalQ411Logits net (tbl.sinTab m) (tbl.cosTab m) wQ) := rfl
  have ha := harg j9
  rw [← hk_eq] at ha
  constructor
  · rintro ⟨hlt, hd0⟩
    have hstrict := ha.1 hlt
    omega
  · rintro ⟨hgt, hd0⟩
    have hle := ha.2 (le_of_lt hgt)
    omega

private lemma sumFin_two_mul_swap {p : ℕ} (f g : Fin (2 * p) → Int)
    (h : ∀ q : Fin p,
      let e : Fin (2 * p) := ⟨2 * q.val, by have := q.isLt; omega⟩
      let o : Fin (2 * p) := ⟨2 * q.val + 1, by have := q.isLt; omega⟩
      f e = g o ∧ f o = g e) :
    sumFin (2 * p) f = sumFin (2 * p) g := by
  unfold sumFin foldFin
  suffices ∀ (k : ℕ) (hk : 2 * k ≤ 2 * p),
      foldFinAux (fun acc i => acc + f i) (2 * k) hk 0 =
        foldFinAux (fun acc i => acc + g i) (2 * k) hk 0 from
    this p (Nat.le_refl (2 * p))
  intro k
  induction k with
  | zero => intro _; simp [foldFinAux]
  | succ k ih =>
    intro hk
    have hk_lt : k < p := by omega
    have hq := h ⟨k, hk_lt⟩
    dsimp only at hq
    change foldFinAux (fun acc i => acc + f i) ((2 * k + 1) + 1) hk 0 =
      foldFinAux (fun acc i => acc + g i) ((2 * k + 1) + 1) hk 0
    simp only [foldFinAux]
    rw [ih (by omega), hq.1, hq.2]
    omega

private lemma mirrorFin9_invol (k : Fin 9) : mirrorFin9 (mirrorFin9 k) = k := by
  apply Fin.ext
  dsimp [mirrorFin9]
  have hk := k.isLt
  omega

theorem q411_mirror_strict_allowed_sound {p1 p2 : ℕ} (net : Q411Net (2 * p1) (2 * p2))
    (box : InputBox3) (sQ cQ wQ : Int)
    (hMir : IsMirrorPairedNet net)
    (hs : (mirrorBox box).sLo ≤ sQ ∧ sQ ≤ (mirrorBox box).sHi)
    (hc : (mirrorBox box).cLo ≤ cQ ∧ cQ ≤ (mirrorBox box).cHi)
    (hw : (mirrorBox box).wLo ≤ wQ ∧ wQ ≤ (mirrorBox box).wHi) :
    q411BoxIbpStrictAllowed net box (mirrorFin9 (evalQ411Net net sQ cQ wQ)) = true := by
  have hmemS : box.sLo ≤ -sQ ∧ -sQ ≤ box.sHi := by dsimp [mirrorBox] at hs; omega
  have hmemC : box.cLo ≤ cQ ∧ cQ ≤ box.cHi := by dsimp [mirrorBox] at hc; omega
  have hmemW : box.wLo ≤ -wQ ∧ -wQ ≤ box.wHi := by dsimp [mirrorBox] at hw; omega
  have hz1_swap : ∀ q : Fin p1,
      let e : Fin (2 * p1) := ⟨2 * q.val, by have := q.isLt; omega⟩
      let o : Fin (2 * p1) := ⟨2 * q.val + 1, by have := q.isLt; omega⟩
      evalQ411Hidden1 net (-sQ) cQ (-wQ) e = evalQ411Hidden1 net sQ cQ wQ o ∧
      evalQ411Hidden1 net (-sQ) cQ (-wQ) o = evalQ411Hidden1 net sQ cQ wQ e := by
    intro q
    have hm1 := hMir.1 q
    dsimp only [evalQ411Hidden1, sumFin, foldFin, foldFinAux, inputVec3]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2]
    constructor <;> congr 2 <;> ring
  have hz2_swap : ∀ r : Fin p2,
      let er : Fin (2 * p2) := ⟨2 * r.val, by have := r.isLt; omega⟩
      let or_ : Fin (2 * p2) := ⟨2 * r.val + 1, by have := r.isLt; omega⟩
      evalQ411Hidden2 net (-sQ) cQ (-wQ) er = evalQ411Hidden2 net sQ cQ wQ or_ ∧
      evalQ411Hidden2 net (-sQ) cQ (-wQ) or_ = evalQ411Hidden2 net sQ cQ wQ er := by
    intro r
    have hsum1 : sumFin (2 * p1) (fun c =>
        net.w2 ⟨2 * r.val, by have := r.isLt; omega⟩ c *
          evalQ411Hidden1 net (-sQ) cQ (-wQ) c) =
      sumFin (2 * p1) (fun c =>
        net.w2 ⟨2 * r.val + 1, by have := r.isLt; omega⟩ c *
          evalQ411Hidden1 net sQ cQ wQ c) := by
      apply sumFin_two_mul_swap
      intro q
      have hm2 := (hMir.2.1 r).2 q
      have hz1 := hz1_swap q
      dsimp only
      rw [hz1.1, hz1.2, hm2.1, hm2.2]
      exact ⟨rfl, rfl⟩
    have hsum2 : sumFin (2 * p1) (fun c =>
        net.w2 ⟨2 * r.val + 1, by have := r.isLt; omega⟩ c *
          evalQ411Hidden1 net (-sQ) cQ (-wQ) c) =
      sumFin (2 * p1) (fun c =>
        net.w2 ⟨2 * r.val, by have := r.isLt; omega⟩ c *
          evalQ411Hidden1 net sQ cQ wQ c) := by
      apply sumFin_two_mul_swap
      intro q
      have hm2 := (hMir.2.1 r).2 q
      have hz1 := hz1_swap q
      dsimp only
      rw [hz1.1, hz1.2, hm2.1, hm2.2]
      exact ⟨rfl, rfl⟩
    have hb2 : net.b2 ⟨2 * r.val + 1, by have := r.isLt; omega⟩ =
        net.b2 ⟨2 * r.val, by have := r.isLt; omega⟩ := (hMir.2.1 r).1
    unfold evalQ411Hidden2
    dsimp only
    exact ⟨by rw [hsum1, hb2], by rw [hsum2, hb2]⟩
  have hlog : ∀ k : Fin 9,
      evalQ411Logits net (-sQ) cQ (-wQ) (mirrorFin9 k) =
        evalQ411Logits net sQ cQ wQ k := by
    intro k
    unfold evalQ411Logits
    dsimp only
    have hsum : sumFin (2 * p2) (fun c =>
        net.w3 (mirrorFin9 k) c * evalQ411Hidden2 net (-sQ) cQ (-wQ) c) =
      sumFin (2 * p2) (fun c =>
        net.w3 k c * evalQ411Hidden2 net sQ cQ wQ c) := by
      apply sumFin_two_mul_swap
      intro r
      have hm3 := (hMir.2.2 k).2 r
      have hz2 := hz2_swap r
      dsimp only
      rw [hz2.1, hz2.2, hm3.1, hm3.2]
      exact ⟨rfl, rfl⟩
    have hb3 := (hMir.2.2 k).1
    rw [hsum, hb3]
  set kStar := evalQ411Net net sQ cQ wQ
  have hdiff := q411BoxDiffLb_le net box (-sQ) cQ (-wQ) hmemS hmemC hmemW
  have harg := argmaxFin9_spec (evalQ411Logits net sQ cQ wQ)
  unfold q411BoxIbpStrictAllowed
  rw [Bool.not_eq_true']
  rw [foldFin_or_eq_false _ (fun j =>
    decide (j ≠ mirrorFin9 kStar ∧ 0 < q411BoxDiffLb net box j (mirrorFin9 kStar)))
    (fun _ _ => rfl)]
  intro j
  rw [decide_eq_false_iff_not]
  rintro ⟨_, hdpos⟩
  have hd := hdiff j (mirrorFin9 kStar)
  have hj_eq : evalQ411Logits net (-sQ) cQ (-wQ) j =
      evalQ411Logits net sQ cQ wQ (mirrorFin9 j) := by
    rw [← mirrorFin9_invol j, hlog (mirrorFin9 j), mirrorFin9_invol]
  have hk_eq : evalQ411Logits net (-sQ) cQ (-wQ) (mirrorFin9 kStar) =
      evalQ411Logits net sQ cQ wQ kStar := hlog kStar
  have ha := harg (mirrorFin9 j)
  have hkStar_eq : kStar = argmaxFin9 (evalQ411Logits net sQ cQ wQ) := rfl
  rw [← hkStar_eq] at ha
  have hle : evalQ411Logits net sQ cQ wQ (mirrorFin9 j) ≤
      evalQ411Logits net sQ cQ wQ kStar := by
    by_cases hlt : (mirrorFin9 j).val < kStar.val
    · exact le_of_lt (ha.1 hlt)
    · exact ha.2 (by omega)
  omega

theorem pendulum_gronwall_cosh_sinh_enclosure
    (θ ω θRef ωRef : ℝ → ℝ) (t₀ τ u rθ rω δ : ℝ)
    (hInitθ : |θ t₀ - θRef t₀| ≤ rθ)
    (hInitω : |ω t₀ - ωRef t₀| ≤ rω)
    (hOde : PendulumIntervalODE θ ω t₀ (t₀ + τ) u δ)
    (hContθRef : ContinuousOn θRef (Set.Icc t₀ (t₀ + τ)))
    (hContωRef : ContinuousOn ωRef (Set.Icc t₀ (t₀ + τ)))
    (hRef : ∀ t ∈ Set.Ioo t₀ (t₀ + τ),
      HasDerivAt θRef (ωRef t) t ∧
      HasDerivAt ωRef (Real.sin (θRef t) + u) t) :
    ∀ t ∈ Set.Icc t₀ (t₀ + τ),
      |θ t - θRef t| ≤
        rθ * Real.cosh (t - t₀) + rω * Real.sinh (t - t₀) +
          δ * (Real.cosh (t - t₀) - 1) ∧
      |ω t - ωRef t| ≤
        rθ * Real.sinh (t - t₀) + rω * Real.cosh (t - t₀) +
          δ * Real.sinh (t - t₀) := by
  intro t ht
  rcases lt_or_eq_of_le (le_trans ht.1 ht.2) with hτpos | hτzero
  · have hmain := pendulum_gronwall_poly_barrier (fun x => θ x - θRef x) (fun x => ω x - ωRef x)
      t₀ τ rθ rω δ 0 0 hInitθ hInitω
      (fun _ _ _ => by simp)
      (hOde.1.sub hContθRef) (hOde.2.1.sub hContωRef)
      (fun s hs => by
        obtain ⟨hdθ, a, hdω, ha⟩ := hOde.2.2 s hs
        obtain ⟨hdθr, hdωr⟩ := hRef s hs
        refine ⟨hdθ.sub hdθr, a - (Real.sin (θRef s) + u), hdω.sub hdωr, ?_⟩
        have hlip : |Real.sin (θ s) - Real.sin (θRef s)| ≤ |θ s - θRef s| :=
          Real.abs_sin_sub_sin_le (θ s) (θRef s)
        have hsplit : a - (Real.sin (θRef s) + u) =
            (a - (Real.sin (θ s) + u)) + (Real.sin (θ s) - Real.sin (θRef s)) := by ring
        have htri := abs_add_le (a - (Real.sin (θ s) + u)) (Real.sin (θ s) - Real.sin (θRef s))
        rw [← hsplit] at htri
        simp only [zero_mul, zero_div, add_zero]
        linarith)
      t ht
    simpa only [zero_mul, zero_div, add_zero] using hmain
  · have ht_eq : t = t₀ := by linarith [ht.1, ht.2]
    subst ht_eq
    simpa using And.intro hInitθ hInitω

private lemma tdivInt_real_err (a b : Int) (hb : 0 < b) :
    |(tdivInt a b : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 ∧
    |(tdivInt a b : ℝ)| ≤ |(a : ℝ)| / (b : ℝ) := by
  unfold tdivInt
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte, Int.cast_neg]
    have h1 := fdivInt_real_bounds (-a) b hb
    unfold fdivInt at h1
    have hna : 0 ≤ (-a) / b := Int.ediv_nonneg (by omega) (by omega)
    have hnaR : (0 : ℝ) ≤ (((-a) / b : Int) : ℝ) := by exact_mod_cast hna
    have haR : (a : ℝ) < 0 := by exact_mod_cast ha
    have hcast : ((-a : Int) : ℝ) = -(a : ℝ) := by push_cast; ring
    rw [hcast, neg_div] at h1
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_neg, abs_of_nonneg hnaR, abs_of_neg haR, neg_div]
    exact h1.1
  · simp only [ha, ↓reduceIte]
    have h1 := fdivInt_real_bounds a b hb
    unfold fdivInt at h1
    have ha0 : 0 ≤ a := by omega
    have hdiv0 : 0 ≤ a / b := Int.ediv_nonneg ha0 (by omega)
    have hdivR : (0 : ℝ) ≤ ((a / b : Int) : ℝ) := by exact_mod_cast hdiv0
    have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonneg hdivR, abs_of_nonneg haR]
    exact h1.1

private lemma q30Scale_pos : (0 : ℝ) < (q30Scale : ℝ) := by
  unfold q30Scale; norm_num

private lemma toRealQ30_mono {a b : Int} (h : a ≤ b) : toRealQ30 a ≤ toRealQ30 b := by
  unfold toRealQ30
  have hR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right hR (le_of_lt q30Scale_pos)

private lemma toRealQ30_nonneg {a : Int} (h : 0 ≤ a) : 0 ≤ toRealQ30 a := by
  unfold toRealQ30
  exact div_nonneg (by exact_mod_cast h) (le_of_lt q30Scale_pos)

private lemma toRealQ30_add (a b : Int) : toRealQ30 (a + b) = toRealQ30 a + toRealQ30 b := by
  unfold toRealQ30; push_cast; ring

private lemma toRealQ30_sub (a b : Int) : toRealQ30 (a - b) = toRealQ30 a - toRealQ30 b := by
  unfold toRealQ30; push_cast; ring

private lemma toRealQ30_neg (a : Int) : toRealQ30 (-a) = -toRealQ30 a := by
  unfold toRealQ30; push_cast; ring

private lemma toRealQ30_iabs (a : Int) : toRealQ30 (iabsInt a) = |toRealQ30 a| := by
  unfold iabsInt toRealQ30
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte, Int.cast_neg]
    have haR : (a : ℝ) < 0 := by exact_mod_cast ha
    rw [abs_of_neg (div_neg_of_neg_of_pos haR q30Scale_pos)]
    ring
  · simp only [ha, ↓reduceIte]
    have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
    rw [abs_of_nonneg (div_nonneg haR (le_of_lt q30Scale_pos))]

private lemma qmulQ30_err (a b : Int) :
    |toRealQ30 (qmulQ30 a b) - toRealQ30 a * toRealQ30 b| ≤ toRealQ30 1 ∧
    |toRealQ30 (qmulQ30 a b)| ≤ |toRealQ30 a| * |toRealQ30 b| := by
  unfold qmulQ30 toRealQ30
  have hQ : (0 : Int) < q30Scale := by decide
  have hQ0 : (0 : ℝ) < (q30Scale : ℝ) := q30Scale_pos
  have hQne : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
  have ht := tdivInt_real_err (a * b) q30Scale hQ
  refine ⟨?_, ?_⟩
  · have h1 : (tdivInt (a * b) q30Scale : ℝ) / (q30Scale : ℝ) -
        (a : ℝ) / (q30Scale : ℝ) * ((b : ℝ) / (q30Scale : ℝ)) =
        ((tdivInt (a * b) q30Scale : ℝ) - ((a * b : Int) : ℝ) / (q30Scale : ℝ)) /
          (q30Scale : ℝ) := by
      push_cast; field_simp [hQne]
    rw [h1, abs_div, abs_of_pos hQ0, Int.cast_one]
    exact div_le_div_of_nonneg_right ht.1 (le_of_lt hQ0)
  · rw [abs_div, abs_of_pos hQ0, abs_div, abs_of_pos hQ0, abs_div, abs_of_pos hQ0]
    have h2 : |(tdivInt (a * b) q30Scale : ℝ)| ≤ |((a * b : Int) : ℝ)| / (q30Scale : ℝ) := ht.2
    have h3 : |((a * b : Int) : ℝ)| = |(a : ℝ)| * |(b : ℝ)| := by push_cast; exact abs_mul _ _
    rw [h3] at h2
    calc |(tdivInt (a * b) q30Scale : ℝ)| / (q30Scale : ℝ)
        ≤ (|(a : ℝ)| * |(b : ℝ)| / (q30Scale : ℝ)) / (q30Scale : ℝ) :=
          div_le_div_of_nonneg_right h2 (le_of_lt hQ0)
      _ = |(a : ℝ)| / (q30Scale : ℝ) * (|(b : ℝ)| / (q30Scale : ℝ)) := by ring

private lemma pi_q30_bounds :
    toRealQ30 piLoQ30 < Real.pi ∧
    Real.pi < toRealQ30 piHiQ30 ∧
    |Real.pi - toRealQ30 piMidQ30| ≤ toRealQ30 piRadQ30 ∧
    |Real.pi / 2 - toRealQ30 halfPiQ30| ≤ toRealQ30 270 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  unfold toRealQ30 piLoQ30 piHiQ30 piMidQ30 piRadQ30 halfPiQ30 q30Scale
  refine ⟨by norm_num; linarith, by norm_num; linarith,
    abs_le.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩,
    abs_le.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩⟩

private lemma torqueReal_uQ_bounds (k : Fin 9) :
    let uQ := tdivInt (((k.val : Int) - 4) * q30Scale) 10
    |toRealQ30 uQ - torqueReal k| ≤ toRealQ30 1 ∧ |torqueReal k| ≤ 2 / 5 := by
  intro uQ
  have hk : k.val < 9 := k.isLt
  have hkR : (k.val : ℝ) ≤ 8 := by exact_mod_cast (show k.val ≤ 8 by omega)
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  have hu : |torqueReal k| ≤ 2 / 5 := by
    unfold torqueReal
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, hu⟩
  have ht := (tdivInt_real_err (((k.val : Int) - 4) * q30Scale) 10 (by decide)).1
  have hQ0 : (0 : ℝ) < (q30Scale : ℝ) := q30Scale_pos
  have hQne : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
  have heq : toRealQ30 uQ - torqueReal k =
      ((uQ : ℝ) - ((((k.val : Int) - 4) * q30Scale : Int) : ℝ) / (10 : ℝ)) /
        (q30Scale : ℝ) := by
    unfold toRealQ30 torqueReal
    push_cast
    field_simp [hQne]
  have h1Q : toRealQ30 1 = 1 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
  rw [heq, abs_div, abs_of_pos hQ0, h1Q]
  exact div_le_div_of_nonneg_right ht (le_of_lt hQ0)

private lemma sinCosQ30Nonneg_horner_err (r : Int) (hr : -843314815 ≤ r ∧ r ≤ 843314815) :
    let rr : ℝ := toRealQ30 r
    let r2 := qmulQ30 r r
    let sR := r - qmulQ30 r
      (qmulQ30 r2 (cInv6Q30 - qmulQ30 r2 (cInv120Q30 - qmulQ30 r2 cInv5040Q30)))
    let cR := q30Scale - qmulQ30 r2
      (cInv2Q30 - qmulQ30 r2 (cInv24Q30 - qmulQ30 r2 (cInv720Q30 - qmulQ30 r2 cInv40320Q30)))
    |toRealQ30 sR - (rr - rr ^ 3 / 6 + rr ^ 5 / 120 - rr ^ 7 / 5040)| ≤ toRealQ30 6 ∧
    |toRealQ30 cR - (1 - rr ^ 2 / 2 + rr ^ 4 / 24 - rr ^ 6 / 720 + rr ^ 8 / 40320)| ≤
      toRealQ30 6 := by
  intro rr r2 sR cR
  set invQ : ℝ := 1 / (q30Scale : ℝ)
  have h1Q : toRealQ30 1 = invQ := by unfold toRealQ30 invQ; norm_num
  have hinvQ0 : 0 < invQ := one_div_pos.mpr q30Scale_pos
  have hrr_abs : |rr| ≤ 7854 / 10000 := by
    have h1 : toRealQ30 (-843314815) ≤ rr := toRealQ30_mono hr.1
    have h2 : rr ≤ toRealQ30 843314815 := toRealQ30_mono hr.2
    unfold toRealQ30 q30Scale at h1 h2
    exact abs_le.mpr ⟨by norm_num at h1; linarith, by norm_num at h2; linarith⟩
  have hrr2_le : rr ^ 2 ≤ 6169 / 10000 := by
    have hsq : rr ^ 2 ≤ (7854 / 10000 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrr_abs 2
    norm_num at hsq; linarith
  have hr2_err : |toRealQ30 r2 - rr ^ 2| ≤ invQ := by
    simpa [sq, h1Q] using (qmulQ30_err r r).1
  have hr2_abs : |toRealQ30 r2| ≤ 6169 / 10000 := by
    have h := (qmulQ30_err r r).2
    have hsq : |rr| * |rr| ≤ 6169 / 10000 := by rw [← sq, sq_abs]; exact hrr2_le
    exact le_trans h hsq
  have hmul_step : ∀ (a b : Int) (va vb ea eb Ba Bb : ℝ),
      |toRealQ30 a - va| ≤ ea → |toRealQ30 b - vb| ≤ eb →
      |toRealQ30 a| ≤ Ba → |vb| ≤ Bb →
      |toRealQ30 (qmulQ30 a b) - va * vb| ≤ invQ + Ba * eb + Bb * ea := by
    intro a b va vb ea eb Ba Bb hea heb hBa hBb
    have hq : |toRealQ30 (qmulQ30 a b) - toRealQ30 a * toRealQ30 b| ≤ invQ :=
      h1Q ▸ (qmulQ30_err a b).1
    have hsplit : toRealQ30 (qmulQ30 a b) - va * vb =
        (toRealQ30 (qmulQ30 a b) - toRealQ30 a * toRealQ30 b) +
        toRealQ30 a * (toRealQ30 b - vb) + (toRealQ30 a - va) * vb := by ring
    have h1 : |toRealQ30 a * (toRealQ30 b - vb)| ≤ Ba * eb := by
      rw [abs_mul]
      exact mul_le_mul hBa heb (abs_nonneg _) (le_trans (abs_nonneg _) hBa)
    have h2 : |(toRealQ30 a - va) * vb| ≤ ea * Bb := by
      rw [abs_mul]
      exact mul_le_mul hea hBb (abs_nonneg _) (le_trans (abs_nonneg _) hea)
    have htri : |toRealQ30 (qmulQ30 a b) - va * vb| ≤
        |toRealQ30 (qmulQ30 a b) - toRealQ30 a * toRealQ30 b| +
        |toRealQ30 a * (toRealQ30 b - vb)| + |(toRealQ30 a - va) * vb| := by
      rw [hsplit]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hdiv6 : 6 * invQ = toRealQ30 6 := by dsimp [invQ]; unfold toRealQ30; norm_num; ring
  rw [← hdiv6]
  refine ⟨?_, ?_⟩
  · have hc5040 : |toRealQ30 cInv5040Q30 - 1 / 5040| ≤ (1 / 2) * invQ := by
      dsimp [invQ]; unfold toRealQ30 cInv5040Q30 q30Scale; rw [abs_le]; constructor <;> norm_num
    have hc120 : |toRealQ30 cInv120Q30 - 1 / 120| ≤ (1 / 2) * invQ := by
      dsimp [invQ]; unfold toRealQ30 cInv120Q30 q30Scale; rw [abs_le]; constructor <;> norm_num
    have hc6 : |toRealQ30 cInv6Q30 - 1 / 6| ≤ (1 / 2) * invQ := by
      dsimp [invQ]; unfold toRealQ30 cInv6Q30 q30Scale; rw [abs_le]; constructor <;> norm_num
    set t1 := qmulQ30 r2 cInv5040Q30
    have ht1 := hmul_step r2 cInv5040Q30 (rr ^ 2) (1 / 5040) invQ ((1 / 2) * invQ)
      (6169 / 10000) (1 / 5040) hr2_err hc5040 hr2_abs (by norm_num)
    set t2 := cInv120Q30 - t1
    have ht2 : |toRealQ30 t2 - (1 / 120 - rr ^ 2 / 5040)| ≤ 2 * invQ := by
      have hsub : toRealQ30 t2 - (1 / 120 - rr ^ 2 / 5040) =
          (toRealQ30 cInv120Q30 - 1 / 120) - (toRealQ30 t1 - rr ^ 2 * (1 / 5040)) := by
        dsimp [t2]; rw [toRealQ30_sub]; ring
      rw [hsub]
      have htri := abs_sub (toRealQ30 cInv120Q30 - 1 / 120) (toRealQ30 t1 - rr ^ 2 * (1 / 5040))
      linarith
    have hvb2 : |1 / 120 - rr ^ 2 / 5040| ≤ 1 / 100 := by
      have h0 : 0 ≤ rr ^ 2 := sq_nonneg rr
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set t3 := qmulQ30 r2 t2
    have ht3 := hmul_step r2 t2 (rr ^ 2) (1 / 120 - rr ^ 2 / 5040) invQ (2 * invQ)
      (6169 / 10000) (1 / 100) hr2_err ht2 hr2_abs hvb2
    set t4 := cInv6Q30 - t3
    have ht4 : |toRealQ30 t4 - (1 / 6 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040))| ≤ 3 * invQ := by
      have hsub : toRealQ30 t4 - (1 / 6 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040)) =
          (toRealQ30 cInv6Q30 - 1 / 6) - (toRealQ30 t3 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040)) := by
        dsimp [t4]; rw [toRealQ30_sub]; ring
      rw [hsub]
      have htri := abs_sub (toRealQ30 cInv6Q30 - 1 / 6)
        (toRealQ30 t3 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040))
      linarith
    have hvb4 : |1 / 6 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040)| ≤ 1 / 5 := by
      have h0 : 0 ≤ rr ^ 2 := sq_nonneg rr
      have hprod : 0 ≤ rr ^ 2 * (1 / 120 - rr ^ 2 / 5040) := mul_nonneg h0 (by linarith)
      have hprod_le : rr ^ 2 * (1 / 120 - rr ^ 2 / 5040) ≤ (6169 / 10000) * (1 / 120) :=
        mul_le_mul hrr2_le (by linarith) (by linarith) (by norm_num)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set t5 := qmulQ30 r2 t4
    have ht5 := hmul_step r2 t4 (rr ^ 2) (1 / 6 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040))
      invQ (3 * invQ) (6169 / 10000) (1 / 5) hr2_err ht4 hr2_abs hvb4
    have hvb5 : |rr ^ 2 * (1 / 6 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040))| ≤ 1 / 5 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg rr)]
      have h1 := mul_le_mul hrr2_le hvb4 (abs_nonneg _) (by norm_num)
      linarith
    set t6 := qmulQ30 r t5
    have ht6 := hmul_step r t5 rr (rr ^ 2 * (1 / 6 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040)))
      0 (4 * invQ) (7854 / 10000) (1 / 5) (by simp [rr]) (by linarith) hrr_abs hvb5
    have hfinal : toRealQ30 sR - (rr - rr ^ 3 / 6 + rr ^ 5 / 120 - rr ^ 7 / 5040) =
        -(toRealQ30 t6 - rr * (rr ^ 2 * (1 / 6 - rr ^ 2 * (1 / 120 - rr ^ 2 / 5040)))) := by
      dsimp [sR, t6, t5, t4, t3, t2, t1, rr]
      rw [toRealQ30_sub]
      ring
    rw [hfinal, abs_neg]
    linarith
  · have hc40320 : |toRealQ30 cInv40320Q30 - 1 / 40320| ≤ invQ := by
      dsimp [invQ]; unfold toRealQ30 cInv40320Q30 q30Scale; rw [abs_le]; constructor <;> norm_num
    have hc720 : |toRealQ30 cInv720Q30 - 1 / 720| ≤ (1 / 2) * invQ := by
      dsimp [invQ]; unfold toRealQ30 cInv720Q30 q30Scale; rw [abs_le]; constructor <;> norm_num
    have hc24 : |toRealQ30 cInv24Q30 - 1 / 24| ≤ (1 / 2) * invQ := by
      dsimp [invQ]; unfold toRealQ30 cInv24Q30 q30Scale; rw [abs_le]; constructor <;> norm_num
    have hc2 : toRealQ30 cInv2Q30 = 1 / 2 := by
      unfold toRealQ30 cInv2Q30 q30Scale; norm_num
    set u1 := qmulQ30 r2 cInv40320Q30
    have hu1 := hmul_step r2 cInv40320Q30 (rr ^ 2) (1 / 40320) invQ invQ
      (6169 / 10000) (1 / 40320) hr2_err hc40320 hr2_abs (by norm_num)
    set u2 := cInv720Q30 - u1
    have hu2 : |toRealQ30 u2 - (1 / 720 - rr ^ 2 / 40320)| ≤ (5 / 2) * invQ := by
      have hsub : toRealQ30 u2 - (1 / 720 - rr ^ 2 / 40320) =
          (toRealQ30 cInv720Q30 - 1 / 720) - (toRealQ30 u1 - rr ^ 2 * (1 / 40320)) := by
        dsimp [u2]; rw [toRealQ30_sub]; ring
      rw [hsub]
      have htri := abs_sub (toRealQ30 cInv720Q30 - 1 / 720) (toRealQ30 u1 - rr ^ 2 * (1 / 40320))
      linarith
    have hvu2 : |1 / 720 - rr ^ 2 / 40320| ≤ 1 / 500 := by
      have h0 : 0 ≤ rr ^ 2 := sq_nonneg rr
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set u3 := qmulQ30 r2 u2
    have hu3 := hmul_step r2 u2 (rr ^ 2) (1 / 720 - rr ^ 2 / 40320) invQ ((5 / 2) * invQ)
      (6169 / 10000) (1 / 500) hr2_err hu2 hr2_abs hvu2
    set u4 := cInv24Q30 - u3
    have hu4 : |toRealQ30 u4 - (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320))| ≤
        (7 / 2) * invQ := by
      have hsub : toRealQ30 u4 - (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320)) =
          (toRealQ30 cInv24Q30 - 1 / 24) -
            (toRealQ30 u3 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320)) := by
        dsimp [u4]; rw [toRealQ30_sub]; ring
      rw [hsub]
      have htri := abs_sub (toRealQ30 cInv24Q30 - 1 / 24)
        (toRealQ30 u3 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320))
      linarith
    have hvu4 : |1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320)| ≤ 1 / 20 := by
      have h0 : 0 ≤ rr ^ 2 := sq_nonneg rr
      have hprod : 0 ≤ rr ^ 2 * (1 / 720 - rr ^ 2 / 40320) := mul_nonneg h0 (by linarith)
      have hprod_le : rr ^ 2 * (1 / 720 - rr ^ 2 / 40320) ≤ (6169 / 10000) * (1 / 720) :=
        mul_le_mul hrr2_le (by linarith) (by linarith) (by norm_num)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set u5 := qmulQ30 r2 u4
    have hu5 := hmul_step r2 u4 (rr ^ 2) (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320))
      invQ ((7 / 2) * invQ) (6169 / 10000) (1 / 20) hr2_err hu4 hr2_abs hvu4
    set u6 := cInv2Q30 - u5
    have hu6 : |toRealQ30 u6 -
        (1 / 2 - rr ^ 2 * (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320)))| ≤ 4 * invQ := by
      have hsub : toRealQ30 u6 -
            (1 / 2 - rr ^ 2 * (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320))) =
          -(toRealQ30 u5 - rr ^ 2 * (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320))) := by
        dsimp [u6]; rw [toRealQ30_sub, hc2]; ring
      rw [hsub, abs_neg]
      linarith
    have hvu6 : |1 / 2 - rr ^ 2 * (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320))| ≤ 6 / 10 := by
      have h0 : 0 ≤ rr ^ 2 := sq_nonneg rr
      have hmid_abs := hvu4
      have hprod_abs : |rr ^ 2 * (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320))| ≤
          (6169 / 10000) * (1 / 20) := by
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_mul hrr2_le hmid_abs (abs_nonneg _) (by norm_num)
      have hab := abs_le.mp hprod_abs
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set u7 := qmulQ30 r2 u6
    have hu7 := hmul_step r2 u6 (rr ^ 2)
      (1 / 2 - rr ^ 2 * (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320)))
      invQ (4 * invQ) (6169 / 10000) (6 / 10) hr2_err hu6 hr2_abs hvu6
    have hq1 : toRealQ30 q30Scale = 1 := by unfold toRealQ30 q30Scale; norm_num
    have hfinal : toRealQ30 cR - (1 - rr ^ 2 / 2 + rr ^ 4 / 24 - rr ^ 6 / 720 +
        rr ^ 8 / 40320) =
        -(toRealQ30 u7 - rr ^ 2 *
          (1 / 2 - rr ^ 2 * (1 / 24 - rr ^ 2 * (1 / 720 - rr ^ 2 / 40320)))) := by
      dsimp [cR, u7, u6, u5, u4, u3, u2, u1]
      rw [toRealQ30_sub, hq1]
      ring
    rw [hfinal, abs_neg]
    linarith

private lemma sinCosQ30Nonneg_sound (x sHat cHat : Int) (hx : 0 ≤ x)
    (hres : sinCosQ30Nonneg x = some (sHat, cHat)) :
    |toRealQ30 sHat - Real.sin (toRealQ30 x)| ≤ toRealQ30 1400 ∧
    |toRealQ30 cHat - Real.cos (toRealQ30 x)| ≤ toRealQ30 1400 := by
  have h1400Q : toRealQ30 1400 = 1400 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
  rw [h1400Q]
  unfold sinCosQ30Nonneg at hres
  set q := fdivInt (x + fdivInt halfPiQ30 2) halfPiQ30
  by_cases hq3 : 3 < q
  · simp [hq3] at hres
  · simp only [hq3, ↓reduceIte] at hres
    have hq0 : 0 ≤ q := by
      unfold q fdivInt
      have hhp : (0 : Int) < halfPiQ30 := by decide
      have hhp2 : (0 : Int) ≤ fdivInt halfPiQ30 2 := by decide
      exact Int.ediv_nonneg (by omega) (by omega)
    set r := x - q * halfPiQ30
    have hr_int : -843314815 ≤ r ∧ r ≤ 843314815 := by
      have hhp : (0 : Int) < halfPiQ30 := by decide
      have hmod1 : 0 ≤ (x + fdivInt halfPiQ30 2) % halfPiQ30 :=
        Int.emod_nonneg _ (Int.ne_of_gt hhp)
      have hmod2 : (x + fdivInt halfPiQ30 2) % halfPiQ30 < halfPiQ30 :=
        Int.emod_lt_of_pos _ hhp
      have hdiv : halfPiQ30 * q + (x + fdivInt halfPiQ30 2) % halfPiQ30 =
          x + fdivInt halfPiQ30 2 := Int.mul_ediv_add_emod _ _
      have hcomm : halfPiQ30 * q = q * halfPiQ30 := Int.mul_comm _ _
      have hhpv : halfPiQ30 = 1686629631 := rfl
      have hhp2v : fdivInt halfPiQ30 2 = 843314815 := by decide
      omega
    set rr : ℝ := toRealQ30 r
    have hrr_abs : |rr| ≤ 7854 / 10000 := by
      have h1 : toRealQ30 (-843314815) ≤ rr := toRealQ30_mono hr_int.1
      have h2 : rr ≤ toRealQ30 843314815 := toRealQ30_mono hr_int.2
      unfold toRealQ30 q30Scale at h1 h2
      exact abs_le.mpr ⟨by norm_num at h1; linarith, by norm_num at h2; linarith⟩
    set r2 := qmulQ30 r r
    set sR := r - qmulQ30 r
      (qmulQ30 r2 (cInv6Q30 - qmulQ30 r2 (cInv120Q30 - qmulQ30 r2 cInv5040Q30)))
    set cR := q30Scale - qmulQ30 r2
      (cInv2Q30 - qmulQ30 r2 (cInv24Q30 - qmulQ30 r2 (cInv720Q30 - qmulQ30 r2 cInv40320Q30)))
    have hhorner := sinCosQ30Nonneg_horner_err r hr_int
    have h6Q : toRealQ30 6 = 6 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
    have hsR_poly : |toRealQ30 sR - (rr - rr ^ 3 / 6 + rr ^ 5 / 120 - rr ^ 7 / 5040)| ≤
        6 / (q30Scale : ℝ) := h6Q ▸ hhorner.1
    have hcR_poly : |toRealQ30 cR - (1 - rr ^ 2 / 2 + rr ^ 4 / 24 - rr ^ 6 / 720 +
        rr ^ 8 / 40320)| ≤ 6 / (q30Scale : ℝ) := h6Q ▸ hhorner.2
    have hsin_tay : |Real.sin rr - (rr - rr ^ 3 / 6 + rr ^ 5 / 120 - rr ^ 7 / 5040)| ≤
        350 / (q30Scale : ℝ) := by
      have hb := (sin_cos_taylor_bound 4 rr).2
      have hsum : (∑ k ∈ Finset.range 4,
          (-1 : ℝ) ^ k * rr ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
          rr - rr ^ 3 / 6 + rr ^ 5 / 120 - rr ^ 7 / 5040 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num; ring
      rw [hsum] at hb
      have hpow : |rr| ^ 9 ≤ (7854 / 10000 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hrr_abs 9
      have hrem : |rr| ^ (2 * 4 + 1) / ((2 * 4 + 1).factorial : ℝ) ≤ 350 / (q30Scale : ℝ) := by
        have hfac : ((2 * 4 + 1).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
        rw [hfac]; unfold q30Scale
        have hnum : (7854 / 10000 : ℝ) ^ 9 / 362880 ≤ 350 / (1073741824 : ℝ) := by norm_num
        exact le_trans (div_le_div_of_nonneg_right hpow (by norm_num)) hnum
      exact le_trans hb hrem
    have hcos_tay : |Real.cos rr - (1 - rr ^ 2 / 2 + rr ^ 4 / 24 - rr ^ 6 / 720 +
        rr ^ 8 / 40320)| ≤ 50 / (q30Scale : ℝ) := by
      have hb := (sin_cos_taylor_bound 5 rr).1
      have hsum : (∑ k ∈ Finset.range 5,
          (-1 : ℝ) ^ k * rr ^ (2 * k) / ((2 * k).factorial : ℝ)) =
          1 - rr ^ 2 / 2 + rr ^ 4 / 24 - rr ^ 6 / 720 + rr ^ 8 / 40320 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num; ring
      rw [hsum] at hb
      have hpow : |rr| ^ 10 ≤ (7854 / 10000 : ℝ) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hrr_abs 10
      have hrem : |rr| ^ (2 * 5) / ((2 * 5).factorial : ℝ) ≤ 50 / (q30Scale : ℝ) := by
        have hfac : ((2 * 5).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
        rw [hfac]; unfold q30Scale
        have hnum : (7854 / 10000 : ℝ) ^ 10 / 3628800 ≤ 50 / (1073741824 : ℝ) := by norm_num
        exact le_trans (div_le_div_of_nonneg_right hpow (by norm_num)) hnum
      exact le_trans hb hrem
    have hsR_err : |toRealQ30 sR - Real.sin rr| ≤ 356 / (q30Scale : ℝ) := by
      have h := abs_sub_le (toRealQ30 sR)
        (rr - rr ^ 3 / 6 + rr ^ 5 / 120 - rr ^ 7 / 5040) (Real.sin rr)
      rw [abs_sub_comm (rr - rr ^ 3 / 6 + rr ^ 5 / 120 - rr ^ 7 / 5040) (Real.sin rr)] at h
      have hadd : (6 : ℝ) / (q30Scale : ℝ) + 350 / (q30Scale : ℝ) = 356 / (q30Scale : ℝ) := by ring
      linarith
    have hcR_err : |toRealQ30 cR - Real.cos rr| ≤ 56 / (q30Scale : ℝ) := by
      have h := abs_sub_le (toRealQ30 cR)
        (1 - rr ^ 2 / 2 + rr ^ 4 / 24 - rr ^ 6 / 720 + rr ^ 8 / 40320) (Real.cos rr)
      rw [abs_sub_comm (1 - rr ^ 2 / 2 + rr ^ 4 / 24 - rr ^ 6 / 720 + rr ^ 8 / 40320)
        (Real.cos rr)] at h
      have hadd : (6 : ℝ) / (q30Scale : ℝ) + 50 / (q30Scale : ℝ) = 56 / (q30Scale : ℝ) := by ring
      linarith
    have hshift : |toRealQ30 x - (rr + (q : ℝ) * (Real.pi / 2))| ≤ 810 / (q30Scale : ℝ) := by
      have hdiff : toRealQ30 x - (rr + (q : ℝ) * (Real.pi / 2)) =
          (q : ℝ) * (toRealQ30 halfPiQ30 - Real.pi / 2) := by
        dsimp [rr, r]; unfold toRealQ30; push_cast; ring
      rw [hdiff, abs_mul]
      have hqR0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
      have hqR3 : (q : ℝ) ≤ 3 := by exact_mod_cast (show q ≤ 3 by omega)
      have hpi2 := pi_q30_bounds.2.2.2
      have h270Q : toRealQ30 270 = 270 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
      rw [h270Q] at hpi2
      rw [abs_sub_comm] at hpi2
      rw [abs_of_nonneg hqR0]
      have h1 := mul_le_mul hqR3 hpi2 (abs_nonneg _) (by norm_num)
      have h2 : (3 : ℝ) * (270 / (q30Scale : ℝ)) = 810 / (q30Scale : ℝ) := by ring
      linarith
    have hsin_shift := le_trans (Real.abs_sin_sub_sin_le (toRealQ30 x)
      (rr + (q : ℝ) * (Real.pi / 2))) hshift
    have hcos_shift := le_trans (Real.abs_cos_sub_cos_le (toRealQ30 x)
      (rr + (q : ℝ) * (Real.pi / 2))) hshift
    have hsum1 : (356 : ℝ) / (q30Scale : ℝ) + 810 / (q30Scale : ℝ) ≤ 1400 / (q30Scale : ℝ) := by
      have := q30Scale_pos
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt this)
    have hsum2 : (56 : ℝ) / (q30Scale : ℝ) + 810 / (q30Scale : ℝ) ≤ 1400 / (q30Scale : ℝ) := by
      have := q30Scale_pos
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt this)
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hq_cases with hq | hq | hq | hq
    · simp only [hq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      simp only [hq, Int.cast_zero, zero_mul, add_zero] at hsin_shift hcos_shift
      have h1 := abs_sub_le (toRealQ30 sR) (Real.sin rr) (Real.sin (toRealQ30 x))
      have h2 := abs_sub_le (toRealQ30 cR) (Real.cos rr) (Real.cos (toRealQ30 x))
      rw [abs_sub_comm (Real.sin rr)] at h1
      rw [abs_sub_comm (Real.cos rr)] at h2
      exact ⟨by linarith, by linarith⟩
    · simp only [hq, show (1 : Int) ≠ 0 by decide, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      simp only [hq, Int.cast_one, one_mul, Real.sin_add_pi_div_two,
        Real.cos_add_pi_div_two] at hsin_shift hcos_shift
      have h1 := abs_sub_le (toRealQ30 cR) (Real.cos rr) (Real.sin (toRealQ30 x))
      have h2 := abs_sub_le (toRealQ30 (-sR)) (-Real.sin rr) (Real.cos (toRealQ30 x))
      rw [abs_sub_comm (Real.cos rr)] at h1
      rw [abs_sub_comm (-Real.sin rr)] at h2
      have hneg : |toRealQ30 (-sR) - -Real.sin rr| = |toRealQ30 sR - Real.sin rr| := by
        rw [toRealQ30_neg,
          show -toRealQ30 sR - -Real.sin rr = -(toRealQ30 sR - Real.sin rr) by ring, abs_neg]
      rw [hneg] at h2
      exact ⟨by linarith, by linarith⟩
    · simp only [hq, show (2 : Int) ≠ 0 by decide, show (2 : Int) ≠ 1 by decide, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      have h2pi : rr + ((2 : Int) : ℝ) * (Real.pi / 2) = rr + Real.pi := by push_cast; ring
      rw [hq, h2pi, Real.sin_add_pi] at hsin_shift
      rw [hq, h2pi, Real.cos_add_pi] at hcos_shift
      have h1 := abs_sub_le (toRealQ30 (-sR)) (-Real.sin rr) (Real.sin (toRealQ30 x))
      have h2 := abs_sub_le (toRealQ30 (-cR)) (-Real.cos rr) (Real.cos (toRealQ30 x))
      rw [abs_sub_comm (-Real.sin rr)] at h1
      rw [abs_sub_comm (-Real.cos rr)] at h2
      have hneg1 : |toRealQ30 (-sR) - -Real.sin rr| = |toRealQ30 sR - Real.sin rr| := by
        rw [toRealQ30_neg,
          show -toRealQ30 sR - -Real.sin rr = -(toRealQ30 sR - Real.sin rr) by ring, abs_neg]
      have hneg2 : |toRealQ30 (-cR) - -Real.cos rr| = |toRealQ30 cR - Real.cos rr| := by
        rw [toRealQ30_neg,
          show -toRealQ30 cR - -Real.cos rr = -(toRealQ30 cR - Real.cos rr) by ring, abs_neg]
      rw [hneg1] at h1
      rw [hneg2] at h2
      exact ⟨by linarith, by linarith⟩
    · simp only [hq, show (3 : Int) ≠ 0 by decide, show (3 : Int) ≠ 1 by decide,
        show (3 : Int) ≠ 2 by decide, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      have h3pi : rr + ((3 : Int) : ℝ) * (Real.pi / 2) = (rr + Real.pi / 2) + Real.pi := by
        push_cast; ring
      rw [hq, h3pi, Real.sin_add_pi, Real.sin_add_pi_div_two] at hsin_shift
      rw [hq, h3pi, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg] at hcos_shift
      have h1 := abs_sub_le (toRealQ30 (-cR)) (-Real.cos rr) (Real.sin (toRealQ30 x))
      have h2 := abs_sub_le (toRealQ30 sR) (Real.sin rr) (Real.cos (toRealQ30 x))
      rw [abs_sub_comm (-Real.cos rr)] at h1
      rw [abs_sub_comm (Real.sin rr)] at h2
      have hneg1 : |toRealQ30 (-cR) - -Real.cos rr| = |toRealQ30 cR - Real.cos rr| := by
        rw [toRealQ30_neg,
          show -toRealQ30 cR - -Real.cos rr = -(toRealQ30 cR - Real.cos rr) by ring, abs_neg]
      rw [hneg1] at h1
      exact ⟨by linarith, by linarith⟩

private lemma sinCosQ30_sound (x sHat cHat : Int) (hres : sinCosQ30 x = some (sHat, cHat)) :
    |toRealQ30 sHat - Real.sin (toRealQ30 x)| ≤ toRealQ30 1400 ∧
    |toRealQ30 cHat - Real.cos (toRealQ30 x)| ≤ toRealQ30 1400 := by
  unfold sinCosQ30 at hres
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte] at hres
    cases hnn : sinCosQ30Nonneg (-x) with
    | none => simp [hnn] at hres
    | some p =>
        simp only [hnn, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        have hb := sinCosQ30Nonneg_sound (-x) p.1 p.2 (by omega) hnn
        rw [toRealQ30_neg, Real.sin_neg, Real.cos_neg] at hb
        refine ⟨?_, hb.2⟩
        rw [toRealQ30_neg]
        have heq : -toRealQ30 p.1 - Real.sin (toRealQ30 x) =
            -(toRealQ30 p.1 - -Real.sin (toRealQ30 x)) := by ring
        rw [heq, abs_neg]
        exact hb.1
  · simp only [hx, ↓reduceIte] at hres
    exact sinCosQ30Nonneg_sound x sHat cHat (by omega) hres

private lemma abs_le_of_hasDerivAt_bound {f g : ℝ → ℝ} {t₀ b : ℝ}
    (hContF : ContinuousOn f (Set.Icc t₀ b))
    (hContG : ContinuousOn g (Set.Icc t₀ b))
    (hf0 : f t₀ = 0) (hg0 : g t₀ = 0)
    (hDeriv : ∀ x ∈ Set.Ioo t₀ b,
      ∃ df dg : ℝ, HasDerivAt f df x ∧ HasDerivAt g dg x ∧ |df| ≤ dg) :
    ∀ t ∈ Set.Icc t₀ b, |f t| ≤ g t := by
  intro t ht
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ b := Set.Icc_subset_Icc_right ht.2
  have hp := le_of_exists_hasDerivAt_nonpos ht.1
    ((hContF.mono hsub).sub (hContG.mono hsub))
    (fun x hx => by
      obtain ⟨df, dg, hdf, hdg, hle⟩ := hDeriv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
      have hab := abs_le.mp hle
      exact ⟨df - dg, hdf.sub hdg, by linarith⟩)
  have hn := le_of_exists_hasDerivAt_nonpos ht.1
    ((hContF.mono hsub).neg.sub (hContG.mono hsub))
    (fun x hx => by
      obtain ⟨df, dg, hdf, hdg, hle⟩ := hDeriv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
      have hab := abs_le.mp hle
      exact ⟨-df - dg, hdf.neg.sub hdg, by linarith⟩)
  change f t - g t ≤ f t₀ - g t₀ at hp
  change -f t - g t ≤ -f t₀ - g t₀ at hn
  rw [hf0, hg0] at hp hn
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [hp]⟩

private lemma q30Substep_poly_rem (th0 w0 u t₀ : ℝ)
    (hw0_abs : |w0| ≤ 273 / 100) (hu : |u| ≤ 2 / 5) :
    let a1R : ℝ := Real.sin th0 + u
    let a2R : ℝ := Real.cos th0 * w0
    let a3R : ℝ := -Real.sin th0 * w0 ^ 2 + Real.cos th0 * a1R
    let θHat : ℝ → ℝ := fun t =>
      let s := t - t₀
      th0 + w0 * s + a1R * s ^ 2 / 2 + a2R * s ^ 3 / 6 + a3R * s ^ 4 / 24
    ∀ t ∈ Set.Icc t₀ (t₀ + substepPeriod),
      |Real.sin (θHat t) + u - (a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2)| ≤
        (383 / 10 : ℝ) * (t - t₀) ^ 3 / 6 := by
  intro a1R a2R a3R θHat
  have ha1R : |a1R| ≤ 7 / 5 := by
    have h1 := Real.abs_sin_le_one th0
    have h2 := abs_add_le (Real.sin th0) u
    dsimp [a1R]; linarith
  have ha2R : |a2R| ≤ 273 / 100 := by
    dsimp [a2R]; rw [abs_mul]
    exact le_trans (mul_le_mul (Real.abs_cos_le_one th0) hw0_abs (abs_nonneg _) (by norm_num))
      (by norm_num)
  have ha3R : |a3R| ≤ 886 / 100 := by
    dsimp [a3R]
    have htri := abs_add_le (-Real.sin th0 * w0 ^ 2) (Real.cos th0 * a1R)
    rw [abs_mul, abs_neg, abs_mul, abs_pow, sq_abs] at htri
    have h1 : |Real.sin th0| * w0 ^ 2 ≤ (273 / 100 : ℝ) ^ 2 := by
      have hw2 : w0 ^ 2 ≤ (273 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0_abs 2
      exact le_trans (mul_le_mul (Real.abs_sin_le_one th0) hw2 (sq_nonneg _)
        (by norm_num)) (by norm_num)
    have h2 : |Real.cos th0| * |a1R| ≤ 7 / 5 :=
      le_trans (mul_le_mul (Real.abs_cos_le_one th0) ha1R (abs_nonneg _) (by norm_num))
        (by norm_num)
    have hnum : (273 / 100 : ℝ) ^ 2 + 7 / 5 ≤ 886 / 100 := by norm_num
    linarith
  let ωHat : ℝ → ℝ := fun t =>
    let s := t - t₀
    w0 + a1R * s + a2R * s ^ 2 / 2 + a3R * s ^ 3 / 6
  let wp : ℝ → ℝ := fun t => a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2
  let wpp : ℝ → ℝ := fun t => a2R + a3R * (t - t₀)
  have hθHat_deriv : ∀ t : ℝ, HasDerivAt θHat (ωHat t) t := by
    intro t
    have hs : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    have h1 := ((hasDerivAt_const t th0).add (hs.const_mul w0)).add
      (((hs.pow 2).const_mul a1R).div_const 2)
    have h2 := (h1.add (((hs.pow 3).const_mul a2R).div_const 6)).add
      (((hs.pow 4).const_mul a3R).div_const 24)
    convert h2 using 1
    dsimp [ωHat]; norm_num; ring
  have hωHat_deriv : ∀ t : ℝ, HasDerivAt ωHat (wp t) t := by
    intro t
    have hs : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    have h1 := ((hasDerivAt_const t w0).add (hs.const_mul a1R)).add
      (((hs.pow 2).const_mul a2R).div_const 2)
    convert h1.add (((hs.pow 3).const_mul a3R).div_const 6) using 1
    dsimp [wp]; norm_num; ring
  have hwp_deriv : ∀ t : ℝ, HasDerivAt wp (wpp t) t := by
    intro t
    have hs : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    have h1 := ((hasDerivAt_const t a1R).add (hs.const_mul a2R)).add
      (((hs.pow 2).const_mul a3R).div_const 2)
    convert h1 using 1
    dsimp [wpp]; norm_num; ring
  let f0 : ℝ → ℝ := fun t => Real.sin (θHat t) + u - wp t
  let f1 : ℝ → ℝ := fun t => Real.cos (θHat t) * ωHat t - wpp t
  let f2 : ℝ → ℝ := fun t =>
    -Real.sin (θHat t) * ωHat t ^ 2 + Real.cos (θHat t) * wp t - a3R
  let f3 : ℝ → ℝ := fun t =>
    -Real.cos (θHat t) * ωHat t ^ 3 - 3 * Real.sin (θHat t) * ωHat t * wp t +
      Real.cos (θHat t) * wpp t
  have hf0_deriv : ∀ t : ℝ, HasDerivAt f0 (f1 t) t := by
    intro t
    convert ((hθHat_deriv t).sin.add_const u).sub (hwp_deriv t) using 1
  have hf1_deriv : ∀ t : ℝ, HasDerivAt f1 (f2 t) t := by
    intro t
    have hs : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    have hwpp : HasDerivAt wpp a3R t := by
      convert (hasDerivAt_const t a2R).add (hs.const_mul a3R) using 1
      simp only [zero_add, mul_one]
    convert ((hθHat_deriv t).cos.mul (hωHat_deriv t)).sub hwpp using 1
    dsimp only [f2, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    generalize Real.sin (θHat t) = s
    generalize Real.cos (θHat t) = c
    generalize ωHat t = w
    generalize wp t = p
    generalize a3R = a3
    ring
  have hf2_deriv : ∀ t : ℝ, HasDerivAt f2 (f3 t) t := by
    intro t
    have hw2 : HasDerivAt (fun t : ℝ => ωHat t ^ 2) (2 * ωHat t * wp t) t := by
      convert (hωHat_deriv t).pow 2 using 1
      norm_num
    have ht1 := (hθHat_deriv t).sin.neg.mul hw2
    have ht2 := (hθHat_deriv t).cos.mul (hwp_deriv t)
    convert (ht1.add ht2).sub_const a3R using 1
    dsimp only [f3, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    generalize Real.cos (θHat t) = c
    generalize Real.sin (θHat t) = s
    generalize ωHat t = w
    generalize wp t = p
    generalize wpp t = pp
    ring
  have hf3_le : ∀ t ∈ Set.Icc t₀ (t₀ + substepPeriod), |f3 t| ≤ 383 / 10 := by
    intro t ht
    set s := t - t₀
    have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1
    have hs1 : s ≤ 1 / 20 := by have := ht.2; unfold substepPeriod at this; linarith
    have hs2 : s ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
    have hs3 : s ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
    have h1_s : |a1R| * s ≤ (7 / 5) * (1 / 20) := mul_le_mul ha1R hs1 hs0 (by norm_num)
    have h2_s : |a2R| * s ≤ (273 / 100) * (1 / 20) := mul_le_mul ha2R hs1 hs0 (by norm_num)
    have h2_s2 : |a2R| * s ^ 2 ≤ (273 / 100) * (1 / 20 : ℝ) ^ 2 :=
      mul_le_mul ha2R hs2 (pow_nonneg hs0 2) (by norm_num)
    have h3_s : |a3R| * s ≤ (886 / 100) * (1 / 20) := mul_le_mul ha3R hs1 hs0 (by norm_num)
    have h3_s2 : |a3R| * s ^ 2 ≤ (886 / 100) * (1 / 20 : ℝ) ^ 2 :=
      mul_le_mul ha3R hs2 (pow_nonneg hs0 2) (by norm_num)
    have h3_s3 : |a3R| * s ^ 3 ≤ (886 / 100) * (1 / 20 : ℝ) ^ 3 :=
      mul_le_mul ha3R hs3 (pow_nonneg hs0 3) (by norm_num)
    have hω_le : |ωHat t| ≤ 2804 / 1000 := by
      dsimp [ωHat]
      have h1 := abs_add_le (w0 + a1R * s + a2R * s ^ 2 / 2) (a3R * s ^ 3 / 6)
      have h2 := abs_add_le (w0 + a1R * s) (a2R * s ^ 2 / 2)
      have h3 := abs_add_le w0 (a1R * s)
      rw [abs_mul, abs_of_nonneg hs0] at h3
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hs0,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hs0,
        abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h1
      linarith
    have hwp_le : |wp t| ≤ 1548 / 1000 := by
      dsimp [wp]
      have h1 := abs_add_le (a1R + a2R * s) (a3R * s ^ 2 / 2)
      have h2 := abs_add_le a1R (a2R * s)
      rw [abs_mul, abs_of_nonneg hs0] at h2
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hs0,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    have hwpp_le : |wpp t| ≤ 3173 / 1000 := by
      dsimp [wpp]
      have h1 := abs_add_le a2R (a3R * s)
      rw [abs_mul a3R s, abs_of_nonneg hs0] at h1
      linarith
    dsimp [f3]
    have h1 := abs_add_le (-Real.cos (θHat t) * ωHat t ^ 3 -
      3 * Real.sin (θHat t) * ωHat t * wp t) (Real.cos (θHat t) * wpp t)
    have h2 := abs_sub (-Real.cos (θHat t) * ωHat t ^ 3)
      (3 * Real.sin (θHat t) * ωHat t * wp t)
    have hcs := Real.abs_cos_le_one (θHat t)
    have hsn := Real.abs_sin_le_one (θHat t)
    have h3 : |-Real.cos (θHat t) * ωHat t ^ 3| ≤ (2804 / 1000 : ℝ) ^ 3 := by
      rw [abs_mul, abs_neg, abs_pow]
      have hp3 : |ωHat t| ^ 3 ≤ (2804 / 1000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hω_le 3
      exact le_trans (mul_le_mul hcs hp3 (pow_nonneg (abs_nonneg _) 3) (by norm_num)) (by norm_num)
    have h4 : |3 * Real.sin (θHat t) * ωHat t * wp t| ≤
        3 * (2804 / 1000 : ℝ) * (1548 / 1000 : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h3s : 3 * |Real.sin (θHat t)| ≤ 3 := by linarith
      have hp1 : 3 * |Real.sin (θHat t)| * |ωHat t| ≤ 3 * (2804 / 1000) :=
        mul_le_mul h3s hω_le (abs_nonneg _) (by norm_num)
      exact mul_le_mul hp1 hwp_le (abs_nonneg _) (by norm_num)
    have h5 : |Real.cos (θHat t) * wpp t| ≤ 3173 / 1000 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul hcs hwpp_le (abs_nonneg _) (by norm_num)) (by norm_num)
    have hnum : (2804 / 1000 : ℝ) ^ 3 + 3 * (2804 / 1000) * (1548 / 1000) +
        3173 / 1000 ≤ 383 / 10 := by norm_num
    linarith
  have hθ0 : θHat t₀ = th0 := by dsimp [θHat]; ring
  have hω0 : ωHat t₀ = w0 := by dsimp [ωHat]; ring
  have hwp0 : wp t₀ = a1R := by dsimp [wp]; ring
  have hwpp0 : wpp t₀ = a2R := by dsimp [wpp]; ring
  have hf2_le : ∀ t ∈ Set.Icc t₀ (t₀ + substepPeriod),
      |f2 t| ≤ (383 / 10 : ℝ) * (t - t₀) :=
    abs_le_of_hasDerivAt_bound
      (continuous_iff_continuousAt.mpr (fun x => (hf2_deriv x).continuousAt)).continuousOn
      (by fun_prop : Continuous (fun x : ℝ => (383 / 10 : ℝ) * (x - t₀))).continuousOn
      (by dsimp [f2]; rw [hθ0, hω0, hwp0]; dsimp [a3R]; ring) (by ring)
      (fun x hx => ⟨f3 x, 383 / 10, hf2_deriv x,
        by simpa using ((hasDerivAt_id' x).sub_const t₀).const_mul (383 / 10 : ℝ),
        hf3_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩⟩)
  have hf1_le : ∀ t ∈ Set.Icc t₀ (t₀ + substepPeriod),
      |f1 t| ≤ (383 / 10 : ℝ) * (t - t₀) ^ 2 / 2 :=
    abs_le_of_hasDerivAt_bound
      (continuous_iff_continuousAt.mpr (fun x => (hf1_deriv x).continuousAt)).continuousOn
      (by fun_prop : Continuous (fun x : ℝ => (383 / 10 : ℝ) * (x - t₀) ^ 2 / 2)).continuousOn
      (by dsimp [f1]; rw [hθ0, hω0, hwpp0]; dsimp [a2R]; ring) (by ring)
      (fun x hx => ⟨f2 x, (383 / 10 : ℝ) * (x - t₀), hf1_deriv x,
        by
          convert ((((hasDerivAt_id' x).sub_const t₀).pow 2).const_mul (383 / 10 : ℝ)).div_const 2
            using 1
          norm_num; ring,
        hf2_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩⟩)
  exact abs_le_of_hasDerivAt_bound
    (continuous_iff_continuousAt.mpr (fun x => (hf0_deriv x).continuousAt)).continuousOn
    (by fun_prop : Continuous (fun x : ℝ => (383 / 10 : ℝ) * (x - t₀) ^ 3 / 6)).continuousOn
    (by rw [hθ0]; dsimp [a1R]; ring) (by ring)
    (fun x hx => ⟨f1 x, (383 / 10 : ℝ) * (x - t₀) ^ 2 / 2, hf0_deriv x,
      by
        convert ((((hasDerivAt_id' x).sub_const t₀).pow 3).const_mul (383 / 10 : ℝ)).div_const 6
          using 1
        norm_num; ring,
      hf1_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩⟩)

private lemma q30Substep_coeff_errs (cTh cW sHat cHat uQ : Int) (u : ℝ)
    (hw0_abs : |toRealQ30 cW| ≤ 273 / 100)
    (hu : |u| ≤ 2 / 5)
    (huQ : |toRealQ30 uQ - u| ≤ toRealQ30 1)
    (hs : |toRealQ30 sHat - Real.sin (toRealQ30 cTh)| ≤ toRealQ30 1400)
    (hc : |toRealQ30 cHat - Real.cos (toRealQ30 cTh)| ≤ toRealQ30 1400) :
    let th0 : ℝ := toRealQ30 cTh
    let w0 : ℝ := toRealQ30 cW
    let a1R : ℝ := Real.sin th0 + u
    let a2R : ℝ := Real.cos th0 * w0
    let a3R : ℝ := -Real.sin th0 * w0 ^ 2 + Real.cos th0 * a1R
    let a1 := sHat + uQ
    let a2 := qmulQ30 cHat cW
    let w2 := qmulQ30 cW cW
    let a3 := -qmulQ30 sHat w2 + qmulQ30 cHat a1
    let cTh' := cTh + tdivInt cW 20 + tdivInt a1 800 + tdivInt a2 48000
    let cW' := cW + tdivInt a1 20 + tdivInt a2 800 + tdivInt a3 48000
    |(th0 + w0 * (1 / 20) + a1R * (1 / 20) ^ 2 / 2 + a2R * (1 / 20) ^ 3 / 6 +
        a3R * (1 / 20) ^ 4 / 24) - toRealQ30 cTh'| ≤ toRealQ30 2600 ∧
    |(w0 + a1R * (1 / 20) + a2R * (1 / 20) ^ 2 / 2 + a3R * (1 / 20) ^ 3 / 6) -
        toRealQ30 cW'| ≤ toRealQ30 100 := by
  intro th0 w0 a1R a2R a3R a1 a2 w2 a3 cTh' cW'
  set invQ : ℝ := 1 / (q30Scale : ℝ)
  have h1Q : toRealQ30 1 = invQ := by unfold toRealQ30 invQ; norm_num
  have hQ0 : (0 : ℝ) < (q30Scale : ℝ) := q30Scale_pos
  have hinvQ0 : 0 < invQ := one_div_pos.mpr hQ0
  have huQ' : |toRealQ30 uQ - u| ≤ invQ := h1Q ▸ huQ
  have hs' : |toRealQ30 sHat - Real.sin th0| ≤ 1400 * invQ := by
    have : 1400 * invQ = toRealQ30 1400 := by dsimp [invQ]; unfold toRealQ30; norm_num; ring
    linarith
  have hc' : |toRealQ30 cHat - Real.cos th0| ≤ 1400 * invQ := by
    have : 1400 * invQ = toRealQ30 1400 := by dsimp [invQ]; unfold toRealQ30; norm_num; ring
    linarith
  have ha1R : |a1R| ≤ 7 / 5 := by
    have := abs_add_le (Real.sin th0) u; linarith [Real.abs_sin_le_one th0]
  have ha3R : |a3R| ≤ 886 / 100 := by
    dsimp [a3R]
    have htri := abs_add_le (-Real.sin th0 * w0 ^ 2) (Real.cos th0 * a1R)
    rw [abs_mul, abs_neg, abs_mul, abs_pow, sq_abs] at htri
    have h1 : |Real.sin th0| * w0 ^ 2 ≤ (273 / 100 : ℝ) ^ 2 := by
      have hw2 : w0 ^ 2 ≤ (273 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0_abs 2
      exact le_trans (mul_le_mul (Real.abs_sin_le_one th0) hw2 (sq_nonneg _)
        (by norm_num)) (by norm_num)
    have h2 : |Real.cos th0| * |a1R| ≤ 7 / 5 :=
      le_trans (mul_le_mul (Real.abs_cos_le_one th0) ha1R (abs_nonneg _) (by norm_num))
        (by norm_num)
    have hnum : (273 / 100 : ℝ) ^ 2 + 7 / 5 ≤ 886 / 100 := by norm_num
    linarith
  have ha1_err : |toRealQ30 a1 - a1R| ≤ 1401 * invQ := by
    have h : toRealQ30 a1 - a1R = (toRealQ30 sHat - Real.sin th0) + (toRealQ30 uQ - u) := by
      dsimp [a1, a1R]; rw [toRealQ30_add]; ring
    rw [h]
    have := abs_add_le (toRealQ30 sHat - Real.sin th0) (toRealQ30 uQ - u)
    linarith
  have ha2_err : |toRealQ30 a2 - a2R| ≤ 3823 * invQ := by
    have hq : |toRealQ30 (qmulQ30 cHat cW) - toRealQ30 cHat * w0| ≤ invQ :=
      h1Q ▸ (qmulQ30_err cHat cW).1
    have h : toRealQ30 a2 - a2R =
        (toRealQ30 (qmulQ30 cHat cW) - toRealQ30 cHat * w0) +
        (toRealQ30 cHat - Real.cos th0) * w0 := by
      dsimp [a2, a2R, w0]; ring
    rw [h]
    have htri := abs_add_le (toRealQ30 (qmulQ30 cHat cW) - toRealQ30 cHat * w0)
      ((toRealQ30 cHat - Real.cos th0) * w0)
    rw [abs_mul] at htri
    have hmul : |toRealQ30 cHat - Real.cos th0| * |w0| ≤ (1400 * invQ) * (273 / 100) :=
      mul_le_mul hc' hw0_abs (abs_nonneg _) (by positivity)
    linarith
  have ha3_err : |toRealQ30 a3 - a3R| ≤ 14000 * invQ := by
    have hw2_err : |toRealQ30 w2 - w0 ^ 2| ≤ invQ := by
      simpa [sq, w0, h1Q] using (qmulQ30_err cW cW).1
    have hsHat_abs : |toRealQ30 sHat| ≤ 1001 / 1000 := by
      have h2 := abs_sub_le (toRealQ30 sHat) (Real.sin th0) 0
      simp only [sub_zero] at h2
      have h3 : 1400 * invQ ≤ 1 / 1000 := by dsimp [invQ]; unfold q30Scale; norm_num
      linarith [Real.abs_sin_le_one th0]
    have hcHat_abs : |toRealQ30 cHat| ≤ 1001 / 1000 := by
      have h2 := abs_sub_le (toRealQ30 cHat) (Real.cos th0) 0
      simp only [sub_zero] at h2
      have h3 : 1400 * invQ ≤ 1 / 1000 := by dsimp [invQ]; unfold q30Scale; norm_num
      linarith [Real.abs_cos_le_one th0]
    have ht1 : |toRealQ30 (qmulQ30 sHat w2) - Real.sin th0 * w0 ^ 2| ≤ 10500 * invQ := by
      have hq : |toRealQ30 (qmulQ30 sHat w2) - toRealQ30 sHat * toRealQ30 w2| ≤ invQ :=
        h1Q ▸ (qmulQ30_err sHat w2).1
      have hsp : toRealQ30 (qmulQ30 sHat w2) - Real.sin th0 * w0 ^ 2 =
          (toRealQ30 (qmulQ30 sHat w2) - toRealQ30 sHat * toRealQ30 w2) +
          toRealQ30 sHat * (toRealQ30 w2 - w0 ^ 2) +
          (toRealQ30 sHat - Real.sin th0) * w0 ^ 2 := by ring
      have h1 : |toRealQ30 sHat * (toRealQ30 w2 - w0 ^ 2)| ≤ (1001 / 1000) * invQ := by
        rw [abs_mul]; exact mul_le_mul hsHat_abs hw2_err (abs_nonneg _) (by norm_num)
      have h2 : |(toRealQ30 sHat - Real.sin th0) * w0 ^ 2| ≤
          (1400 * invQ) * (273 / 100 : ℝ) ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul hs' (pow_le_pow_left₀ (abs_nonneg _) hw0_abs 2)
          (pow_nonneg (abs_nonneg _) 2) (by positivity)
      have htri : |toRealQ30 (qmulQ30 sHat w2) - Real.sin th0 * w0 ^ 2| ≤
          |toRealQ30 (qmulQ30 sHat w2) - toRealQ30 sHat * toRealQ30 w2| +
          |toRealQ30 sHat * (toRealQ30 w2 - w0 ^ 2)| +
          |(toRealQ30 sHat - Real.sin th0) * w0 ^ 2| := by
        rw [hsp]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have ht2 : |toRealQ30 (qmulQ30 cHat a1) - Real.cos th0 * a1R| ≤ 3500 * invQ := by
      have hq : |toRealQ30 (qmulQ30 cHat a1) - toRealQ30 cHat * toRealQ30 a1| ≤ invQ :=
        h1Q ▸ (qmulQ30_err cHat a1).1
      have hsp : toRealQ30 (qmulQ30 cHat a1) - Real.cos th0 * a1R =
          (toRealQ30 (qmulQ30 cHat a1) - toRealQ30 cHat * toRealQ30 a1) +
          toRealQ30 cHat * (toRealQ30 a1 - a1R) +
          (toRealQ30 cHat - Real.cos th0) * a1R := by ring
      have h1 : |toRealQ30 cHat * (toRealQ30 a1 - a1R)| ≤ (1001 / 1000) * (1401 * invQ) := by
        rw [abs_mul]; exact mul_le_mul hcHat_abs ha1_err (abs_nonneg _) (by norm_num)
      have h2 : |(toRealQ30 cHat - Real.cos th0) * a1R| ≤ (1400 * invQ) * (7 / 5) := by
        rw [abs_mul]; exact mul_le_mul hc' ha1R (abs_nonneg _) (by positivity)
      have htri : |toRealQ30 (qmulQ30 cHat a1) - Real.cos th0 * a1R| ≤
          |toRealQ30 (qmulQ30 cHat a1) - toRealQ30 cHat * toRealQ30 a1| +
          |toRealQ30 cHat * (toRealQ30 a1 - a1R)| +
          |(toRealQ30 cHat - Real.cos th0) * a1R| := by
        rw [hsp]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hsp : toRealQ30 a3 - a3R =
        -(toRealQ30 (qmulQ30 sHat w2) - Real.sin th0 * w0 ^ 2) +
        (toRealQ30 (qmulQ30 cHat a1) - Real.cos th0 * a1R) := by
      dsimp [a3, a3R]; rw [toRealQ30_add, toRealQ30_neg]; ring
    rw [hsp]
    have htri := abs_add_le (-(toRealQ30 (qmulQ30 sHat w2) - Real.sin th0 * w0 ^ 2))
      (toRealQ30 (qmulQ30 cHat a1) - Real.cos th0 * a1R)
    rw [abs_neg] at htri
    linarith
  have hdiv_err : ∀ (z d : Int), (0 : Int) < d →
      |toRealQ30 (tdivInt z d) - toRealQ30 z / (d : ℝ)| ≤ invQ := by
    intro z d hd
    have ht := (tdivInt_real_err z d hd).1
    have heq : toRealQ30 (tdivInt z d) - toRealQ30 z / (d : ℝ) =
        ((tdivInt z d : ℝ) - (z : ℝ) / (d : ℝ)) / (q30Scale : ℝ) := by
      unfold toRealQ30; ring
    rw [heq, abs_div, abs_of_pos hQ0]
    exact div_le_div_of_nonneg_right ht (le_of_lt hQ0)
  have h2600 : 2600 * invQ = toRealQ30 2600 := by dsimp [invQ]; unfold toRealQ30; norm_num; ring
  have h100 : 100 * invQ = toRealQ30 100 := by dsimp [invQ]; unfold toRealQ30; norm_num; ring
  rw [← h2600, ← h100]
  refine ⟨?_, ?_⟩
  · have hd1 := hdiv_err cW 20 (by decide)
    have hd2 := hdiv_err a1 800 (by decide)
    have hd3 := hdiv_err a2 48000 (by decide)
    norm_num at hd1 hd2 hd3
    have hsp : (th0 + w0 * (1 / 20) + a1R * (1 / 20) ^ 2 / 2 + a2R * (1 / 20) ^ 3 / 6 +
        a3R * (1 / 20) ^ 4 / 24) - toRealQ30 cTh' =
        -(toRealQ30 (tdivInt cW 20) - w0 / 20) -
        (toRealQ30 (tdivInt a1 800) - toRealQ30 a1 / 800) -
        (toRealQ30 (tdivInt a2 48000) - toRealQ30 a2 / 48000) +
        (a1R - toRealQ30 a1) / 800 + (a2R - toRealQ30 a2) / 48000 +
        a3R * (1 / 20 : ℝ) ^ 4 / 24 := by
      dsimp [cTh', th0, w0]; rw [toRealQ30_add, toRealQ30_add, toRealQ30_add]; ring
    rw [hsp]
    have h3 : |a3R * (1 / 20 : ℝ) ^ 4 / 24| ≤ 2500 * invQ := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 20 : ℝ) ^ 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      have hnum : (886 / 100 : ℝ) * (1 / 20 : ℝ) ^ 4 / 24 ≤ 2500 * invQ := by
        dsimp [invQ]; unfold q30Scale; norm_num
      linarith
    have htA := abs_add_le
      (-(toRealQ30 (tdivInt cW 20) - w0 / 20) -
        (toRealQ30 (tdivInt a1 800) - toRealQ30 a1 / 800) -
        (toRealQ30 (tdivInt a2 48000) - toRealQ30 a2 / 48000) +
        (a1R - toRealQ30 a1) / 800 + (a2R - toRealQ30 a2) / 48000)
      (a3R * (1 / 20 : ℝ) ^ 4 / 24)
    have htB := abs_add_le
      (-(toRealQ30 (tdivInt cW 20) - w0 / 20) -
        (toRealQ30 (tdivInt a1 800) - toRealQ30 a1 / 800) -
        (toRealQ30 (tdivInt a2 48000) - toRealQ30 a2 / 48000) +
        (a1R - toRealQ30 a1) / 800)
      ((a2R - toRealQ30 a2) / 48000)
    have htC := abs_add_le
      (-(toRealQ30 (tdivInt cW 20) - w0 / 20) -
        (toRealQ30 (tdivInt a1 800) - toRealQ30 a1 / 800) -
        (toRealQ30 (tdivInt a2 48000) - toRealQ30 a2 / 48000))
      ((a1R - toRealQ30 a1) / 800)
    have htD := abs_sub
      (-(toRealQ30 (tdivInt cW 20) - w0 / 20) - (toRealQ30 (tdivInt a1 800) - toRealQ30 a1 / 800))
      (toRealQ30 (tdivInt a2 48000) - toRealQ30 a2 / 48000)
    have htE := abs_sub
      (-(toRealQ30 (tdivInt cW 20) - w0 / 20))
      (toRealQ30 (tdivInt a1 800) - toRealQ30 a1 / 800)
    rw [abs_neg] at htE
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 800), abs_sub_comm a1R] at htC
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 48000), abs_sub_comm a2R] at htB
    linarith
  · have hd1 := hdiv_err a1 20 (by decide)
    have hd2 := hdiv_err a2 800 (by decide)
    have hd3 := hdiv_err a3 48000 (by decide)
    norm_num at hd1 hd2 hd3
    have hsp : (w0 + a1R * (1 / 20) + a2R * (1 / 20) ^ 2 / 2 + a3R * (1 / 20) ^ 3 / 6) -
        toRealQ30 cW' =
        -(toRealQ30 (tdivInt a1 20) - toRealQ30 a1 / 20) -
        (toRealQ30 (tdivInt a2 800) - toRealQ30 a2 / 800) -
        (toRealQ30 (tdivInt a3 48000) - toRealQ30 a3 / 48000) +
        (a1R - toRealQ30 a1) / 20 + (a2R - toRealQ30 a2) / 800 +
        (a3R - toRealQ30 a3) / 48000 := by
      dsimp [cW', w0]; rw [toRealQ30_add, toRealQ30_add, toRealQ30_add]; ring
    rw [hsp]
    have htA := abs_add_le
      (-(toRealQ30 (tdivInt a1 20) - toRealQ30 a1 / 20) -
        (toRealQ30 (tdivInt a2 800) - toRealQ30 a2 / 800) -
        (toRealQ30 (tdivInt a3 48000) - toRealQ30 a3 / 48000) +
        (a1R - toRealQ30 a1) / 20 + (a2R - toRealQ30 a2) / 800)
      ((a3R - toRealQ30 a3) / 48000)
    have htB := abs_add_le
      (-(toRealQ30 (tdivInt a1 20) - toRealQ30 a1 / 20) -
        (toRealQ30 (tdivInt a2 800) - toRealQ30 a2 / 800) -
        (toRealQ30 (tdivInt a3 48000) - toRealQ30 a3 / 48000) +
        (a1R - toRealQ30 a1) / 20)
      ((a2R - toRealQ30 a2) / 800)
    have htC := abs_add_le
      (-(toRealQ30 (tdivInt a1 20) - toRealQ30 a1 / 20) -
        (toRealQ30 (tdivInt a2 800) - toRealQ30 a2 / 800) -
        (toRealQ30 (tdivInt a3 48000) - toRealQ30 a3 / 48000))
      ((a1R - toRealQ30 a1) / 20)
    have htD := abs_sub
      (-(toRealQ30 (tdivInt a1 20) - toRealQ30 a1 / 20) -
        (toRealQ30 (tdivInt a2 800) - toRealQ30 a2 / 800))
      (toRealQ30 (tdivInt a3 48000) - toRealQ30 a3 / 48000)
    have htE := abs_sub
      (-(toRealQ30 (tdivInt a1 20) - toRealQ30 a1 / 20))
      (toRealQ30 (tdivInt a2 800) - toRealQ30 a2 / 800)
    rw [abs_neg] at htE
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_sub_comm a1R] at htC
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 800), abs_sub_comm a2R] at htB
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 48000), abs_sub_comm a3R] at htA
    linarith

private lemma q30Substep_w_sag (th0 w0 u s : ℝ)
    (hw0_abs : |w0| ≤ 273 / 100) (hu : |u| ≤ 2 / 5)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 20) :
    let a1R : ℝ := Real.sin th0 + u
    let a2R : ℝ := Real.cos th0 * w0
    let a3R : ℝ := -Real.sin th0 * w0 ^ 2 + Real.cos th0 * a1R
    let lam : ℝ := s / (1 / 20)
    |(w0 + a1R * s + a2R * s ^ 2 / 2 + a3R * s ^ 3 / 6) -
      ((1 - lam) * w0 + lam * (w0 + a1R * (1 / 20) + a2R * (1 / 20) ^ 2 / 2 +
        a3R * (1 / 20) ^ 3 / 6))| ≤ (|w0| + 7 / 100) / 3200 := by
  intro a1R a2R a3R lam
  have ha1R : |a1R| ≤ 7 / 5 := by
    have := abs_add_le (Real.sin th0) u; linarith [Real.abs_sin_le_one th0]
  have hfac : (w0 + a1R * s + a2R * s ^ 2 / 2 + a3R * s ^ 3 / 6) -
      ((1 - lam) * w0 + lam * (w0 + a1R * (1 / 20) + a2R * (1 / 20) ^ 2 / 2 +
        a3R * (1 / 20) ^ 3 / 6)) =
      s * (s - 1 / 20) * (a2R / 2 + a3R * (s + 1 / 20) / 6) := by
    dsimp [lam]; ring
  rw [hfac, abs_mul]
  have hst_abs : |s * (s - 1 / 20)| ≤ (1 / 20 : ℝ) ^ 2 / 4 := by
    have h0 : 0 ≤ s * (1 / 20 - s) := mul_nonneg hs0 (by linarith)
    rw [show s * (s - 1 / 20) = -(s * (1 / 20 - s)) by ring, abs_neg, abs_of_nonneg h0]
    nlinarith [sq_nonneg (s - 1 / 40)]
  set alpha := w0 * (s + 1 / 20) / 3
  have hcs_ineq : |Real.cos th0 - alpha * Real.sin th0| ≤ 1 + alpha ^ 2 / 2 := by
    have h1 : (Real.cos th0 - alpha * Real.sin th0) ^ 2 ≤ 1 + alpha ^ 2 := by
      have hsc1 := Real.sin_sq_add_cos_sq th0
      nlinarith [sq_nonneg (Real.sin th0 + alpha * Real.cos th0)]
    have h2 : 1 + alpha ^ 2 ≤ (1 + alpha ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (alpha ^ 2)]
    exact abs_le_of_sq_le_sq (le_trans h1 h2) (by positivity)
  have halpha_abs : |alpha| ≤ 91 / 1000 := by
    dsimp [alpha]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (by linarith : 0 ≤ s + 1 / 20)]
    have hm := mul_le_mul hw0_abs (by linarith : s + 1 / 20 ≤ 1 / 10)
      (by linarith) (by norm_num)
    linarith
  have halpha_sq : alpha ^ 2 ≤ (91 / 1000 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) halpha_abs 2
  have hbrack : |a2R / 2 + a3R * (s + 1 / 20) / 6| ≤ (|w0| + 7 / 100) / 2 := by
    have hsp : a2R / 2 + a3R * (s + 1 / 20) / 6 =
        (w0 / 2) * (Real.cos th0 - alpha * Real.sin th0) +
        Real.cos th0 * a1R * (s + 1 / 20) / 6 := by
      dsimp [a2R, a3R, alpha]; ring
    rw [hsp]
    have htri := abs_add_le ((w0 / 2) * (Real.cos th0 - alpha * Real.sin th0))
      (Real.cos th0 * a1R * (s + 1 / 20) / 6)
    have ht1 : |(w0 / 2) * (Real.cos th0 - alpha * Real.sin th0)| ≤
        (|w0| / 2) * (1 + alpha ^ 2 / 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hcs_ineq (by positivity)
    have ht1b : (|w0| / 2) * (alpha ^ 2 / 2) ≤ (273 / 200) * ((91 / 1000 : ℝ) ^ 2 / 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have ht2 : |Real.cos th0 * a1R * (s + 1 / 20) / 6| ≤ (7 / 5) * (1 / 10) / 6 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_nonneg (by linarith : 0 ≤ s + 1 / 20)]
      have hca : |Real.cos th0| * |a1R| ≤ 7 / 5 :=
        le_trans (mul_le_mul (Real.abs_cos_le_one th0) ha1R (abs_nonneg _) (by norm_num))
          (by norm_num)
      have hmul := mul_le_mul hca (by linarith : s + 1 / 20 ≤ 1 / 10) (by linarith) (by norm_num)
      linarith
    have hexp : (|w0| / 2) * (1 + alpha ^ 2 / 2) =
        |w0| / 2 + (|w0| / 2) * (alpha ^ 2 / 2) := by ring
    have hnum : (273 / 200 : ℝ) * ((91 / 1000 : ℝ) ^ 2 / 2) + (7 / 5) * (1 / 10) / 6 ≤
        7 / 200 := by norm_num
    linarith
  have hmul := mul_le_mul hst_abs hbrack (abs_nonneg _) (by positivity)
  linarith

private lemma q30Substep_sound (deltaQ30 uQ : Int) (st : Q30SubstepState)
    (θ ω : ℝ → ℝ) (t₀ u δ : ℝ)
    (hOk' : (q30Substep deltaQ30 uQ st).ok = true)
    (hRth0 : 0 ≤ st.rTh) (hRw0 : 0 ≤ st.rW) (hDQ : 0 ≤ deltaQ30)
    (hδ : δ ≤ toRealQ30 deltaQ30)
    (huQ : |toRealQ30 uQ - u| ≤ toRealQ30 1)
    (hu : |u| ≤ 2 / 5)
    (hInitθ : |θ t₀ - toRealQ30 st.cTh| ≤ toRealQ30 st.rTh)
    (hInitω : |ω t₀ - toRealQ30 st.cW| ≤ toRealQ30 st.rW)
    (hOde : PendulumIntervalODE θ ω t₀ (t₀ + substepPeriod) u δ) :
    let st' := q30Substep deltaQ30 uQ st
    st.ok = true ∧ 0 ≤ st'.rTh ∧ 0 ≤ st'.rW ∧
    |θ (t₀ + substepPeriod) - toRealQ30 st'.cTh| ≤ toRealQ30 st'.rTh ∧
    |ω (t₀ + substepPeriod) - toRealQ30 st'.cW| ≤ toRealQ30 st'.rW ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + substepPeriod),
      toRealQ30 st'.thHullLo ≤ θ t ∧ θ t ≤ toRealQ30 st'.thHullHi ∧
      toRealQ30 st'.wHullLo ≤ ω t ∧ ω t ≤ toRealQ30 st'.wHullHi) := by
  intro st'
  have hst_ok : st.ok = true := by
    by_contra h
    have hf : st.ok = false := Bool.eq_false_iff.mpr h
    dsimp [st', q30Substep] at hOk'
    simp [hf] at hOk'
  have hst'_unfold := hOk'
  dsimp [st', q30Substep] at hst'_unfold
  simp only [hst_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst'_unfold
  have hw_le : ¬ maxCenterOmegaQ30 < iabsInt st.cW := by
    intro hlt; simp [hlt] at hst'_unfold
  simp only [hw_le, ↓reduceIte] at hst'_unfold
  cases hsc : sinCosQ30 st.cTh with
  | none => simp [hsc] at hst'_unfold
  | some p =>
      rcases p with ⟨sHat, cHat⟩
      have hsc_err := sinCosQ30_sound st.cTh sHat cHat hsc
      have hst'_eq : st' =
          let a1 := sHat + uQ
          let a2 := qmulQ30 cHat st.cW
          let w2 := qmulQ30 st.cW st.cW
          let a3 := -qmulQ30 sHat w2 + qmulQ30 cHat a1
          let cTh' := st.cTh + tdivInt st.cW 20 + tdivInt a1 800 + tdivInt a2 48000
          let cW' := st.cW + tdivInt a1 20 + tdivInt a2 800 + tdivInt a3 48000
          let rTh' :=
            cdivInt
              (st.rTh * coshTauQ30 + st.rW * sinhTauQ30 + deltaQ30 * coshTauMinus1Q30)
              q30Scale + rThSubQ30
          let rW' :=
            cdivInt
              (st.rTh * sinhTauQ30 + st.rW * coshTauQ30 + deltaQ30 * sinhTauQ30)
              q30Scale + rWSubQ30
          let sagW := cdivInt (iabsInt st.cW + sagWShiftQ30) 3200
          { ok := true
            cTh := cTh'
            rTh := rTh'
            cW := cW'
            rW := rW'
            thHullLo := min st.thHullLo (min st.cTh cTh' - rTh' - sagThQ30)
            thHullHi := max st.thHullHi (max st.cTh cTh' + rTh' + sagThQ30)
            wHullLo := min st.wHullLo (min st.cW cW' - rW' - sagW)
            wHullHi := max st.wHullHi (max st.cW cW' + rW' + sagW) } := by
        dsimp [st', q30Substep]
        simp [hst_ok, hw_le, hsc]
      have hδ0 : 0 ≤ δ := by
        have hm : t₀ + 1 / 40 ∈ Set.Ioo t₀ (t₀ + substepPeriod) := by
          unfold substepPeriod; constructor <;> linarith
        obtain ⟨_, a, _, ha⟩ := hOde.2.2 _ hm
        exact le_trans (abs_nonneg _) ha
      set th0 : ℝ := toRealQ30 st.cTh
      set w0 : ℝ := toRealQ30 st.cW
      have hw0_abs : |w0| ≤ 273 / 100 := by
        have h1 : toRealQ30 (iabsInt st.cW) ≤ toRealQ30 maxCenterOmegaQ30 :=
          toRealQ30_mono (by omega)
        rw [toRealQ30_iabs] at h1
        have h2 : toRealQ30 maxCenterOmegaQ30 ≤ 273 / 100 := by
          unfold toRealQ30 maxCenterOmegaQ30 q30Scale; norm_num
        exact le_trans h1 h2
      set a1R : ℝ := Real.sin th0 + u
      set a2R : ℝ := Real.cos th0 * w0
      set a3R : ℝ := -Real.sin th0 * w0 ^ 2 + Real.cos th0 * a1R
      let θHat : ℝ → ℝ := fun t =>
        let s := t - t₀
        th0 + w0 * s + a1R * s ^ 2 / 2 + a2R * s ^ 3 / 6 + a3R * s ^ 4 / 24
      let ωHat : ℝ → ℝ := fun t =>
        let s := t - t₀
        w0 + a1R * s + a2R * s ^ 2 / 2 + a3R * s ^ 3 / 6
      have hθHat_cont : Continuous θHat := by unfold θHat; fun_prop
      have hωHat_cont : Continuous ωHat := by unfold ωHat; fun_prop
      have hθHat_deriv : ∀ t : ℝ, HasDerivAt θHat (ωHat t) t := by
        intro t
        have hs : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
        have h1 := ((hasDerivAt_const t th0).add (hs.const_mul w0)).add
          (((hs.pow 2).const_mul a1R).div_const 2)
        have h2 := (h1.add (((hs.pow 3).const_mul a2R).div_const 6)).add
          (((hs.pow 4).const_mul a3R).div_const 24)
        convert h2 using 1
        dsimp [ωHat]; norm_num; ring
      have hωHat_deriv : ∀ t : ℝ,
          HasDerivAt ωHat (a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2) t := by
        intro t
        have hs : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
        have h1 := ((hasDerivAt_const t w0).add (hs.const_mul a1R)).add
          (((hs.pow 2).const_mul a2R).div_const 2)
        convert h1.add (((hs.pow 3).const_mul a3R).div_const 6) using 1
        norm_num; ring
      have hrem_poly := q30Substep_poly_rem th0 w0 u t₀ hw0_abs hu
      have hbar := pendulum_gronwall_poly_barrier (fun x => θ x - θHat x) (fun x => ω x - ωHat x)
        t₀ substepPeriod (toRealQ30 st.rTh) (toRealQ30 st.rW) δ (383 / 10) (384 / 10)
        (by simpa [θHat] using hInitθ) (by simpa [ωHat] using hInitω)
        (fun s hs0 hs1 => by
          unfold substepPeriod at hs1
          have hs2 : s ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
          have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
          nlinarith)
        (hOde.1.sub hθHat_cont.continuousOn) (hOde.2.1.sub hωHat_cont.continuousOn)
        (fun t ht => by
          obtain ⟨hdθ, acc, hdω, hacc⟩ := hOde.2.2 t ht
          refine ⟨hdθ.sub (hθHat_deriv t),
            acc - (a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2),
            hdω.sub (hωHat_deriv t), ?_⟩
          have hlip := Real.abs_sin_sub_sin_le (θ t) (θHat t)
          have hrem := hrem_poly t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
          have hsplit : acc - (a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2) =
              (acc - (Real.sin (θ t) + u)) + (Real.sin (θ t) - Real.sin (θHat t)) +
              (Real.sin (θHat t) + u - (a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2)) := by ring
          have htri : |acc - (a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2)| ≤
              |acc - (Real.sin (θ t) + u)| + |Real.sin (θ t) - Real.sin (θHat t)| +
              |Real.sin (θHat t) + u - (a1R + a2R * (t - t₀) + a3R * (t - t₀) ^ 2 / 2)| := by
            rw [hsplit]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
          linarith)
      have hQ0 : (0 : ℝ) < (q30Scale : ℝ) := q30Scale_pos
      have hcs_tau := cosh_sinh_tau_bounds
      have hRthR0 : 0 ≤ toRealQ30 st.rTh := toRealQ30_nonneg hRth0
      have hRwR0 : 0 ≤ toRealQ30 st.rW := toRealQ30_nonneg hRw0
      have hDQ0 : 0 ≤ toRealQ30 deltaQ30 := toRealQ30_nonneg hDQ
      set a1 := sHat + uQ
      set a2 := qmulQ30 cHat st.cW
      set w2 := qmulQ30 st.cW st.cW
      set a3 := -qmulQ30 sHat w2 + qmulQ30 cHat a1
      set cTh' := st.cTh + tdivInt st.cW 20 + tdivInt a1 800 + tdivInt a2 48000
      set cW' := st.cW + tdivInt a1 20 + tdivInt a2 800 + tdivInt a3 48000
      set rTh' :=
        cdivInt
          (st.rTh * coshTauQ30 + st.rW * sinhTauQ30 + deltaQ30 * coshTauMinus1Q30)
          q30Scale + rThSubQ30
      set rW' :=
        cdivInt
          (st.rTh * sinhTauQ30 + st.rW * coshTauQ30 + deltaQ30 * sinhTauQ30)
          q30Scale + rWSubQ30
      set sagW := cdivInt (iabsInt st.cW + sagWShiftQ30) 3200
      have hcerr := q30Substep_coeff_errs st.cTh st.cW sHat cHat uQ u hw0_abs hu huQ
        hsc_err.1 hsc_err.2
      have h2600Q : toRealQ30 2600 = 2600 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
      have h100Q : toRealQ30 100 = 100 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
      have hcTh'_err : |θHat (t₀ + substepPeriod) - toRealQ30 cTh'| ≤ 2600 / (q30Scale : ℝ) := by
        dsimp only [θHat, substepPeriod, th0, w0, a1R, a2R, a3R, cTh', a1, a2]
        rw [add_sub_cancel_left]
        exact h2600Q ▸ hcerr.1
      have hcW'_err : |ωHat (t₀ + substepPeriod) - toRealQ30 cW'| ≤ 100 / (q30Scale : ℝ) := by
        dsimp only [ωHat, substepPeriod, th0, w0, a1R, a2R, a3R, cW', a1, a2, a3, w2]
        rw [add_sub_cancel_left]
        exact h100Q ▸ hcerr.2
      have hrTh'_ge : toRealQ30 st.rTh * Real.cosh substepPeriod +
          toRealQ30 st.rW * Real.sinh substepPeriod +
          δ * (Real.cosh substepPeriod - 1) +
          (384 / 10 : ℝ) * substepPeriod ^ 5 / 120 + 2600 / (q30Scale : ℝ) ≤
          toRealQ30 rTh' := by
        have hcdiv := (cdivInt_real_bounds
          (st.rTh * coshTauQ30 + st.rW * sinhTauQ30 + deltaQ30 * coshTauMinus1Q30)
          q30Scale (by decide)).1
        have hlin : toRealQ30 st.rTh * toRealQ30 coshTauQ30 +
            toRealQ30 st.rW * toRealQ30 sinhTauQ30 +
            toRealQ30 deltaQ30 * toRealQ30 coshTauMinus1Q30 ≤
            toRealQ30 (cdivInt
              (st.rTh * coshTauQ30 + st.rW * sinhTauQ30 + deltaQ30 * coshTauMinus1Q30)
              q30Scale) := by
          unfold toRealQ30
          have hdiv := div_le_div_of_nonneg_right hcdiv (le_of_lt hQ0)
          have hlhs : ((st.rTh * coshTauQ30 + st.rW * sinhTauQ30 +
              deltaQ30 * coshTauMinus1Q30 : Int) : ℝ) / (q30Scale : ℝ) / (q30Scale : ℝ) =
              (st.rTh : ℝ) / (q30Scale : ℝ) * ((coshTauQ30 : ℝ) / (q30Scale : ℝ)) +
              (st.rW : ℝ) / (q30Scale : ℝ) * ((sinhTauQ30 : ℝ) / (q30Scale : ℝ)) +
              (deltaQ30 : ℝ) / (q30Scale : ℝ) * ((coshTauMinus1Q30 : ℝ) / (q30Scale : ℝ)) := by
            push_cast; ring
          linarith
        have h1 := mul_le_mul_of_nonneg_left hcs_tau.1 hRthR0
        have h2 := mul_le_mul_of_nonneg_left hcs_tau.2.1 hRwR0
        have h3 : δ * (Real.cosh (1 / 20 : ℝ) - 1) ≤
            toRealQ30 deltaQ30 * toRealQ30 coshTauMinus1Q30 :=
          mul_le_mul hδ hcs_tau.2.2 (by linarith [Real.one_le_cosh (1 / 20 : ℝ)]) hDQ0
        have h4 : (384 / 10 : ℝ) * (1 / 20 : ℝ) ^ 5 / 120 + 2600 / (q30Scale : ℝ) ≤
            toRealQ30 rThSubQ30 := by
          unfold toRealQ30 rThSubQ30 q30Scale; norm_num
        dsimp [rTh', substepPeriod]
        rw [toRealQ30_add]
        linarith
      have hrW'_ge : toRealQ30 st.rTh * Real.sinh substepPeriod +
          toRealQ30 st.rW * Real.cosh substepPeriod +
          δ * Real.sinh substepPeriod +
          (384 / 10 : ℝ) * substepPeriod ^ 4 / 24 + 100 / (q30Scale : ℝ) ≤
          toRealQ30 rW' := by
        have hcdiv := (cdivInt_real_bounds
          (st.rTh * sinhTauQ30 + st.rW * coshTauQ30 + deltaQ30 * sinhTauQ30)
          q30Scale (by decide)).1
        have hlin : toRealQ30 st.rTh * toRealQ30 sinhTauQ30 +
            toRealQ30 st.rW * toRealQ30 coshTauQ30 +
            toRealQ30 deltaQ30 * toRealQ30 sinhTauQ30 ≤
            toRealQ30 (cdivInt
              (st.rTh * sinhTauQ30 + st.rW * coshTauQ30 + deltaQ30 * sinhTauQ30)
              q30Scale) := by
          unfold toRealQ30
          have hdiv := div_le_div_of_nonneg_right hcdiv (le_of_lt hQ0)
          have hlhs : ((st.rTh * sinhTauQ30 + st.rW * coshTauQ30 +
              deltaQ30 * sinhTauQ30 : Int) : ℝ) / (q30Scale : ℝ) / (q30Scale : ℝ) =
              (st.rTh : ℝ) / (q30Scale : ℝ) * ((sinhTauQ30 : ℝ) / (q30Scale : ℝ)) +
              (st.rW : ℝ) / (q30Scale : ℝ) * ((coshTauQ30 : ℝ) / (q30Scale : ℝ)) +
              (deltaQ30 : ℝ) / (q30Scale : ℝ) * ((sinhTauQ30 : ℝ) / (q30Scale : ℝ)) := by
            push_cast; ring
          linarith
        have h1 := mul_le_mul_of_nonneg_left hcs_tau.2.1 hRthR0
        have h2 := mul_le_mul_of_nonneg_left hcs_tau.1 hRwR0
        have h3 : δ * Real.sinh (1 / 20 : ℝ) ≤
            toRealQ30 deltaQ30 * toRealQ30 sinhTauQ30 :=
          mul_le_mul hδ hcs_tau.2.1 (Real.sinh_nonneg_iff.mpr (by norm_num)) hDQ0
        have h4 : (384 / 10 : ℝ) * (1 / 20 : ℝ) ^ 4 / 24 + 100 / (q30Scale : ℝ) ≤
            toRealQ30 rWSubQ30 := by
          unfold toRealQ30 rWSubQ30 q30Scale; norm_num
        dsimp [rW', substepPeriod]
        rw [toRealQ30_add]
        linarith
      have hrTh'_nonneg : 0 ≤ rTh' := by
        dsimp [rTh', cdivInt, coshTauQ30, sinhTauQ30, coshTauMinus1Q30, q30Scale, rThSubQ30]
        have hnum : 0 ≤ st.rTh * 1075084281 + st.rW * 53709464 + deltaQ30 * 1342457 := by omega
        have hd0 : 0 ≤ (st.rTh * 1075084281 + st.rW * 53709464 + deltaQ30 * 1342457 +
            1073741824 - 1) / 1073741824 := Int.ediv_nonneg (by omega) (by decide)
        omega
      have hrW'_nonneg : 0 ≤ rW' := by
        dsimp [rW', cdivInt, coshTauQ30, sinhTauQ30, q30Scale, rWSubQ30]
        have hnum : 0 ≤ st.rTh * 53709464 + st.rW * 1075084281 + deltaQ30 * 53709464 := by omega
        have hd0 : 0 ≤ (st.rTh * 53709464 + st.rW * 1075084281 + deltaQ30 * 53709464 +
            1073741824 - 1) / 1073741824 := Int.ediv_nonneg (by omega) (by decide)
        omega
      have hend_bar := hbar (t₀ + substepPeriod) ⟨by unfold substepPeriod; linarith, le_rfl⟩
      simp only [add_sub_cancel_left] at hend_bar
      have hend_θ : |θ (t₀ + substepPeriod) - toRealQ30 cTh'| ≤ toRealQ30 rTh' := by
        have htri := abs_sub_le (θ (t₀ + substepPeriod))
          (θHat (t₀ + substepPeriod)) (toRealQ30 cTh')
        linarith [hend_bar.1, hcTh'_err, hrTh'_ge]
      have hend_ω : |ω (t₀ + substepPeriod) - toRealQ30 cW'| ≤ toRealQ30 rW' := by
        have htri := abs_sub_le (ω (t₀ + substepPeriod)) (ωHat (t₀ + substepPeriod)) (toRealQ30 cW')
        linarith [hend_bar.2, hcW'_err, hrW'_ge]
      have hhull : ∀ t ∈ Set.Icc t₀ (t₀ + substepPeriod),
          toRealQ30 (min st.cTh cTh' - rTh' - sagThQ30) ≤ θ t ∧
          θ t ≤ toRealQ30 (max st.cTh cTh' + rTh' + sagThQ30) ∧
          toRealQ30 (min st.cW cW' - rW' - sagW) ≤ ω t ∧
          ω t ≤ toRealQ30 (max st.cW cW' + rW' + sagW) := by
        intro t ht
        set s := t - t₀
        set τ := substepPeriod
        have hτ : τ = 1 / 20 := rfl
        have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1
        have hs1 : s ≤ 1 / 20 := by linarith [ht.2, hτ]
        set lam := s / (1 / 20)
        have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
        have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
        have hθ_hull : toRealQ30 (min st.cTh cTh' - rTh' - sagThQ30) ≤ θ t ∧
            θ t ≤ toRealQ30 (max st.cTh cTh' + rTh' + sagThQ30) := by
          have hsag := second_order_chord_sag (a := t₀) (b := t₀ + τ) (M := 7 / 5 + δ)
            (by rw [hτ]; linarith) hOde.1 hOde.2.1
            (fun x hx => by
              obtain ⟨hdθ, acc, hdω, hacc⟩ := hOde.2.2 x hx
              refine ⟨hdθ, acc, hdω, ?_⟩
              have hsin := Real.abs_sin_le_one (θ x)
              have hsp : acc = (acc - (Real.sin (θ x) + u)) + Real.sin (θ x) + u := by ring
              have htri1 := abs_add_le ((acc - (Real.sin (θ x) + u)) + Real.sin (θ x)) u
              have htri2 := abs_add_le (acc - (Real.sin (θ x) + u)) (Real.sin (θ x))
              rw [← hsp] at htri1
              linarith)
            t ht
          have hcoef1 : (t₀ + τ - t) / (t₀ + τ - t₀) = 1 - lam := by dsimp [lam, s]; rw [hτ]; ring
          have hcoef2 : (t - t₀) / (t₀ + τ - t₀) = lam := by dsimp [lam, s]; rw [hτ]; ring
          have hprod : (t - t₀) * (t₀ + τ - t) = (1 / 20 : ℝ) ^ 2 * (lam * (1 - lam)) := by
            dsimp [lam, s]; rw [hτ]; ring
          rw [hcoef1, hcoef2, mul_assoc, hprod] at hsag
          have hchord_err : |((1 - lam) * θ t₀ + lam * θ (t₀ + τ)) -
              ((1 - lam) * toRealQ30 st.cTh + lam * toRealQ30 cTh')| ≤
              (1 - lam) * toRealQ30 st.rTh + lam * toRealQ30 rTh' := by
            have hsp : ((1 - lam) * θ t₀ + lam * θ (t₀ + τ)) -
                ((1 - lam) * toRealQ30 st.cTh + lam * toRealQ30 cTh') =
                (1 - lam) * (θ t₀ - toRealQ30 st.cTh) +
                lam * (θ (t₀ + τ) - toRealQ30 cTh') := by ring
            rw [hsp]
            have htri := abs_add_le ((1 - lam) * (θ t₀ - toRealQ30 st.cTh))
              (lam * (θ (t₀ + τ) - toRealQ30 cTh'))
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - lam),
              abs_of_nonneg hlam0] at htri
            have h1 := mul_le_mul_of_nonneg_left hInitθ (by linarith : 0 ≤ 1 - lam)
            have h2 := mul_le_mul_of_nonneg_left hend_θ hlam0
            linarith
          have hr_gap : toRealQ30 st.rTh + δ * ((1 / 20 : ℝ) ^ 2 / 2) ≤ toRealQ30 rTh' := by
            have hc1 : (1 / 20 : ℝ) ^ 2 / 2 ≤ Real.cosh (1 / 20 : ℝ) - 1 := by
              have hch := ge_of_exists_hasDerivAt_nonneg (a := 0) (b := 1 / 20) (by norm_num)
                (by fun_prop : Continuous (fun x : ℝ => Real.cosh x - 1 - x ^ 2 / 2)).continuousOn
                (fun x hx => by
                  have hd : HasDerivAt (fun x : ℝ => Real.cosh x - 1 - x ^ 2 / 2)
                      (Real.sinh x - x) x := by
                    convert ((Real.hasDerivAt_cosh x).sub_const 1).sub
                      ((hasDerivAt_pow 2 x).div_const 2) using 1
                    norm_num
                  refine ⟨_, hd, ?_⟩
                  have hsh := ge_of_exists_hasDerivAt_nonneg (a := 0) (b := x) (le_of_lt hx.1)
                    (Real.continuous_sinh.sub continuous_id).continuousOn
                    (fun y _ => ⟨Real.cosh y - 1, (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y),
                      by linarith [Real.one_le_cosh y]⟩)
                  simp only [Pi.sub_apply, id_eq, Real.sinh_zero, sub_zero] at hsh
                  linarith)
              simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, zero_div] at hch
              linarith
            have h1 : toRealQ30 st.rTh ≤ toRealQ30 st.rTh * Real.cosh (1 / 20 : ℝ) := by
              have := mul_le_mul_of_nonneg_left (Real.one_le_cosh (1 / 20 : ℝ)) hRthR0
              linarith
            have h2 : 0 ≤ toRealQ30 st.rW * Real.sinh (1 / 20 : ℝ) :=
              mul_nonneg hRwR0 (Real.sinh_nonneg_iff.mpr (by norm_num))
            have h3 := mul_le_mul_of_nonneg_left hc1 hδ0
            have h4 : 0 ≤ (384 / 10 : ℝ) * (1 / 20 : ℝ) ^ 5 / 120 + 2600 / (q30Scale : ℝ) := by
              positivity
            rw [hτ] at hrTh'_ge
            linarith
          have hlam_alg : (1 - lam) * toRealQ30 st.rTh + lam * toRealQ30 rTh' +
              (δ / 2) * ((1 / 20 : ℝ) ^ 2 * (lam * (1 - lam))) ≤ toRealQ30 rTh' := by
            have h1 : δ * ((1 / 20 : ℝ) ^ 2 / 2) * lam ≤ toRealQ30 rTh' - toRealQ30 st.rTh := by
              have := mul_le_mul_of_nonneg_left hlam1
                (by positivity : 0 ≤ δ * ((1 / 20 : ℝ) ^ 2 / 2))
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - lam)
            have hid : (1 - lam) * (δ * ((1 / 20 : ℝ) ^ 2 / 2) * lam) =
                (δ / 2) * ((1 / 20 : ℝ) ^ 2 * (lam * (1 - lam))) := by ring
            have hid2 : (1 - lam) * (toRealQ30 rTh' - toRealQ30 st.rTh) =
                toRealQ30 rTh' - ((1 - lam) * toRealQ30 st.rTh + lam * toRealQ30 rTh') := by ring
            linarith
          have hsag_num : (7 / 5 / 2 : ℝ) * ((1 / 20 : ℝ) ^ 2 * (lam * (1 - lam))) ≤
              toRealQ30 sagThQ30 := by
            have hquad : lam * (1 - lam) ≤ 1 / 4 := by
              have : 0 ≤ (lam - 1 / 2) ^ 2 := sq_nonneg _
              linarith
            have h2 : (7 / 5 / 2 : ℝ) * ((1 / 20 : ℝ) ^ 2 * (1 / 4)) ≤ toRealQ30 sagThQ30 := by
              unfold toRealQ30 sagThQ30 q30Scale; norm_num
            linarith
          have hdist : |θ t - ((1 - lam) * toRealQ30 st.cTh + lam * toRealQ30 cTh')| ≤
              toRealQ30 rTh' + toRealQ30 sagThQ30 := by
            have htri := abs_sub_le (θ t) ((1 - lam) * θ t₀ + lam * θ (t₀ + τ))
              ((1 - lam) * toRealQ30 st.cTh + lam * toRealQ30 cTh')
            have hsp : (7 / 5 + δ) / 2 * ((1 / 20 : ℝ) ^ 2 * (lam * (1 - lam))) =
                (7 / 5 / 2 : ℝ) * ((1 / 20 : ℝ) ^ 2 * (lam * (1 - lam))) +
                (δ / 2) * ((1 / 20 : ℝ) ^ 2 * (lam * (1 - lam))) := by ring
            linarith
          have hmin : toRealQ30 (min st.cTh cTh') ≤
              (1 - lam) * toRealQ30 st.cTh + lam * toRealQ30 cTh' := by
            have h1 := mul_le_mul_of_nonneg_left (toRealQ30_mono (min_le_left st.cTh cTh'))
              (by linarith : 0 ≤ 1 - lam)
            have h2 := mul_le_mul_of_nonneg_left (toRealQ30_mono (min_le_right st.cTh cTh')) hlam0
            linarith
          have hmax : (1 - lam) * toRealQ30 st.cTh + lam * toRealQ30 cTh' ≤
              toRealQ30 (max st.cTh cTh') := by
            have h1 := mul_le_mul_of_nonneg_left (toRealQ30_mono (le_max_left st.cTh cTh'))
              (by linarith : 0 ≤ 1 - lam)
            have h2 := mul_le_mul_of_nonneg_left (toRealQ30_mono (le_max_right st.cTh cTh')) hlam0
            linarith
          simp only [toRealQ30_sub, toRealQ30_add]
          have hab := abs_le.mp hdist
          exact ⟨by linarith, by linarith⟩
        have hω_hull : toRealQ30 (min st.cW cW' - rW' - sagW) ≤ ω t ∧
            ω t ≤ toRealQ30 (max st.cW cW' + rW' + sagW) := by
          have hbar_t := (hbar t ht).2
          have hcosh_mono : Real.cosh s ≤ Real.cosh τ :=
            ge_of_exists_hasDerivAt_nonneg (by rw [hτ]; exact hs1) Real.continuous_cosh.continuousOn
              (fun x hx => ⟨Real.sinh x, Real.hasDerivAt_cosh x,
                Real.sinh_nonneg_iff.mpr (le_trans hs0 (le_of_lt hx.1))⟩)
          have hsinh_mono : Real.sinh s ≤ Real.sinh τ :=
            ge_of_exists_hasDerivAt_nonneg (by rw [hτ]; exact hs1) Real.continuous_sinh.continuousOn
              (fun x hx => ⟨Real.cosh x, Real.hasDerivAt_sinh x,
                by linarith [Real.one_le_cosh x]⟩)
          have hs4 : s ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ hs0 (by rw [hτ]; exact hs1) 4
          have hbar_le : |ω t - ωHat t| + lam * |ωHat (t₀ + τ) - toRealQ30 cW'| ≤
              toRealQ30 rW' := by
            have h1 := mul_le_mul_of_nonneg_left hsinh_mono hRthR0
            have h2 := mul_le_mul_of_nonneg_left hcosh_mono hRwR0
            have h3 := mul_le_mul_of_nonneg_left hsinh_mono hδ0
            have h4 : lam * |ωHat (t₀ + τ) - toRealQ30 cW'| ≤ 100 / (q30Scale : ℝ) := by
              have := mul_le_mul hlam1 hcW'_err (abs_nonneg _) (by norm_num); linarith
            linarith [hbar_t, hrW'_ge]
          have hωHat_sag : |ωHat t - ((1 - lam) * w0 + lam * ωHat (t₀ + τ))| ≤
              toRealQ30 sagW := by
            have hsag_p : |ωHat t - ((1 - lam) * w0 + lam * ωHat (t₀ + τ))| ≤
                (|w0| + 7 / 100) / 3200 := by
              dsimp only [ωHat, lam, s, a1R, a2R, a3R]
              rw [hτ, add_sub_cancel_left]
              exact q30Substep_w_sag th0 w0 u (t - t₀) hw0_abs hu hs0 hs1
            have hsagW_ge : (|w0| + 7 / 100) / 3200 ≤ toRealQ30 sagW := by
              have hcdiv := (cdivInt_real_bounds (iabsInt st.cW + sagWShiftQ30) 3200 (by decide)).1
              have h1 : (toRealQ30 (iabsInt st.cW) + toRealQ30 sagWShiftQ30) / 3200 ≤
                  toRealQ30 sagW := by
                dsimp [sagW]; unfold toRealQ30
                have hdiv := div_le_div_of_nonneg_right hcdiv (le_of_lt hQ0)
                have heq : ((iabsInt st.cW + sagWShiftQ30 : Int) : ℝ) / (3200 : ℝ) /
                    (q30Scale : ℝ) =
                    ((iabsInt st.cW : ℝ) / (q30Scale : ℝ) +
                      (sagWShiftQ30 : ℝ) / (q30Scale : ℝ)) / 3200 := by
                  push_cast; ring
                linarith
              rw [toRealQ30_iabs] at h1
              have hshift : (7 / 100 : ℝ) ≤ toRealQ30 sagWShiftQ30 := by
                unfold toRealQ30 sagWShiftQ30 q30Scale; norm_num
              linarith
            exact le_trans hsag_p hsagW_ge
          have hdist : |ω t - ((1 - lam) * toRealQ30 st.cW + lam * toRealQ30 cW')| ≤
              toRealQ30 rW' + toRealQ30 sagW := by
            have hsp : ω t - ((1 - lam) * toRealQ30 st.cW + lam * toRealQ30 cW') =
                (ω t - ωHat t) + (ωHat t - ((1 - lam) * w0 + lam * ωHat (t₀ + τ))) +
                lam * (ωHat (t₀ + τ) - toRealQ30 cW') := by
              dsimp [w0]; ring
            have htri : |ω t - ((1 - lam) * toRealQ30 st.cW + lam * toRealQ30 cW')| ≤
                |ω t - ωHat t| + |ωHat t - ((1 - lam) * w0 + lam * ωHat (t₀ + τ))| +
                |lam * (ωHat (t₀ + τ) - toRealQ30 cW')| := by
              rw [hsp]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
            rw [abs_mul, abs_of_nonneg hlam0] at htri
            linarith
          have hmin : toRealQ30 (min st.cW cW') ≤
              (1 - lam) * toRealQ30 st.cW + lam * toRealQ30 cW' := by
            have h1 := mul_le_mul_of_nonneg_left (toRealQ30_mono (min_le_left st.cW cW'))
              (by linarith : 0 ≤ 1 - lam)
            have h2 := mul_le_mul_of_nonneg_left (toRealQ30_mono (min_le_right st.cW cW')) hlam0
            linarith
          have hmax : (1 - lam) * toRealQ30 st.cW + lam * toRealQ30 cW' ≤
              toRealQ30 (max st.cW cW') := by
            have h1 := mul_le_mul_of_nonneg_left (toRealQ30_mono (le_max_left st.cW cW'))
              (by linarith : 0 ≤ 1 - lam)
            have h2 := mul_le_mul_of_nonneg_left (toRealQ30_mono (le_max_right st.cW cW')) hlam0
            linarith
          simp only [toRealQ30_sub, toRealQ30_add]
          have hab := abs_le.mp hdist
          exact ⟨by linarith, by linarith⟩
        exact ⟨hθ_hull.1, hθ_hull.2, hω_hull.1, hω_hull.2⟩
      rw [hst'_eq]
      refine ⟨hst_ok, hrTh'_nonneg, hrW'_nonneg, hend_θ, hend_ω, fun t ht => ?_⟩
      have hh := hhull t ht
      refine ⟨le_trans (toRealQ30_mono (min_le_right _ _)) hh.1,
        le_trans hh.2.1 (toRealQ30_mono (le_max_right _ _)),
        le_trans (toRealQ30_mono (min_le_right _ _)) hh.2.2.1,
        le_trans hh.2.2.2 (toRealQ30_mono (le_max_right _ _))⟩

private lemma pendulumIntervalODE_sub {θ ω : ℝ → ℝ} {a b c d u δ : ℝ}
    (hOde : PendulumIntervalODE θ ω a b u δ) (hac : a ≤ c) (hdb : d ≤ b) :
    PendulumIntervalODE θ ω c d u δ :=
  ⟨hOde.1.mono (Set.Icc_subset_Icc hac hdb),
   hOde.2.1.mono (Set.Icc_subset_Icc hac hdb),
   fun t ht => hOde.2.2 t ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩⟩

private lemma pendulumIntervalODE_shift {θ ω : ℝ → ℝ} {t₀ t₁ u δ : ℝ} (kShift : Int)
    (hOde : PendulumIntervalODE θ ω t₀ t₁ u δ) :
    PendulumIntervalODE (fun t => θ t - (kShift : ℝ) * (2 * Real.pi)) ω t₀ t₁ u δ := by
  refine ⟨hOde.1.sub continuousOn_const, hOde.2.1, fun t ht => ?_⟩
  obtain ⟨hdθ, a, hdω, ha⟩ := hOde.2.2 t ht
  refine ⟨hdθ.sub_const _, a, hdω, ?_⟩
  have hsin : Real.sin (θ t - (kShift : ℝ) * (2 * Real.pi)) = Real.sin (θ t) := by
    have h := Real.sin_add_int_mul_two_pi (θ t) (-kShift)
    push_cast at h
    convert h using 2
    ring
  rwa [hsin]

private lemma q30Substep_hull_mono (deltaQ30 uQ : Int) (st : Q30SubstepState)
    (hOk' : (q30Substep deltaQ30 uQ st).ok = true) :
    (q30Substep deltaQ30 uQ st).thHullLo ≤ st.thHullLo ∧
    st.thHullHi ≤ (q30Substep deltaQ30 uQ st).thHullHi ∧
    (q30Substep deltaQ30 uQ st).wHullLo ≤ st.wHullLo ∧
    st.wHullHi ≤ (q30Substep deltaQ30 uQ st).wHullHi := by
  dsimp [q30Substep] at hOk' ⊢
  cases hok : st.ok
  · simp [hok] at hOk'
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk' ⊢
    by_cases hw : maxCenterOmegaQ30 < iabsInt st.cW
    · simp [hw] at hOk'
    · simp only [hw, ↓reduceIte] at hOk' ⊢
      cases hsc : sinCosQ30 st.cTh with
      | none => simp [hsc] at hOk'
      | some p =>
          exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩

private lemma foldFin_four {α : Type} (f : α → Fin 4 → α) (init : α) :
    foldFin 4 f init =
      f (f (f (f init ⟨0, by omega⟩) ⟨1, by omega⟩) ⟨2, by omega⟩) ⟨3, by omega⟩ := rfl

private lemma q30Substep_r_pos (deltaQ30 uQ : Int) (st : Q30SubstepState)
    (hOk' : (q30Substep deltaQ30 uQ st).ok = true)
    (hRth0 : 0 ≤ st.rTh) (hRw0 : 0 ≤ st.rW) (hDQ : 0 ≤ deltaQ30) :
    0 < (q30Substep deltaQ30 uQ st).rTh ∧ 0 < (q30Substep deltaQ30 uQ st).rW := by
  dsimp [q30Substep] at hOk' ⊢
  cases hok : st.ok
  · simp [hok] at hOk'
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk' ⊢
    by_cases hw : maxCenterOmegaQ30 < iabsInt st.cW
    · simp [hw] at hOk'
    · simp only [hw, ↓reduceIte] at hOk' ⊢
      cases hsc : sinCosQ30 st.cTh with
      | none => simp [hsc] at hOk'
      | some p =>
          dsimp [cdivInt, coshTauQ30, sinhTauQ30, coshTauMinus1Q30, q30Scale, rThSubQ30, rWSubQ30]
          have h1 : 0 ≤ (st.rTh * 1075084281 + st.rW * 53709464 + deltaQ30 * 1342457 +
              1073741824 - 1) / 1073741824 := Int.ediv_nonneg (by omega) (by decide)
          have h2 : 0 ≤ (st.rTh * 53709464 + st.rW * 1075084281 + deltaQ30 * 53709464 +
              1073741824 - 1) / 1073741824 := Int.ediv_nonneg (by omega) (by decide)
          omega

private lemma q30_flow_step_end_cells (nθ nω : ℕ) (hnθ : 0 < nθ) (hnω : 0 < nω)
    (st4 : Q30SubstepState) (θEnd ωEnd : ℝ) (kShift : Int)
    (hEndθ : |θEnd - (kShift : ℝ) * (2 * Real.pi) - toRealQ30 st4.cTh| ≤ toRealQ30 st4.rTh)
    (hEndω : |ωEnd - toRealQ30 st4.cW| ≤ toRealQ30 st4.rW)
    (hRth : 0 < st4.rTh) (hRw : 0 < st4.rW)
    (hInBounds : ¬ (st4.cW - st4.rW < -wMaxQ30 ∨ wMaxQ30 < st4.cW + st4.rW)) :
    let nt : Int := (nθ : Int)
    let nw : Int := (nω : Int)
    let thEndLo := st4.cTh - st4.rTh
    let thEndHi := st4.cTh + st4.rTh
    let wEndLo := st4.cW - st4.rW
    let wEndHi := st4.cW + st4.rW
    let res : Q30FlowResult :=
      { ok := st4.ok && !decide (wEndLo < -wMaxQ30 ∨ wMaxQ30 < wEndHi)
        pLo := if 0 ≤ thEndLo then fdivInt (nt * (piHiQ30 + thEndLo)) (2 * piHiQ30)
          else fdivInt (nt * (piLoQ30 + thEndLo)) (2 * piLoQ30)
        pHi := if 0 ≤ thEndHi then cdivInt (nt * (piLoQ30 + thEndHi)) (2 * piLoQ30) - 1
          else cdivInt (nt * (piHiQ30 + thEndHi)) (2 * piHiQ30) - 1
        jLo := fdivInt (nw * (wEndLo + wMaxQ30)) (2 * wMaxQ30)
        jHi := cdivInt (nw * (wEndHi + wMaxQ30)) (2 * wMaxQ30) - 1
        thetaHullLo := st4.thHullLo
        thetaHullHi := st4.thHullHi
        omegaHullLo := st4.wHullLo
        omegaHullHi := st4.wHullHi }
    ∃ (i' : Fin nθ) (j' : Fin nω),
      InFlowEndCells nθ nω res i' j' ∧ InCell nθ nω i' j' θEnd ωEnd := by
  intro nt nw thEndLo thEndHi wEndLo wEndHi res
  have hnθR : (0 : ℝ) < (nθ : ℝ) := by exact_mod_cast hnθ
  have hnωR : (0 : ℝ) < (nω : ℝ) := by exact_mod_cast hnω
  have hQ0 : (0 : ℝ) < (q30Scale : ℝ) := q30Scale_pos
  set θsEnd : ℝ := θEnd - (kShift : ℝ) * (2 * Real.pi)
  have hth_in : toRealQ30 thEndLo ≤ θsEnd ∧ θsEnd ≤ toRealQ30 thEndHi := by
    have h := abs_le.mp hEndθ
    dsimp [thEndLo, thEndHi]; rw [toRealQ30_sub, toRealQ30_add]
    exact ⟨by linarith, by linarith⟩
  have hw_in : toRealQ30 wEndLo ≤ ωEnd ∧ ωEnd ≤ toRealQ30 wEndHi := by
    have h := abs_le.mp hEndω
    dsimp [wEndLo, wEndHi]; rw [toRealQ30_sub, toRealQ30_add]
    exact ⟨by linarith, by linarith⟩
  have hth_strict : toRealQ30 thEndLo < toRealQ30 thEndHi := by
    unfold toRealQ30
    apply div_lt_div_of_pos_right _ hQ0
    exact_mod_cast (show thEndLo < thEndHi by dsimp [thEndLo, thEndHi]; omega)
  have hw_strict : toRealQ30 wEndLo < toRealQ30 wEndHi := by
    unfold toRealQ30
    apply div_lt_div_of_pos_right _ hQ0
    exact_mod_cast (show wEndLo < wEndHi by dsimp [wEndLo, wEndHi]; omega)
  have hpi := pi_q30_bounds
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set xTh : ℝ := (nθ : ℝ) * (θsEnd + Real.pi) / (2 * Real.pi)
  set pLo := res.pLo
  set pHi := res.pHi
  set jLo := res.jLo
  set jHi := res.jHi
  have hpLo_le : (pLo : ℝ) ≤ xTh ∧ (toRealQ30 thEndLo < θsEnd → (pLo : ℝ) < xTh) := by
    have hden_hi : (0 : Int) < 2 * piHiQ30 := by decide
    have hden_lo : (0 : Int) < 2 * piLoQ30 := by decide
    have hpiHi_pos : (0 : ℝ) < toRealQ30 piHiQ30 := lt_trans hpi_pos hpi.2.1
    have hpiLo_pos : (0 : ℝ) < toRealQ30 piLoQ30 := by
      unfold toRealQ30 piLoQ30 q30Scale; norm_num
    dsimp only [pLo, res]
    by_cases h0 : 0 ≤ thEndLo
    · simp only [h0, ↓reduceIte]
      have hf := (fdivInt_real_bounds (nt * (piHiQ30 + thEndLo)) (2 * piHiQ30) hden_hi).1
      have hLHS : ((nt * (piHiQ30 + thEndLo) : Int) : ℝ) / ((2 * piHiQ30 : Int) : ℝ) =
          (nθ : ℝ) * (1 / 2 + toRealQ30 thEndLo / (2 * toRealQ30 piHiQ30)) := by
        unfold toRealQ30; dsimp [nt]; push_cast
        have h1 : (piHiQ30 : ℝ) ≠ 0 := by unfold piHiQ30; norm_num
        have h2 : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
        field_simp [h1, h2]
      have hx_eq : xTh = (nθ : ℝ) * (1 / 2 + θsEnd / (2 * Real.pi)) := by
        dsimp [xTh]; field_simp [ne_of_gt hpi_pos]; ring
      have hth0R : 0 ≤ toRealQ30 thEndLo := toRealQ30_nonneg h0
      have hdiv1 : toRealQ30 thEndLo / (2 * toRealQ30 piHiQ30) ≤
          toRealQ30 thEndLo / (2 * Real.pi) :=
        div_le_div_of_nonneg_left hth0R (by linarith) (by linarith [hpi.2.1])
      have hdiv2 : toRealQ30 thEndLo / (2 * Real.pi) ≤ θsEnd / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hth_in.1 (by linarith)
      refine ⟨by
          rw [hx_eq]
          have hm := mul_le_mul_of_nonneg_left (by linarith :
            1 / 2 + toRealQ30 thEndLo / (2 * toRealQ30 piHiQ30) ≤ 1 / 2 + θsEnd / (2 * Real.pi))
            (le_of_lt hnθR)
          linarith,
        fun hlt => by
          have hdiv2' : toRealQ30 thEndLo / (2 * Real.pi) < θsEnd / (2 * Real.pi) :=
            div_lt_div_of_pos_right hlt (by linarith)
          rw [hx_eq]
          have hm := mul_lt_mul_of_pos_left (by linarith :
            1 / 2 + toRealQ30 thEndLo / (2 * toRealQ30 piHiQ30) < 1 / 2 + θsEnd / (2 * Real.pi))
            hnθR
          linarith⟩
    · simp only [h0, ↓reduceIte]
      have hf := (fdivInt_real_bounds (nt * (piLoQ30 + thEndLo)) (2 * piLoQ30) hden_lo).1
      have hLHS : ((nt * (piLoQ30 + thEndLo) : Int) : ℝ) / ((2 * piLoQ30 : Int) : ℝ) =
          (nθ : ℝ) * (1 / 2 + toRealQ30 thEndLo / (2 * toRealQ30 piLoQ30)) := by
        unfold toRealQ30; dsimp [nt]; push_cast
        have h1 : (piLoQ30 : ℝ) ≠ 0 := by unfold piLoQ30; norm_num
        have h2 : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
        field_simp [h1, h2]
      have hx_eq : xTh = (nθ : ℝ) * (1 / 2 + θsEnd / (2 * Real.pi)) := by
        dsimp [xTh]; field_simp [ne_of_gt hpi_pos]; ring
      have hth0R : toRealQ30 thEndLo < 0 := by
        unfold toRealQ30
        exact div_neg_of_neg_of_pos (by exact_mod_cast (show thEndLo < 0 by omega)) hQ0
      have hdiv1 : toRealQ30 thEndLo / (2 * toRealQ30 piLoQ30) <
          toRealQ30 thEndLo / (2 * Real.pi) := by
        have hpos : 0 < -toRealQ30 thEndLo := by linarith
        have hlt : (-toRealQ30 thEndLo) / (2 * Real.pi) <
            (-toRealQ30 thEndLo) / (2 * toRealQ30 piLoQ30) :=
          div_lt_div_of_pos_left hpos (by linarith) (by linarith [hpi.1])
        rw [neg_div, neg_div] at hlt
        linarith
      have hdiv2 : toRealQ30 thEndLo / (2 * Real.pi) ≤ θsEnd / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hth_in.1 (by linarith)
      have hm := mul_lt_mul_of_pos_left (by linarith :
        1 / 2 + toRealQ30 thEndLo / (2 * toRealQ30 piLoQ30) < 1 / 2 + θsEnd / (2 * Real.pi)) hnθR
      refine ⟨by rw [hx_eq]; linarith, fun _ => by rw [hx_eq]; linarith⟩
  have hpHi_ge : xTh ≤ (pHi : ℝ) + 1 ∧ (θsEnd < toRealQ30 thEndHi → xTh < (pHi : ℝ) + 1) := by
    have hden_hi : (0 : Int) < 2 * piHiQ30 := by decide
    have hden_lo : (0 : Int) < 2 * piLoQ30 := by decide
    have hpiHi_pos : (0 : ℝ) < toRealQ30 piHiQ30 := lt_trans hpi_pos hpi.2.1
    have hpiLo_pos : (0 : ℝ) < toRealQ30 piLoQ30 := by
      unfold toRealQ30 piLoQ30 q30Scale; norm_num
    dsimp only [pHi, res]
    by_cases h0 : 0 ≤ thEndHi
    · simp only [h0, ↓reduceIte, Int.cast_sub, Int.cast_one, sub_add_cancel]
      have hc := (cdivInt_real_bounds (nt * (piLoQ30 + thEndHi)) (2 * piLoQ30) hden_lo).1
      have hRHS : ((nt * (piLoQ30 + thEndHi) : Int) : ℝ) / ((2 * piLoQ30 : Int) : ℝ) =
          (nθ : ℝ) * (1 / 2 + toRealQ30 thEndHi / (2 * toRealQ30 piLoQ30)) := by
        unfold toRealQ30; dsimp [nt]; push_cast
        have h1 : (piLoQ30 : ℝ) ≠ 0 := by unfold piLoQ30; norm_num
        have h2 : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
        field_simp [h1, h2]
      have hx_eq : xTh = (nθ : ℝ) * (1 / 2 + θsEnd / (2 * Real.pi)) := by
        dsimp [xTh]; field_simp [ne_of_gt hpi_pos]; ring
      have hth0R : 0 ≤ toRealQ30 thEndHi := toRealQ30_nonneg h0
      have hdiv1 : toRealQ30 thEndHi / (2 * Real.pi) ≤
          toRealQ30 thEndHi / (2 * toRealQ30 piLoQ30) :=
        div_le_div_of_nonneg_left hth0R (by linarith) (by linarith [hpi.1])
      have hdiv2 : θsEnd / (2 * Real.pi) ≤ toRealQ30 thEndHi / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hth_in.2 (by linarith)
      refine ⟨by
          rw [hx_eq]
          have hm := mul_le_mul_of_nonneg_left (by linarith :
            1 / 2 + θsEnd / (2 * Real.pi) ≤ 1 / 2 + toRealQ30 thEndHi / (2 * toRealQ30 piLoQ30))
            (le_of_lt hnθR)
          linarith,
        fun hlt => by
          have hdiv2' : θsEnd / (2 * Real.pi) < toRealQ30 thEndHi / (2 * Real.pi) :=
            div_lt_div_of_pos_right hlt (by linarith)
          rw [hx_eq]
          have hm := mul_lt_mul_of_pos_left (by linarith :
            1 / 2 + θsEnd / (2 * Real.pi) < 1 / 2 + toRealQ30 thEndHi / (2 * toRealQ30 piLoQ30))
            hnθR
          linarith⟩
    · simp only [h0, ↓reduceIte, Int.cast_sub, Int.cast_one, sub_add_cancel]
      have hc := (cdivInt_real_bounds (nt * (piHiQ30 + thEndHi)) (2 * piHiQ30) hden_hi).1
      have hRHS : ((nt * (piHiQ30 + thEndHi) : Int) : ℝ) / ((2 * piHiQ30 : Int) : ℝ) =
          (nθ : ℝ) * (1 / 2 + toRealQ30 thEndHi / (2 * toRealQ30 piHiQ30)) := by
        unfold toRealQ30; dsimp [nt]; push_cast
        have h1 : (piHiQ30 : ℝ) ≠ 0 := by unfold piHiQ30; norm_num
        have h2 : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
        field_simp [h1, h2]
      have hx_eq : xTh = (nθ : ℝ) * (1 / 2 + θsEnd / (2 * Real.pi)) := by
        dsimp [xTh]; field_simp [ne_of_gt hpi_pos]; ring
      have hth0R : toRealQ30 thEndHi < 0 := by
        unfold toRealQ30
        exact div_neg_of_neg_of_pos (by exact_mod_cast (show thEndHi < 0 by omega)) hQ0
      have hdiv1 : toRealQ30 thEndHi / (2 * Real.pi) <
          toRealQ30 thEndHi / (2 * toRealQ30 piHiQ30) := by
        have hpos : 0 < -toRealQ30 thEndHi := by linarith
        have hlt : (-toRealQ30 thEndHi) / (2 * toRealQ30 piHiQ30) <
            (-toRealQ30 thEndHi) / (2 * Real.pi) :=
          div_lt_div_of_pos_left hpos (by linarith) (by linarith [hpi.2.1])
        rw [neg_div, neg_div] at hlt
        linarith
      have hdiv2 : θsEnd / (2 * Real.pi) ≤ toRealQ30 thEndHi / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hth_in.2 (by linarith)
      have hm := mul_lt_mul_of_pos_left (by linarith :
        1 / 2 + θsEnd / (2 * Real.pi) < 1 / 2 + toRealQ30 thEndHi / (2 * toRealQ30 piHiQ30)) hnθR
      refine ⟨by rw [hx_eq]; linarith, fun _ => by rw [hx_eq]; linarith⟩
  have hp_exists : ∃ p : Int, pLo ≤ p ∧ p ≤ pHi ∧ (p : ℝ) ≤ xTh ∧ xTh ≤ (p : ℝ) + 1 := by
    by_cases hlt : θsEnd < toRealQ30 thEndHi
    · refine ⟨Int.floor xTh, ?_, ?_, Int.floor_le xTh, le_of_lt (Int.lt_floor_add_one xTh)⟩
      · exact Int.le_floor.mpr hpLo_le.1
      · have h1 : (Int.floor xTh : ℝ) < ((pHi + 1 : Int) : ℝ) := by
          push_cast; exact lt_of_le_of_lt (Int.floor_le xTh) (hpHi_ge.2 hlt)
        have h2 : Int.floor xTh < pHi + 1 := by exact_mod_cast h1
        omega
    · have hgt : toRealQ30 thEndLo < θsEnd := by linarith
      refine ⟨Int.ceil xTh - 1, ?_, ?_, ?_, ?_⟩
      · have h1 : (pLo : ℝ) < (Int.ceil xTh : ℝ) :=
          lt_of_lt_of_le (hpLo_le.2 hgt) (Int.le_ceil xTh)
        have h2 : pLo < Int.ceil xTh := by exact_mod_cast h1
        omega
      · have h1 : Int.ceil xTh ≤ pHi + 1 := Int.ceil_le.mpr (by push_cast; exact hpHi_ge.1)
        omega
      · push_cast; linarith [Int.ceil_lt_add_one xTh]
      · push_cast; linarith [Int.le_ceil xTh]
  obtain ⟨p, hpLo, hpHi, hpx1, hpx2⟩ := hp_exists
  set i' : Fin nθ := wrapMod nθ hnθ p
  have hi'_mod : p.emod (nθ : Int) = (i'.val : Int) := by
    dsimp [i', wrapMod]
    have hnn := Int.emod_nonneg p (Int.ne_of_gt (by exact_mod_cast hnθ : (0 : Int) < nθ))
    exact (Int.toNat_of_nonneg hnn).symm
  have hi'_in : InAngleCell nθ i' θEnd := by
    refine ⟨kShift + p / (nθ : Int), ?_⟩
    have hdiv : (nθ : Int) * (p / (nθ : Int)) + p.emod (nθ : Int) = p :=
      Int.mul_ediv_add_emod p (nθ : Int)
    have hp_eq : (p : ℝ) = (nθ : ℝ) * ((p / (nθ : Int) : Int) : ℝ) + (i'.val : ℝ) := by
      have h1 : (nθ : Int) * (p / (nθ : Int)) + (i'.val : Int) = p := by rw [← hi'_mod]; exact hdiv
      have h2 : (((nθ : Int) * (p / (nθ : Int)) + (i'.val : Int) : Int) : ℝ) = (p : ℝ) := by
        exact_mod_cast h1
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at h2
      linarith
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * Real.pi)).mp hpx1
    have h2 := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * Real.pi)).mp hpx2
    unfold InAngleCellWithShift
    dsimp [θsEnd] at h1 h2
    rw [hp_eq] at h1 h2
    rw [Int.cast_add]
    exact ⟨by nlinarith, by nlinarith⟩
  have hwMax_eq : toRealQ30 wMaxQ30 = omegaMax := by
    unfold toRealQ30 wMaxQ30 q30Scale omegaMax; norm_num
  have hwEndLo_ge : -wMaxQ30 ≤ wEndLo := by push Not at hInBounds; exact hInBounds.1
  have hwEndHi_le : wEndHi ≤ wMaxQ30 := by push Not at hInBounds; exact hInBounds.2
  set yW : ℝ := (nω : ℝ) * (ωEnd + omegaMax) / (2 * omegaMax)
  have hjLo_le : (jLo : ℝ) ≤ yW ∧ (toRealQ30 wEndLo < ωEnd → (jLo : ℝ) < yW) := by
    have hden : (0 : Int) < 2 * wMaxQ30 := by decide
    have hf := (fdivInt_real_bounds (nw * (wEndLo + wMaxQ30)) (2 * wMaxQ30) hden).1
    have hLHS : ((nw * (wEndLo + wMaxQ30) : Int) : ℝ) / ((2 * wMaxQ30 : Int) : ℝ) =
        (nω : ℝ) * (toRealQ30 wEndLo + omegaMax) / (2 * omegaMax) := by
      rw [← hwMax_eq]; unfold toRealQ30; dsimp [nw]; push_cast
      have h1 : (wMaxQ30 : ℝ) ≠ 0 := by unfold wMaxQ30; norm_num
      have h2 : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
      field_simp [h1, h2]
    have h2om : (0 : ℝ) < 2 * omegaMax := by unfold omegaMax; norm_num
    dsimp only [jLo, res]
    refine ⟨by
        have hle := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : toRealQ30 wEndLo + omegaMax ≤ ωEnd + omegaMax)
            (le_of_lt hnωR)) (le_of_lt h2om)
        dsimp [yW]; linarith,
      fun hlt => by
        have hlt2 : (nω : ℝ) * (toRealQ30 wEndLo + omegaMax) / (2 * omegaMax) < yW :=
          div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_left (by linarith : toRealQ30 wEndLo + omegaMax < ωEnd + omegaMax)
              hnωR) h2om
        linarith⟩
  have hjHi_ge : yW ≤ (jHi : ℝ) + 1 ∧ (ωEnd < toRealQ30 wEndHi → yW < (jHi : ℝ) + 1) := by
    have hden : (0 : Int) < 2 * wMaxQ30 := by decide
    have hc := (cdivInt_real_bounds (nw * (wEndHi + wMaxQ30)) (2 * wMaxQ30) hden).1
    have hRHS : ((nw * (wEndHi + wMaxQ30) : Int) : ℝ) / ((2 * wMaxQ30 : Int) : ℝ) =
        (nω : ℝ) * (toRealQ30 wEndHi + omegaMax) / (2 * omegaMax) := by
      rw [← hwMax_eq]; unfold toRealQ30; dsimp [nw]; push_cast
      have h1 : (wMaxQ30 : ℝ) ≠ 0 := by unfold wMaxQ30; norm_num
      have h2 : (q30Scale : ℝ) ≠ 0 := ne_of_gt hQ0
      field_simp [h1, h2]
    have h2om : (0 : ℝ) < 2 * omegaMax := by unfold omegaMax; norm_num
    dsimp only [jHi, res]
    simp only [Int.cast_sub, Int.cast_one, sub_add_cancel]
    refine ⟨by
        have hle := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : ωEnd + omegaMax ≤ toRealQ30 wEndHi + omegaMax)
            (le_of_lt hnωR)) (le_of_lt h2om)
        dsimp [yW]; linarith,
      fun hlt => by
        have hlt2 : yW < (nω : ℝ) * (toRealQ30 wEndHi + omegaMax) / (2 * omegaMax) :=
          div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_left (by linarith : ωEnd + omegaMax < toRealQ30 wEndHi + omegaMax)
              hnωR) h2om
        linarith⟩
  have hjLo_nn : 0 ≤ jLo := by
    dsimp only [jLo, res]; unfold fdivInt
    exact Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by decide)
  have hjHi_lt : jHi < nw := by
    dsimp only [jHi, res]; unfold cdivInt
    have hnum : nw * (wEndHi + wMaxQ30) ≤ nw * (2 * wMaxQ30) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hdiv : (nw * (wEndHi + wMaxQ30) + 2 * wMaxQ30 - 1) / (2 * wMaxQ30) ≤ nw := by
      have hw0 : (0 : Int) < 2 * wMaxQ30 := by decide
      have h1 : nw * (wEndHi + wMaxQ30) + 2 * wMaxQ30 - 1 < (nw + 1) * (2 * wMaxQ30) := by
        have h2 : (nw + 1) * (2 * wMaxQ30) = nw * (2 * wMaxQ30) + 2 * wMaxQ30 := by ring
        linarith
      have h2 := Int.ediv_lt_of_lt_mul hw0 h1
      omega
    omega
  have hj_exists : ∃ jInt : Int, jLo ≤ jInt ∧ jInt ≤ jHi ∧
      (jInt : ℝ) ≤ yW ∧ yW ≤ (jInt : ℝ) + 1 := by
    by_cases hlt : ωEnd < toRealQ30 wEndHi
    · refine ⟨Int.floor yW, ?_, ?_, Int.floor_le yW, le_of_lt (Int.lt_floor_add_one yW)⟩
      · exact Int.le_floor.mpr hjLo_le.1
      · have h1 : (Int.floor yW : ℝ) < ((jHi + 1 : Int) : ℝ) := by
          push_cast; exact lt_of_le_of_lt (Int.floor_le yW) (hjHi_ge.2 hlt)
        have h2 : Int.floor yW < jHi + 1 := by exact_mod_cast h1
        omega
    · have hgt : toRealQ30 wEndLo < ωEnd := by linarith
      refine ⟨Int.ceil yW - 1, ?_, ?_, ?_, ?_⟩
      · have h1 : (jLo : ℝ) < (Int.ceil yW : ℝ) :=
          lt_of_lt_of_le (hjLo_le.2 hgt) (Int.le_ceil yW)
        have h2 : jLo < Int.ceil yW := by exact_mod_cast h1
        omega
      · have h1 : Int.ceil yW ≤ jHi + 1 := Int.ceil_le.mpr (by push_cast; exact hjHi_ge.1)
        omega
      · push_cast; linarith [Int.ceil_lt_add_one yW]
      · push_cast; linarith [Int.le_ceil yW]
  obtain ⟨jInt, hjLo, hjHi, hjy1, hjy2⟩ := hj_exists
  set j' : Fin nω := ⟨jInt.toNat, by omega⟩
  have hj'_eq : (j'.val : Int) = jInt := Int.toNat_of_nonneg (by omega)
  have hj'_in : InVelCell nω j' ωEnd := by
    have h2om : (0 : ℝ) < 2 * omegaMax := by unfold omegaMax; norm_num
    have h1 := (le_div_iff₀ h2om).mp hjy1
    have h2 := (div_le_iff₀ h2om).mp hjy2
    have hjR : (j'.val : ℝ) = (jInt : ℝ) := by exact_mod_cast hj'_eq
    unfold InVelCell
    rw [hjR]
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨i', j', ⟨⟨p, hpLo, hpHi, hi'_mod⟩, hj'_eq ▸ hjLo, hj'_eq ▸ hjHi⟩, ⟨hi'_in, hj'_in⟩⟩

theorem q30_flow_step_sound {nθ nω : ℕ} (deltaQ30 : Int)
    (i : Fin nθ) (j : Fin nω) (k : Fin 9)
    (θ ω : ℝ → ℝ) (t₀ δ : ℝ) (kShift : Int)
    (hδ : δ ≤ toRealQ30 deltaQ30)
    (hOk : (q30FlowStep nθ nω deltaQ30 i j k).ok = true)
    (hInitθ : InAngleCellWithShift nθ i kShift (θ t₀))
    (hInitω : InVelCell nω j (ω t₀))
    (hOde : PendulumIntervalODE θ ω t₀ (t₀ + decisionPeriod) (torqueReal k) δ) :
    let res := q30FlowStep nθ nω deltaQ30 i j k
    (∃ (i' : Fin nθ) (j' : Fin nω),
      InFlowEndCells nθ nω res i' j' ∧
      InCell nθ nω i' j' (θ (t₀ + decisionPeriod)) (ω (t₀ + decisionPeriod))) ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + decisionPeriod),
      toRealQ30 res.thetaHullLo ≤ θ t - (kShift : ℝ) * (2 * Real.pi) ∧
      θ t - (kShift : ℝ) * (2 * Real.pi) ≤ toRealQ30 res.thetaHullHi ∧
      toRealQ30 res.omegaHullLo ≤ ω t ∧
      ω t ≤ toRealQ30 res.omegaHullHi) := by
  intro res
  have hnθ : 0 < nθ := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hnω : 0 < nω := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hnθR : (0 : ℝ) < (nθ : ℝ) := by exact_mod_cast hnθ
  have hnωR : (0 : ℝ) < (nω : ℝ) := by exact_mod_cast hnω
  have hQ0 : (0 : ℝ) < (q30Scale : ℝ) := q30Scale_pos
  set nt : Int := (nθ : Int)
  set nw : Int := (nω : Int)
  set cTh0 := tdivInt (piMidQ30 * (2 * (i.val : Int) + 1 - nt)) nt
  set rTh0 := cdivInt piHiQ30 nt + piRadQ30 + 1
  set cW0 := tdivInt (wMaxQ30 * (2 * (j.val : Int) + 1 - nw)) nw
  set rW0 := cdivInt wMaxQ30 nw + 1
  set uQ := tdivInt (((k.val : Int) - 4) * q30Scale) 10
  set st0 : Q30SubstepState :=
    { ok := decide (0 ≤ deltaQ30)
      cTh := cTh0
      rTh := rTh0
      cW := cW0
      rW := rW0
      thHullLo := cTh0 - rTh0
      thHullHi := cTh0 + rTh0
      wHullLo := cW0 - rW0
      wHullHi := cW0 + rW0 }
  dsimp only [res, q30FlowStep] at hOk ⊢
  rw [foldFin_four] at hOk ⊢
  generalize hst1 : q30Substep deltaQ30 uQ st0 = st1 at hOk ⊢
  generalize hst2 : q30Substep deltaQ30 uQ st1 = st2 at hOk ⊢
  generalize hst3 : q30Substep deltaQ30 uQ st2 = st3 at hOk ⊢
  generalize hst4 : q30Substep deltaQ30 uQ st3 = st4 at hOk ⊢
  have hres_ok : st4.ok = true ∧
      ¬ (st4.cW - st4.rW < -wMaxQ30 ∨ wMaxQ30 < st4.cW + st4.rW) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hOk
    exact hOk
  have hok_back : ∀ st : Q30SubstepState, (q30Substep deltaQ30 uQ st).ok = true → st.ok = true := by
    intro st h
    by_contra hne
    have hf : st.ok = false := Bool.eq_false_iff.mpr hne
    dsimp [q30Substep] at h
    simp [hf] at h
  have hok4 : st4.ok = true := hres_ok.1
  have hok3 : st3.ok = true := hok_back st3 (hst4.symm ▸ hok4)
  have hok2 : st2.ok = true := hok_back st2 (hst3.symm ▸ hok3)
  have hok1 : st1.ok = true := hok_back st1 (hst2.symm ▸ hok2)
  have hok0 : st0.ok = true := hok_back st0 (hst1.symm ▸ hok1)
  have hDQ : 0 ≤ deltaQ30 := by
    dsimp [st0] at hok0
    exact of_decide_eq_true hok0
  let θs : ℝ → ℝ := fun t => θ t - (kShift : ℝ) * (2 * Real.pi)
  have hOdeS : PendulumIntervalODE θs ω t₀ (t₀ + decisionPeriod) (torqueReal k) δ :=
    pendulumIntervalODE_shift kShift hOde
  have hInitθ0 : |θs t₀ - toRealQ30 st0.cTh| ≤ toRealQ30 st0.rTh := by
    have hpi := pi_q30_bounds
    have hcell : |θs t₀ - Real.pi * (2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ)| ≤
        Real.pi / (nθ : ℝ) := by
      have h1 := hInitθ.1
      have h2 := hInitθ.2
      change Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) ≤ (nθ : ℝ) * θs t₀ at h1
      change (nθ : ℝ) * θs t₀ ≤ Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) at h2
      have hlow := (div_le_iff₀ hnθR).mpr (by linarith :
        Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) ≤ θs t₀ * (nθ : ℝ))
      have hhigh := (le_div_iff₀ hnθR).mpr (by linarith :
        θs t₀ * (nθ : ℝ) ≤ Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)))
      have hlo_eq : Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) / (nθ : ℝ) =
          Real.pi * (2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ) - Real.pi / (nθ : ℝ) := by ring
      have hhi_eq : Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) / (nθ : ℝ) =
          Real.pi * (2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ) + Real.pi / (nθ : ℝ) := by ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hfac_abs : |(2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnθR, div_le_one hnθR]
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hi1 : (i.val : ℝ) + 1 ≤ (nθ : ℝ) := by exact_mod_cast i.isLt
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmid_err : |Real.pi * (2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ) -
        toRealQ30 cTh0| ≤ toRealQ30 piRadQ30 + 1 / (q30Scale : ℝ) := by
      have ht := (tdivInt_real_err (piMidQ30 * (2 * (i.val : Int) + 1 - nt)) nt
        (by dsimp [nt]; exact_mod_cast hnθ)).1
      have htQ : |toRealQ30 cTh0 - toRealQ30 piMidQ30 *
          ((2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ))| ≤ 1 / (q30Scale : ℝ) := by
        have heq : toRealQ30 cTh0 - toRealQ30 piMidQ30 *
            ((2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ)) =
            ((cTh0 : ℝ) - ((piMidQ30 * (2 * (i.val : Int) + 1 - nt) : Int) : ℝ) / (nt : ℝ)) /
              (q30Scale : ℝ) := by
          unfold toRealQ30; dsimp [nt]; push_cast; ring
        rw [heq, abs_div, abs_of_pos hQ0]
        exact div_le_div_of_nonneg_right ht (le_of_lt hQ0)
      have hsp : Real.pi * (2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ) - toRealQ30 cTh0 =
          (Real.pi - toRealQ30 piMidQ30) * ((2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ)) -
          (toRealQ30 cTh0 - toRealQ30 piMidQ30 *
            ((2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ))) := by ring
      rw [hsp]
      have htri := abs_sub ((Real.pi - toRealQ30 piMidQ30) *
          ((2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ)))
        (toRealQ30 cTh0 - toRealQ30 piMidQ30 * ((2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ)))
      rw [abs_mul] at htri
      have hmul := mul_le_mul hpi.2.2.1 hfac_abs (abs_nonneg _)
        (by unfold toRealQ30 piRadQ30 q30Scale; norm_num)
      linarith
    have hhw : Real.pi / (nθ : ℝ) ≤ toRealQ30 (cdivInt piHiQ30 nt) := by
      have hc := (cdivInt_real_bounds piHiQ30 nt (by dsimp [nt]; exact_mod_cast hnθ)).1
      have h1 : Real.pi / (nθ : ℝ) ≤ toRealQ30 piHiQ30 / (nθ : ℝ) :=
        div_le_div_of_nonneg_right (le_of_lt hpi.2.1) (le_of_lt hnθR)
      have h2 : toRealQ30 piHiQ30 / (nθ : ℝ) ≤ toRealQ30 (cdivInt piHiQ30 nt) := by
        unfold toRealQ30; dsimp [nt]
        have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hQ0)
        have heq : (piHiQ30 : ℝ) / (q30Scale : ℝ) / (nθ : ℝ) =
            (piHiQ30 : ℝ) / (nθ : ℝ) / (q30Scale : ℝ) := by ring
        have hcast : ((nθ : Int) : ℝ) = (nθ : ℝ) := by push_cast; rfl
        rw [hcast] at hdiv
        linarith
      exact le_trans h1 h2
    have htri := abs_sub_le (θs t₀) (Real.pi * (2 * (i.val : ℝ) + 1 - (nθ : ℝ)) / (nθ : ℝ))
      (toRealQ30 cTh0)
    dsimp [st0, rTh0]
    rw [toRealQ30_add, toRealQ30_add]
    have h1q : toRealQ30 1 = 1 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
    linarith
  have hInitω0 : |ω t₀ - toRealQ30 st0.cW| ≤ toRealQ30 st0.rW := by
    have hwMax_eq : toRealQ30 wMaxQ30 = omegaMax := by
      unfold toRealQ30 wMaxQ30 q30Scale omegaMax; norm_num
    have hcell : |ω t₀ - omegaMax * (2 * (j.val : ℝ) + 1 - (nω : ℝ)) / (nω : ℝ)| ≤
        omegaMax / (nω : ℝ) := by
      have h1 := hInitω.1
      have h2 := hInitω.2
      have hlow := (div_le_iff₀ hnωR).mpr (by linarith :
        omegaMax * (2 * (j.val : ℝ) - (nω : ℝ)) ≤ ω t₀ * (nω : ℝ))
      have hhigh := (le_div_iff₀ hnωR).mpr (by linarith :
        ω t₀ * (nω : ℝ) ≤ omegaMax * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)))
      have hlo_eq : omegaMax * (2 * (j.val : ℝ) - (nω : ℝ)) / (nω : ℝ) =
          omegaMax * (2 * (j.val : ℝ) + 1 - (nω : ℝ)) / (nω : ℝ) - omegaMax / (nω : ℝ) := by ring
      have hhi_eq : omegaMax * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)) / (nω : ℝ) =
          omegaMax * (2 * (j.val : ℝ) + 1 - (nω : ℝ)) / (nω : ℝ) + omegaMax / (nω : ℝ) := by ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmid_err : |omegaMax * (2 * (j.val : ℝ) + 1 - (nω : ℝ)) / (nω : ℝ) - toRealQ30 cW0| ≤
        1 / (q30Scale : ℝ) := by
      have ht := (tdivInt_real_err (wMaxQ30 * (2 * (j.val : Int) + 1 - nw)) nw
        (by dsimp [nw]; exact_mod_cast hnω)).1
      have heq : omegaMax * (2 * (j.val : ℝ) + 1 - (nω : ℝ)) / (nω : ℝ) - toRealQ30 cW0 =
          -(((cW0 : ℝ) - ((wMaxQ30 * (2 * (j.val : Int) + 1 - nw) : Int) : ℝ) / (nw : ℝ)) /
            (q30Scale : ℝ)) := by
        rw [← hwMax_eq]; unfold toRealQ30; dsimp [nw]; push_cast; ring
      rw [heq, abs_neg, abs_div, abs_of_pos hQ0]
      exact div_le_div_of_nonneg_right ht (le_of_lt hQ0)
    have hhw : omegaMax / (nω : ℝ) ≤ toRealQ30 (cdivInt wMaxQ30 nw) := by
      have hc := (cdivInt_real_bounds wMaxQ30 nw (by dsimp [nw]; exact_mod_cast hnω)).1
      rw [← hwMax_eq]; unfold toRealQ30; dsimp [nw]
      have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hQ0)
      have hcast : ((nω : Int) : ℝ) = (nω : ℝ) := by push_cast; rfl
      rw [hcast] at hdiv
      have heq : (wMaxQ30 : ℝ) / (q30Scale : ℝ) / (nω : ℝ) =
          (wMaxQ30 : ℝ) / (nω : ℝ) / (q30Scale : ℝ) := by ring
      linarith
    have htri := abs_sub_le (ω t₀) (omegaMax * (2 * (j.val : ℝ) + 1 - (nω : ℝ)) / (nω : ℝ))
      (toRealQ30 cW0)
    dsimp [st0, rW0]
    rw [toRealQ30_add]
    have h1q : toRealQ30 1 = 1 / (q30Scale : ℝ) := by unfold toRealQ30; norm_num
    linarith
  have hrTh0_0 : 0 ≤ st0.rTh := by
    dsimp [st0, rTh0, cdivInt, piHiQ30, piRadQ30]
    have hd : 0 ≤ (3373259799 + nt - 1) / nt := Int.ediv_nonneg (by omega) (by omega)
    omega
  have hrW0_0 : 0 ≤ st0.rW := by
    dsimp [st0, rW0, cdivInt, wMaxQ30]
    have hd : 0 ≤ (2684354560 + nw - 1) / nw := Int.ediv_nonneg (by omega) (by omega)
    omega
  have huB := torqueReal_uQ_bounds k
  have hs1 := q30Substep_sound deltaQ30 uQ st0 θs ω t₀ (torqueReal k) δ (hst1.symm ▸ hok1)
    hrTh0_0 hrW0_0 hDQ hδ huB.1 huB.2 hInitθ0 hInitω0
    (pendulumIntervalODE_sub hOdeS le_rfl (by unfold decisionPeriod substepPeriod; linarith))
  rw [hst1] at hs1
  have hs2 := q30Substep_sound deltaQ30 uQ st1 θs ω (t₀ + substepPeriod) (torqueReal k) δ
    (hst2.symm ▸ hok2) hs1.2.1 hs1.2.2.1 hDQ hδ huB.1 huB.2 hs1.2.2.2.1 hs1.2.2.2.2.1
    (pendulumIntervalODE_sub hOdeS (by unfold substepPeriod; linarith)
      (by unfold decisionPeriod substepPeriod; linarith))
  rw [hst2] at hs2
  have hs3 := q30Substep_sound deltaQ30 uQ st2 θs ω (t₀ + substepPeriod + substepPeriod)
    (torqueReal k) δ (hst3.symm ▸ hok3) hs2.2.1 hs2.2.2.1 hDQ hδ huB.1 huB.2
    hs2.2.2.2.1 hs2.2.2.2.2.1
    (pendulumIntervalODE_sub hOdeS (by unfold substepPeriod; linarith)
      (by unfold decisionPeriod substepPeriod; linarith))
  rw [hst3] at hs3
  have hs4 := q30Substep_sound deltaQ30 uQ st3 θs ω
    (t₀ + substepPeriod + substepPeriod + substepPeriod)
    (torqueReal k) δ (hst4.symm ▸ hok4) hs3.2.1 hs3.2.2.1 hDQ hδ huB.1 huB.2
    hs3.2.2.2.1 hs3.2.2.2.2.1
    (pendulumIntervalODE_sub hOdeS (by unfold substepPeriod; linarith)
      (by unfold decisionPeriod substepPeriod; linarith))
  rw [hst4] at hs4
  have ht4_eq : t₀ + substepPeriod + substepPeriod + substepPeriod + substepPeriod =
      t₀ + decisionPeriod := by
    unfold decisionPeriod substepPeriod; ring
  have hm2 := q30Substep_hull_mono deltaQ30 uQ st1 (hst2.symm ▸ hok2)
  rw [hst2] at hm2
  have hm3 := q30Substep_hull_mono deltaQ30 uQ st2 (hst3.symm ▸ hok3)
  rw [hst3] at hm3
  have hm4 := q30Substep_hull_mono deltaQ30 uQ st3 (hst4.symm ▸ hok4)
  rw [hst4] at hm4
  have hhull_all : ∀ t ∈ Set.Icc t₀ (t₀ + decisionPeriod),
      toRealQ30 st4.thHullLo ≤ θs t ∧ θs t ≤ toRealQ30 st4.thHullHi ∧
      toRealQ30 st4.wHullLo ≤ ω t ∧ ω t ≤ toRealQ30 st4.wHullHi := by
    intro t ht
    by_cases h1 : t ≤ t₀ + substepPeriod
    · have hh := hs1.2.2.2.2.2 t ⟨ht.1, h1⟩
      exact ⟨le_trans (toRealQ30_mono (le_trans hm4.1 (le_trans hm3.1 hm2.1))) hh.1,
        le_trans hh.2.1 (toRealQ30_mono (le_trans hm2.2.1 (le_trans hm3.2.1 hm4.2.1))),
        le_trans (toRealQ30_mono (le_trans hm4.2.2.1 (le_trans hm3.2.2.1 hm2.2.2.1))) hh.2.2.1,
        le_trans hh.2.2.2 (toRealQ30_mono (le_trans hm2.2.2.2 (le_trans hm3.2.2.2 hm4.2.2.2)))⟩
    · by_cases h2 : t ≤ t₀ + substepPeriod + substepPeriod
      · have hh := hs2.2.2.2.2.2 t ⟨by linarith, h2⟩
        exact ⟨le_trans (toRealQ30_mono (le_trans hm4.1 hm3.1)) hh.1,
          le_trans hh.2.1 (toRealQ30_mono (le_trans hm3.2.1 hm4.2.1)),
          le_trans (toRealQ30_mono (le_trans hm4.2.2.1 hm3.2.2.1)) hh.2.2.1,
          le_trans hh.2.2.2 (toRealQ30_mono (le_trans hm3.2.2.2 hm4.2.2.2))⟩
      · by_cases h3 : t ≤ t₀ + substepPeriod + substepPeriod + substepPeriod
        · have hh := hs3.2.2.2.2.2 t ⟨by linarith, h3⟩
          exact ⟨le_trans (toRealQ30_mono hm4.1) hh.1,
            le_trans hh.2.1 (toRealQ30_mono hm4.2.1),
            le_trans (toRealQ30_mono hm4.2.2.1) hh.2.2.1,
            le_trans hh.2.2.2 (toRealQ30_mono hm4.2.2.2)⟩
        · have hh := hs4.2.2.2.2.2 t ⟨by linarith, by rw [ht4_eq]; exact ht.2⟩
          exact hh
  have hend_θ : |θs (t₀ + decisionPeriod) - toRealQ30 st4.cTh| ≤ toRealQ30 st4.rTh := by
    rw [← ht4_eq]; exact hs4.2.2.2.1
  have hend_ω : |ω (t₀ + decisionPeriod) - toRealQ30 st4.cW| ≤ toRealQ30 st4.rW := by
    rw [← ht4_eq]; exact hs4.2.2.2.2.1
  have hst4_rpos := q30Substep_r_pos deltaQ30 uQ st3 (hst4.symm ▸ hok4) hs3.2.1 hs3.2.2.1 hDQ
  rw [hst4] at hst4_rpos
  refine ⟨?_, hhull_all⟩
  exact q30_flow_step_end_cells nθ nω hnθ hnω st4
    (θ (t₀ + decisionPeriod)) (ω (t₀ + decisionPeriod)) kShift
    hend_θ hend_ω hst4_rpos.1 hst4_rpos.2 hres_ok.2

private lemma isTargetCell_implies_bounds {nθ nω : ℕ} (i : Fin nθ) (j : Fin nω)
    (n : Int) (θ ω : ℝ)
    (hTgt : isTargetCell nθ nω i j = true)
    (hAng : InAngleCellWithShift nθ i n θ)
    (hVel : InVelCell nω j ω) :
    |θ - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
    |ω| ≤ targetRadius ∧
    isTargetHitCell nθ nω i j = true := by
  have hnθ : 0 < nθ := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hnω : 0 < nω := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hnθR : (0 : ℝ) < (nθ : ℝ) := by exact_mod_cast hnθ
  have hnωR : (0 : ℝ) < (nω : ℝ) := by exact_mod_cast hnω
  unfold isTargetCell isTargetAngleCell isTargetVelCell at hTgt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTgt
  rcases hTgt with ⟨⟨hT1, hT2⟩, ⟨hV1, hV2⟩⟩
  have hpi_hi : Real.pi < (piHiNum : ℝ) / (piDen : ℝ) := by
    unfold piHiNum piDen; linarith [Real.pi_lt_d6]
  have hpi_pos : 0 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpiDen_pos : (0 : ℝ) < (piDen : ℝ) := by unfold piDen; norm_num
  have hAng_b : |θ - 2 * Real.pi * (n : ℝ)| ≤ targetRadius := by
    have hhi : (nθ : ℝ) * (θ - 2 * Real.pi * (n : ℝ)) ≤ (nθ : ℝ) * targetRadius := by
      have hup : (nθ : ℝ) * (θ - 2 * Real.pi * (n : ℝ)) ≤
          Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) := by
        have := hAng.2; linarith
      by_cases hsgn : 0 ≤ 2 * ((i.val : ℝ) + 1) - (nθ : ℝ)
      · have h1 : Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) ≤
            ((piHiNum : ℝ) / (piDen : ℝ)) * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hpi_hi) hsgn
        have hT2R : 20 * (piHiNum : ℝ) * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) ≤
            3 * (nθ : ℝ) * (piDen : ℝ) := by exact_mod_cast hT2
        have h2 : ((piHiNum : ℝ) / (piDen : ℝ)) * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) ≤
            (3 / 20 : ℝ) * (nθ : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hpiDen_pos]; linarith
        unfold targetRadius; linarith
      · have hneg : Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpi_pos) (le_of_lt (not_le.mp hsgn))
        unfold targetRadius; nlinarith
    have hlo : -(nθ : ℝ) * targetRadius ≤ (nθ : ℝ) * (θ - 2 * Real.pi * (n : ℝ)) := by
      have hdn : Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) ≤
          (nθ : ℝ) * (θ - 2 * Real.pi * (n : ℝ)) := by
        have := hAng.1; linarith
      by_cases hsgn : 2 * (i.val : ℝ) - (nθ : ℝ) ≤ 0
      · have h1 : ((piHiNum : ℝ) / (piDen : ℝ)) * (2 * (i.val : ℝ) - (nθ : ℝ)) ≤
            Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) :=
          mul_le_mul_of_nonpos_right (le_of_lt hpi_hi) hsgn
        have hT1R : -3 * (nθ : ℝ) * (piDen : ℝ) ≤
            20 * (piHiNum : ℝ) * (2 * (i.val : ℝ) - (nθ : ℝ)) := by exact_mod_cast hT1
        have h2 : -(3 / 20 : ℝ) * (nθ : ℝ) ≤
            ((piHiNum : ℝ) / (piDen : ℝ)) * (2 * (i.val : ℝ) - (nθ : ℝ)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpiDen_pos]; linarith
        unfold targetRadius; linarith
      · have hpos : 0 ≤ Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) :=
          mul_nonneg (le_of_lt hpi_pos) (le_of_lt (not_le.mp hsgn))
        unfold targetRadius; nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hVel_b : |ω| ≤ targetRadius := by
    have hV1R : -3 * (nω : ℝ) ≤ 50 * (2 * (j.val : ℝ) - (nω : ℝ)) := by exact_mod_cast hV1
    have hV2R : 50 * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)) ≤ 3 * (nω : ℝ) := by exact_mod_cast hV2
    have hv1 := hVel.1
    have hv2 := hVel.2
    unfold omegaMax at hv1 hv2
    unfold targetRadius
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hHit : isTargetHitCell nθ nω i j = true := by
    unfold isTargetHitCell isTargetHitAngleCell isTargetHitVelCell
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    unfold piHiNum piDen at hT1 hT2
    unfold piLoNum piDen
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact ⟨hAng_b, hVel_b, hHit⟩

private lemma stay_forever {h1 h2 mTrig nθ nω : ℕ}
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig) (cert : CellCert nθ nω)
    (ρθ ρω δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin mTrig) (wQ : ℕ → Int)
    (hCert : CellCertValid cert)
    (hAllowed : CellAllowedSound net tbl nθ nω ρθ ρω cert.allowed)
    (hOde : PendulumZOHSolution θ ω δ u)
    (hδ : δ ≤ toRealQ30 cert.deltaQ30)
    (hCtrl : ∀ k : ℕ,
      SensorConsistent mTrig ρθ ρω
        (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
      u k = evalQ411Net net (tbl.sinTab (m k)) (tbl.cosTab (m k)) (wQ k))
    (k₀ : ℕ) (n : Int) (i₀ : Fin nθ) (j₀ : Fin nω)
    (hStay : cert.stay i₀ j₀ = true)
    (hAng : InAngleCellWithShift nθ i₀ n (θ ((k₀ : ℝ) * decisionPeriod)))
    (hVel : InVelCell nω j₀ (ω ((k₀ : ℝ) * decisionPeriod))) :
    ∀ t : ℝ, (k₀ : ℝ) * decisionPeriod ≤ t →
      |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius := by
  have hnθ : 0 < nθ := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hnθR : (0 : ℝ) < (nθ : ℝ) := by exact_mod_cast hnθ
  have hpi_gt : 3 < Real.pi := by linarith [Real.pi_gt_d6]
  have hstayQ : toRealQ30 stayRadiusQ30 ≤ stayRadius := by
    unfold toRealQ30 stayRadiusQ30 q30Scale stayRadius; norm_num
  have hstep : ∀ d : ℕ,
      ∃ (i : Fin nθ) (j : Fin nω),
        cert.stay i j = true ∧
        InAngleCellWithShift nθ i n (θ (((k₀ + d : ℕ) : ℝ) * decisionPeriod)) ∧
        InVelCell nω j (ω (((k₀ + d : ℕ) : ℝ) * decisionPeriod)) := by
    intro d
    induction d with
    | zero => exact ⟨i₀, j₀, hStay, by simpa using hAng, by simpa using hVel⟩
    | succ d ih =>
      obtain ⟨i, j, hSt, hA, hV⟩ := ih
      set K := k₀ + d
      have hAll : cert.allowed i j (u K) = true := by
        rw [(hCtrl K).2]
        exact hAllowed i j _ _ (m K) (wQ K) ⟨⟨n, hA⟩, hV⟩ (hCtrl K).1
      have hC := hCert.2.2 i j hSt (u K) hAll
      have hOdeK : PendulumIntervalODE θ ω ((K : ℝ) * decisionPeriod)
          ((K : ℝ) * decisionPeriod + decisionPeriod) (torqueReal (u K)) δ := by
        have h1 := hOde K
        have heq : ((K : ℝ) + 1) * decisionPeriod = (K : ℝ) * decisionPeriod + decisionPeriod := by
          ring
        rwa [heq] at h1
      have hflow := q30_flow_step_sound cert.deltaQ30 i j (u K) θ ω
        ((K : ℝ) * decisionPeriod) δ n hδ hC.1 hA hV hOdeK
      obtain ⟨i', j', hEnd, ⟨n', hA'⟩, hV'⟩ := hflow.1
      have hSt' : cert.stay i' j' = true := hC.2.2.2.2.2 i' j' hEnd
      have hhull_end := hflow.2 ((K : ℝ) * decisionPeriod + decisionPeriod)
        ⟨by unfold decisionPeriod; linarith, le_rfl⟩
      have hloQ : -stayRadius ≤
          toRealQ30 (q30FlowStep nθ nω cert.deltaQ30 i j (u K)).thetaHullLo := by
        have h1 := toRealQ30_mono hC.2.1
        rw [toRealQ30_neg] at h1
        linarith
      have hhiQ : toRealQ30 (q30FlowStep nθ nω cert.deltaQ30 i j (u K)).thetaHullHi ≤
          stayRadius := by
        have h1 := toRealQ30_mono hC.2.2.1
        linarith
      have hclose_n : |θ ((K : ℝ) * decisionPeriod + decisionPeriod) - (n : ℝ) * (2 * Real.pi)| ≤
          stayRadius := abs_le.mpr ⟨by linarith [hhull_end.1], by linarith [hhull_end.2.1]⟩
      have hclose_n' : |θ ((K : ℝ) * decisionPeriod + decisionPeriod) - (n' : ℝ) * (2 * Real.pi)| ≤
          Real.pi := by
        have hi0 : (0 : ℝ) ≤ (i'.val : ℝ) := Nat.cast_nonneg _
        have hi1 : (i'.val : ℝ) + 1 ≤ (nθ : ℝ) := by exact_mod_cast i'.isLt
        have h1 := hA'.1
        have h2 := hA'.2
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hn_eq : n' = n := by
        have hdiff : ((n - n' : Int) : ℝ) * (2 * Real.pi) =
            (θ ((K : ℝ) * decisionPeriod + decisionPeriod) - (n' : ℝ) * (2 * Real.pi)) -
            (θ ((K : ℝ) * decisionPeriod + decisionPeriod) - (n : ℝ) * (2 * Real.pi)) := by
          push_cast; ring
        have habs : |((n - n' : Int) : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
          have h1 : |((n - n' : Int) : ℝ) * (2 * Real.pi)| =
              |((n - n' : Int) : ℝ)| * (2 * Real.pi) := by
            rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)]
          have h2 := abs_sub
            (θ ((K : ℝ) * decisionPeriod + decisionPeriod) - (n' : ℝ) * (2 * Real.pi))
            (θ ((K : ℝ) * decisionPeriod + decisionPeriod) - (n : ℝ) * (2 * Real.pi))
          rw [← hdiff] at h2
          unfold stayRadius at hclose_n
          linarith
        have hlt1 : |((n - n' : Int) : ℝ)| < 1 := by nlinarith
        have hlt1' := abs_lt.mp hlt1
        have hltI1 : (-1 : Int) < n - n' := by exact_mod_cast hlt1'.1
        have hltI2 : n - n' < (1 : Int) := by exact_mod_cast hlt1'.2
        omega
      subst hn_eq
      have ht_eq : (((k₀ + (d + 1) : ℕ) : ℝ) * decisionPeriod) =
          (K : ℝ) * decisionPeriod + decisionPeriod := by
        dsimp [K]; push_cast; ring
      exact ⟨i', j', hSt', ht_eq.symm ▸ hA', ht_eq.symm ▸ hV'⟩
  intro t ht
  set d : ℕ := Int.toNat (Int.floor (5 * (t - (k₀ : ℝ) * decisionPeriod)))
  have hfl_nn : 0 ≤ Int.floor (5 * (t - (k₀ : ℝ) * decisionPeriod)) :=
    Int.floor_nonneg.mpr (by linarith)
  have hd_cast : (d : ℝ) = (Int.floor (5 * (t - (k₀ : ℝ) * decisionPeriod)) : ℝ) := by
    have h1 : (d : Int) = Int.floor (5 * (t - (k₀ : ℝ) * decisionPeriod)) :=
      Int.toNat_of_nonneg hfl_nn
    exact_mod_cast h1
  have hd_lo : (d : ℝ) ≤ 5 * (t - (k₀ : ℝ) * decisionPeriod) := by
    rw [hd_cast]; exact Int.floor_le _
  have hd_hi : 5 * (t - (k₀ : ℝ) * decisionPeriod) < (d : ℝ) + 1 := by
    rw [hd_cast]; exact Int.lt_floor_add_one _
  obtain ⟨i, j, hSt, hA, hV⟩ := hstep d
  set K := k₀ + d
  have hAll : cert.allowed i j (u K) = true := by
    rw [(hCtrl K).2]
    exact hAllowed i j _ _ (m K) (wQ K) ⟨⟨n, hA⟩, hV⟩ (hCtrl K).1
  have hC := hCert.2.2 i j hSt (u K) hAll
  have hOdeK : PendulumIntervalODE θ ω ((K : ℝ) * decisionPeriod)
      ((K : ℝ) * decisionPeriod + decisionPeriod) (torqueReal (u K)) δ := by
    have h1 := hOde K
    have heq : ((K : ℝ) + 1) * decisionPeriod = (K : ℝ) * decisionPeriod + decisionPeriod := by
      ring
    rwa [heq] at h1
  have hflow := q30_flow_step_sound cert.deltaQ30 i j (u K) θ ω
    ((K : ℝ) * decisionPeriod) δ n hδ hC.1 hA hV hOdeK
  have ht_in : t ∈ Set.Icc ((K : ℝ) * decisionPeriod)
      ((K : ℝ) * decisionPeriod + decisionPeriod) := by
    dsimp [K]; unfold decisionPeriod at hd_lo hd_hi ⊢; push_cast
    exact ⟨by linarith, by linarith⟩
  have hh := hflow.2 t ht_in
  have h1 := toRealQ30_mono hC.2.1; rw [toRealQ30_neg] at h1
  have h2 := toRealQ30_mono hC.2.2.1
  have h3 := toRealQ30_mono hC.2.2.2.1; rw [toRealQ30_neg] at h3
  have h4 := toRealQ30_mono hC.2.2.2.2.1
  have hmul_comm : 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) := by ring
  rw [hmul_comm]
  exact ⟨abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2.1]⟩,
    abs_le.mpr ⟨by linarith [hh.2.2.1], by linarith [hh.2.2.2]⟩⟩

theorem pendulum_cell_cert_soundness {h1 h2 mTrig nθ nω : ℕ}
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig) (cert : CellCert nθ nω)
    (ρθ ρω δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin mTrig) (wQ : ℕ → Int)
    (i₀ : Fin nθ) (j₀ : Fin nω)
    (hCert : CellCertValid cert)
    (hAllowed : CellAllowedSound net tbl nθ nω ρθ ρω cert.allowed)
    (hOde : PendulumZOHSolution θ ω δ u)
    (hδ : δ ≤ toRealQ30 cert.deltaQ30)
    (hCtrl : ∀ k : ℕ,
      SensorConsistent mTrig ρθ ρω
        (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
      u k = evalQ411Net net (tbl.sinTab (m k)) (tbl.cosTab (m k)) (wQ k))
    (hGood : cert.good i₀ j₀ = true)
    (hInit : InCell nθ nω i₀ j₀ (θ 0) (ω 0)) :
    ∃ k : ℕ, k ≤ cert.rank i₀ j₀ ∧ k ≤ cert.maxRank ∧
      ∃ n : Int,
        |θ ((k : ℝ) * decisionPeriod) - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
        |ω ((k : ℝ) * decisionPeriod)| ≤ targetRadius ∧
        ∀ t : ℝ, (k : ℝ) * decisionPeriod ≤ t →
          |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius := by
  have hrec : ∀ (r : ℕ) (k₀ : ℕ) (i : Fin nθ) (j : Fin nω),
      cert.rank i j = r →
      cert.good i j = true →
      InCell nθ nω i j (θ ((k₀ : ℝ) * decisionPeriod)) (ω ((k₀ : ℝ) * decisionPeriod)) →
      ∃ d : ℕ, d ≤ r ∧
        ∃ n : Int,
          |θ (((k₀ + d : ℕ) : ℝ) * decisionPeriod) - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
          |ω (((k₀ + d : ℕ) : ℝ) * decisionPeriod)| ≤ targetRadius ∧
          ∀ t : ℝ, ((k₀ + d : ℕ) : ℝ) * decisionPeriod ≤ t →
            |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius := by
    intro r
    refine Nat.strongRecOn r (fun r ih k₀ i j hRank hG hIn => ?_)
    have hC1 := hCert.1 i j hG
    rcases hC1.2 with hTgt | hStep
    · obtain ⟨⟨n, hA⟩, hV⟩ := hIn
      have htb := isTargetCell_implies_bounds i j n _ _ hTgt hA hV
      have hSt : cert.stay i j = true := hCert.2.1 i j htb.2.2
      have hstay := stay_forever net tbl cert ρθ ρω δ θ ω u m wQ hCert hAllowed hOde hδ hCtrl
        k₀ n i j hSt hA hV
      refine ⟨0, Nat.zero_le r, n, ?_, ?_, ?_⟩
      · simpa using htb.1
      · simpa using htb.2.1
      · simpa using hstay
    · have hAll : cert.allowed i j (u k₀) = true := by
        rw [(hCtrl k₀).2]
        exact hAllowed i j _ _ (m k₀) (wQ k₀) hIn (hCtrl k₀).1
      have hS := hStep (u k₀) hAll
      obtain ⟨⟨n0, hA0⟩, hV0⟩ := hIn
      have hOdeK : PendulumIntervalODE θ ω ((k₀ : ℝ) * decisionPeriod)
          ((k₀ : ℝ) * decisionPeriod + decisionPeriod) (torqueReal (u k₀)) δ := by
        have h1 := hOde k₀
        have heq : ((k₀ : ℝ) + 1) * decisionPeriod =
            (k₀ : ℝ) * decisionPeriod + decisionPeriod := by ring
        rwa [heq] at h1
      have hflow := q30_flow_step_sound cert.deltaQ30 i j (u k₀) θ ω
        ((k₀ : ℝ) * decisionPeriod) δ n0 hδ hS.1 hA0 hV0 hOdeK
      obtain ⟨i', j', hEnd, hIn'⟩ := hflow.1
      have hG' := hS.2 i' j' hEnd
      have hlt : cert.rank i' j' < r := hRank ▸ hG'.2
      have ht_eq : (((k₀ + 1 : ℕ) : ℝ) * decisionPeriod) =
          (k₀ : ℝ) * decisionPeriod + decisionPeriod := by push_cast; ring
      obtain ⟨d', hd', n, h1, h2, h3⟩ :=
        ih (cert.rank i' j') hlt (k₀ + 1) i' j' rfl hG'.1 (ht_eq.symm ▸ hIn')
      refine ⟨d' + 1, by omega, n, ?_, ?_, ?_⟩
      · have heq : k₀ + (d' + 1) = (k₀ + 1) + d' := by omega
        rw [heq]; exact h1
      · have heq : k₀ + (d' + 1) = (k₀ + 1) + d' := by omega
        rw [heq]; exact h2
      · have heq : k₀ + (d' + 1) = (k₀ + 1) + d' := by omega
        rw [heq]; exact h3
  have hInit0 : InCell nθ nω i₀ j₀ (θ ((0 : ℕ) * decisionPeriod))
      (ω ((0 : ℕ) * decisionPeriod)) := by simpa using hInit
  obtain ⟨k, hk, n, h1, h2, h3⟩ := hrec (cert.rank i₀ j₀) 0 i₀ j₀ rfl hGood hInit0
  have hmax := (hCert.1 i₀ j₀ hGood).1
  refine ⟨k, hk, le_trans hk hmax, n, ?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h2
  · simpa using h3

private lemma start_box_cell_cover {nθ nω : ℕ} (hnθ : 0 < nθ) (hnω : 0 < nω)
    {θ ω : ℝ} {n₀ : Int}
    (hθ : |θ - (2 * (n₀ : ℝ) + 1) * Real.pi| ≤ startRadius)
    (hω : |ω| ≤ startRadius) :
    ∃ (i : Fin nθ) (j : Fin nω),
      isStartCell nθ nω i j = true ∧ InCell nθ nω i j θ ω := by
  have hnθR : (0 : ℝ) < (nθ : ℝ) := by exact_mod_cast hnθ
  have hnωR : (0 : ℝ) < (nω : ℝ) := by exact_mod_cast hnω
  have hpi_lo : (piLoNum : ℝ) / (piDen : ℝ) < Real.pi := by
    unfold piLoNum piDen; linarith [Real.pi_gt_d6]
  have hpi_pos : 0 < Real.pi := by linarith [Real.pi_gt_d6]
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hpiDen_pos : (0 : ℝ) < (piDen : ℝ) := by unfold piDen; norm_num
  have hAng : ∃ i : Fin nθ, isStartAngleCell nθ i = true ∧ InAngleCell nθ i θ := by
    set d := θ - (2 * (n₀ : ℝ) + 1) * Real.pi
    have hd_ab := abs_le.mp hθ
    unfold startRadius at hd_ab
    by_cases hd0 : 0 ≤ d
    · set x := (nθ : ℝ) * d / (2 * Real.pi)
      have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (le_of_lt hnθR) hd0) (le_of_lt h2pi_pos)
      have hxlt : x < (nθ : ℝ) := by
        rw [div_lt_iff₀ h2pi_pos]; nlinarith [Real.pi_gt_d6]
      have hfl0 : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
      have hfl_lt : Int.floor x < (nθ : Int) := by
        have h1 : (Int.floor x : ℝ) < (nθ : ℝ) := lt_of_le_of_lt (Int.floor_le x) hxlt
        exact_mod_cast h1
      set i : Fin nθ := ⟨(Int.floor x).toNat, by omega⟩
      have hi_eq : (i.val : Int) = Int.floor x := Int.toNat_of_nonneg hfl0
      have hi_cast : (i.val : ℝ) = (Int.floor x : ℝ) := by exact_mod_cast hi_eq
      have hix1 : (i.val : ℝ) ≤ x := by rw [hi_cast]; exact Int.floor_le x
      have hix2 : x ≤ (i.val : ℝ) + 1 := by rw [hi_cast]; exact le_of_lt (Int.lt_floor_add_one x)
      have hin : InAngleCell nθ i θ := by
        refine ⟨n₀ + 1, ?_⟩
        have h1 := (le_div_iff₀ h2pi_pos).mp hix1
        have h2 := (div_le_iff₀ h2pi_pos).mp hix2
        have hsh : θ - ((n₀ + 1 : Int) : ℝ) * (2 * Real.pi) = d - Real.pi := by
          dsimp [d]; push_cast; ring
        unfold InAngleCellWithShift
        rw [hsh]
        exact ⟨by linarith, by linarith⟩
      have hst : isStartAngleCell nθ i = true := by
        unfold isStartAngleCell
        simp only [decide_eq_true_eq]
        left
        have h1 : (i.val : ℝ) * (2 * Real.pi) ≤ (nθ : ℝ) * (1 / 20) := by
          have := (le_div_iff₀ h2pi_pos).mp hix1; nlinarith
        have h2 : (i.val : ℝ) * (2 * ((piLoNum : ℝ) / (piDen : ℝ))) ≤
            (i.val : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have h3 : 2 * (i.val : ℝ) * 20 * (piLoNum : ℝ) ≤ (nθ : ℝ) * (piDen : ℝ) := by
          have h4 : (i.val : ℝ) * (2 * ((piLoNum : ℝ) / (piDen : ℝ))) ≤ (nθ : ℝ) * (1 / 20) :=
            le_trans h2 h1
          have heq : (i.val : ℝ) * (2 * ((piLoNum : ℝ) / (piDen : ℝ))) =
              (i.val : ℝ) * (2 * (piLoNum : ℝ)) / (piDen : ℝ) := by ring
          have h5 : (i.val : ℝ) * (2 * (piLoNum : ℝ)) / (piDen : ℝ) ≤ (nθ : ℝ) / 20 := by
            linarith
          have h6 := (div_le_iff₀ hpiDen_pos).mp h5
          linarith
        exact_mod_cast h3
      exact ⟨i, hst, hin⟩
    · set y := (nθ : ℝ) * (-d) / (2 * Real.pi)
      have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (le_of_lt hnθR) (by linarith)) (le_of_lt h2pi_pos)
      have hylt : y < (nθ : ℝ) := by
        rw [div_lt_iff₀ h2pi_pos]; nlinarith [Real.pi_gt_d6]
      have hfl0 : 0 ≤ Int.floor y := Int.floor_nonneg.mpr hy0
      have hfl_lt : Int.floor y < (nθ : Int) := by
        have h1 : (Int.floor y : ℝ) < (nθ : ℝ) := lt_of_le_of_lt (Int.floor_le y) hylt
        exact_mod_cast h1
      set r : ℕ := (Int.floor y).toNat
      have hr_lt : r < nθ := by dsimp [r]; omega
      have hr_eq : (r : Int) = Int.floor y := Int.toNat_of_nonneg hfl0
      have hr_cast : (r : ℝ) = (Int.floor y : ℝ) := by exact_mod_cast hr_eq
      have hry1 : (r : ℝ) ≤ y := by rw [hr_cast]; exact Int.floor_le y
      have hry2 : y ≤ (r : ℝ) + 1 := by rw [hr_cast]; exact le_of_lt (Int.lt_floor_add_one y)
      set i : Fin nθ := ⟨nθ - 1 - r, by omega⟩
      have hi_cast : (i.val : ℝ) = (nθ : ℝ) - 1 - (r : ℝ) := by
        have h1 : (i.val : Int) = (nθ : Int) - 1 - (r : Int) := by dsimp [i]; omega
        exact_mod_cast h1
      have hin : InAngleCell nθ i θ := by
        refine ⟨n₀, ?_⟩
        have h1 := (le_div_iff₀ h2pi_pos).mp hry1
        have h2 := (div_le_iff₀ h2pi_pos).mp hry2
        have hsh : θ - (n₀ : ℝ) * (2 * Real.pi) = Real.pi + d := by dsimp [d]; ring
        unfold InAngleCellWithShift
        rw [hsh, hi_cast]
        exact ⟨by linarith, by linarith⟩
      have hst : isStartAngleCell nθ i = true := by
        unfold isStartAngleCell
        simp only [decide_eq_true_eq]
        right
        have hsub : (nθ : Int) - 1 - (i.val : Int) = (r : Int) := by dsimp [i]; omega
        rw [hsub]
        have h1 : (r : ℝ) * (2 * Real.pi) ≤ (nθ : ℝ) * (1 / 20) := by
          have := (le_div_iff₀ h2pi_pos).mp hry1; nlinarith
        have h2 : (r : ℝ) * (2 * ((piLoNum : ℝ) / (piDen : ℝ))) ≤
            (r : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have h3 : 2 * (r : ℝ) * 20 * (piLoNum : ℝ) ≤ (nθ : ℝ) * (piDen : ℝ) := by
          have h40 := le_trans h2 h1
          have heq : (r : ℝ) * (2 * ((piLoNum : ℝ) / (piDen : ℝ))) =
              (r : ℝ) * (2 * (piLoNum : ℝ)) / (piDen : ℝ) := by ring
          have h4 : (r : ℝ) * (2 * (piLoNum : ℝ)) / (piDen : ℝ) ≤ (nθ : ℝ) / 20 := by
            linarith
          have h5 := (div_le_iff₀ hpiDen_pos).mp h4
          linarith
        exact_mod_cast h3
      exact ⟨i, hst, hin⟩
  have hVel : ∃ j : Fin nω, isStartVelCell nω j = true ∧ InVelCell nω j ω := by
    have hω_ab := abs_le.mp hω
    unfold startRadius at hω_ab
    set yW := (nω : ℝ) * (ω + omegaMax) / (2 * omegaMax)
    have h2om : 0 < 2 * omegaMax := by unfold omegaMax; norm_num
    have hy0 : 0 ≤ yW := by
      dsimp [yW]
      unfold omegaMax at h2om ⊢
      exact div_nonneg (mul_nonneg (le_of_lt hnωR) (by linarith)) (le_of_lt h2om)
    have hylt : yW < (nω : ℝ) := by
      dsimp [yW]; rw [div_lt_iff₀ h2om]; unfold omegaMax; nlinarith
    have hfl0 : 0 ≤ Int.floor yW := Int.floor_nonneg.mpr hy0
    have hfl_lt : Int.floor yW < (nω : Int) := by
      have h1 : (Int.floor yW : ℝ) < (nω : ℝ) := lt_of_le_of_lt (Int.floor_le yW) hylt
      exact_mod_cast h1
    set j : Fin nω := ⟨(Int.floor yW).toNat, by omega⟩
    have hj_eq : (j.val : Int) = Int.floor yW := Int.toNat_of_nonneg hfl0
    have hj_cast : (j.val : ℝ) = (Int.floor yW : ℝ) := by exact_mod_cast hj_eq
    have hj1 := (le_div_iff₀ h2om).mp (hj_cast ▸ Int.floor_le yW)
    have hj2 := (div_le_iff₀ h2om).mp (hj_cast ▸ le_of_lt (Int.lt_floor_add_one yW))
    have hin : InVelCell nω j ω := ⟨by linarith, by linarith⟩
    have hst : isStartVelCell nω j = true := by
      unfold isStartVelCell
      simp only [decide_eq_true_eq]
      have h1 := hin.1
      have h2 := hin.2
      unfold omegaMax at h1 h2
      have hc1 : 50 * (2 * (j.val : ℝ) - (nω : ℝ)) ≤ (nω : ℝ) := by nlinarith
      have hc2 : -(nω : ℝ) ≤ 50 * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)) := by nlinarith
      exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2⟩
    exact ⟨j, hst, hin⟩
  obtain ⟨i, hi1, hi2⟩ := hAng
  obtain ⟨j, hj1, hj2⟩ := hVel
  exact ⟨i, j, by unfold isStartCell; simp [hi1, hj1], ⟨hi2, hj2⟩⟩

private lemma target_box_cell_cover {nθ nω : ℕ} (hnθ : 0 < nθ) (hnω : 0 < nω)
    {θ ω : ℝ} (n : Int)
    (hθ : |θ - 2 * Real.pi * (n : ℝ)| ≤ targetRadius)
    (hω : |ω| ≤ targetRadius) :
    ∃ (i : Fin nθ) (j : Fin nω),
      isTargetHitCell nθ nω i j = true ∧
      InAngleCellWithShift nθ i n θ ∧ InVelCell nω j ω := by
  have hnθR : (0 : ℝ) < (nθ : ℝ) := by exact_mod_cast hnθ
  have hnωR : (0 : ℝ) < (nω : ℝ) := by exact_mod_cast hnω
  have hpi_lo : (piLoNum : ℝ) / (piDen : ℝ) < Real.pi := by
    unfold piLoNum piDen; linarith [Real.pi_gt_d6]
  have hpi_pos : 0 < Real.pi := by linarith [Real.pi_gt_d6]
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hpiDen_pos : (0 : ℝ) < (piDen : ℝ) := by unfold piDen; norm_num
  have hθ_ab := abs_le.mp hθ
  unfold targetRadius at hθ_ab
  set x := (nθ : ℝ) * (θ - 2 * Real.pi * (n : ℝ) + Real.pi) / (2 * Real.pi)
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (le_of_lt hnθR) (by linarith [Real.pi_gt_d6]))
    (le_of_lt h2pi_pos)
  have hxlt : x < (nθ : ℝ) := by
    rw [div_lt_iff₀ h2pi_pos]; nlinarith [Real.pi_gt_d6]
  have hfl0 : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
  have hfl_lt : Int.floor x < (nθ : Int) := by
    have h1 : (Int.floor x : ℝ) < (nθ : ℝ) := lt_of_le_of_lt (Int.floor_le x) hxlt
    exact_mod_cast h1
  set i : Fin nθ := ⟨(Int.floor x).toNat, by omega⟩
  have hi_eq : (i.val : Int) = Int.floor x := Int.toNat_of_nonneg hfl0
  have hi_cast : (i.val : ℝ) = (Int.floor x : ℝ) := by exact_mod_cast hi_eq
  have hx1 := (le_div_iff₀ h2pi_pos).mp (hi_cast ▸ Int.floor_le x)
  have hx2 := (div_le_iff₀ h2pi_pos).mp (hi_cast ▸ le_of_lt (Int.lt_floor_add_one x))
  have hAng : InAngleCellWithShift nθ i n θ := ⟨by linarith, by linarith⟩
  have hHitA : isTargetHitAngleCell nθ i = true := by
    unfold isTargetHitAngleCell
    simp only [decide_eq_true_eq]
    have h1 : Real.pi * (2 * (i.val : ℝ) - (nθ : ℝ)) ≤ (3 / 20 : ℝ) * (nθ : ℝ) := by
      have := hAng.1; nlinarith
    have h2 : -(3 / 20 : ℝ) * (nθ : ℝ) ≤ Real.pi * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) := by
      have := hAng.2; nlinarith
    have hc1 : 20 * (piLoNum : ℝ) * (2 * (i.val : ℝ) - (nθ : ℝ)) ≤
        3 * (nθ : ℝ) * (piDen : ℝ) := by
      by_cases hs : 0 ≤ 2 * (i.val : ℝ) - (nθ : ℝ)
      · have hm := mul_le_mul_of_nonneg_right (le_of_lt hpi_lo) hs
        rw [div_mul_eq_mul_div] at hm
        have hdiv : (piLoNum : ℝ) * (2 * (i.val : ℝ) - (nθ : ℝ)) / (piDen : ℝ) ≤
            (3 / 20 : ℝ) * (nθ : ℝ) := by linarith
        have := (div_le_iff₀ hpiDen_pos).mp hdiv
        linarith
      · have hpiLo_pos : (0 : ℝ) < (piLoNum : ℝ) := by unfold piLoNum; norm_num
        nlinarith
    have hc2 : -3 * (nθ : ℝ) * (piDen : ℝ) ≤
        20 * (piLoNum : ℝ) * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) := by
      by_cases hs : 2 * ((i.val : ℝ) + 1) - (nθ : ℝ) ≤ 0
      · have hm := mul_le_mul_of_nonpos_right (le_of_lt hpi_lo) hs
        rw [div_mul_eq_mul_div] at hm
        have hdiv : -(3 / 20 : ℝ) * (nθ : ℝ) ≤
            (piLoNum : ℝ) * (2 * ((i.val : ℝ) + 1) - (nθ : ℝ)) / (piDen : ℝ) := by linarith
        have := (le_div_iff₀ hpiDen_pos).mp hdiv
        linarith
      · have hpiLo_pos : (0 : ℝ) < (piLoNum : ℝ) := by unfold piLoNum; norm_num
        nlinarith
    exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2⟩
  have hω_ab := abs_le.mp hω
  unfold targetRadius at hω_ab
  set yW := (nω : ℝ) * (ω + omegaMax) / (2 * omegaMax)
  have h2om : 0 < 2 * omegaMax := by unfold omegaMax; norm_num
  have hy0 : 0 ≤ yW := by
    dsimp [yW]
    unfold omegaMax at h2om ⊢
    exact div_nonneg (mul_nonneg (le_of_lt hnωR) (by linarith)) (le_of_lt h2om)
  have hylt : yW < (nω : ℝ) := by
    dsimp [yW]; rw [div_lt_iff₀ h2om]; unfold omegaMax; nlinarith
  have hflW0 : 0 ≤ Int.floor yW := Int.floor_nonneg.mpr hy0
  have hflW_lt : Int.floor yW < (nω : Int) := by
    have h1 : (Int.floor yW : ℝ) < (nω : ℝ) := lt_of_le_of_lt (Int.floor_le yW) hylt
    exact_mod_cast h1
  set j : Fin nω := ⟨(Int.floor yW).toNat, by omega⟩
  have hj_eq : (j.val : Int) = Int.floor yW := Int.toNat_of_nonneg hflW0
  have hj_cast : (j.val : ℝ) = (Int.floor yW : ℝ) := by exact_mod_cast hj_eq
  have hj1 := (le_div_iff₀ h2om).mp (hj_cast ▸ Int.floor_le yW)
  have hj2 := (div_le_iff₀ h2om).mp (hj_cast ▸ le_of_lt (Int.lt_floor_add_one yW))
  have hVel : InVelCell nω j ω := ⟨by linarith, by linarith⟩
  have hHitV : isTargetHitVelCell nω j = true := by
    unfold isTargetHitVelCell
    simp only [decide_eq_true_eq]
    have h1 := hVel.1
    have h2 := hVel.2
    unfold omegaMax at h1 h2
    have hc1 : 50 * (2 * (j.val : ℝ) - (nω : ℝ)) ≤ 3 * (nω : ℝ) := by nlinarith
    have hc2 : -3 * (nω : ℝ) ≤ 50 * (2 * ((j.val : ℝ) + 1) - (nω : ℝ)) := by nlinarith
    exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2⟩
  exact ⟨i, j, by unfold isTargetHitCell; simp [hHitA, hHitV], hAng, hVel⟩

theorem pendulum_q30_box_ibp_cert_from_start_box {h1 h2 mTrig nθ nω : ℕ}
    (hnθ : 0 < nθ) (hnω : 0 < nω)
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig) (cert : CellCert nθ nω) (entryTol : ℝ)
    (hCert : CellCertValid cert)
    (hBox : CellAllowedByBoxIbp net tbl cert.allowed)
    (hStartGood : ∀ (i : Fin nθ) (j : Fin nω), isStartCell nθ nω i j = true →
      cert.good i j = true)
    (hTrig : TrigTableValid tbl entryTol) :
    ∀ (δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin mTrig) (wQ : ℕ → Int),
      PendulumZOHSolution θ ω δ u →
      δ ≤ toRealQ30 cert.deltaQ30 →
      (∀ k : ℕ,
        SensorConsistent mTrig rhoTheta rhoOmega
          (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
        u k = evalQ411Net net (tbl.sinTab (m k)) (tbl.cosTab (m k)) (wQ k)) →
      (∀ (i₀ : Fin nθ) (j₀ : Fin nω),
        cert.good i₀ j₀ = true → InCell nθ nω i₀ j₀ (θ 0) (ω 0) →
        ∃ k : ℕ, k ≤ cert.rank i₀ j₀ ∧ k ≤ cert.maxRank ∧
          ∃ n : Int,
            |θ ((k : ℝ) * decisionPeriod) - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
            |ω ((k : ℝ) * decisionPeriod)| ≤ targetRadius ∧
            ∀ t : ℝ, (k : ℝ) * decisionPeriod ≤ t →
              |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius) ∧
      (((∃ n₀ : Int, |θ 0 - (2 * (n₀ : ℝ) + 1) * Real.pi| ≤ startRadius) ∧
          |ω 0| ≤ startRadius) →
        ∃ k : ℕ, k ≤ cert.maxRank ∧
          ∃ n : Int,
            |θ ((k : ℝ) * decisionPeriod) - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
            |ω ((k : ℝ) * decisionPeriod)| ≤ targetRadius ∧
            ∀ t : ℝ, (k : ℝ) * decisionPeriod ≤ t →
              |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius) ∧
      (∀ (n : Int),
        (|θ 0 - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧ |ω 0| ≤ targetRadius) →
        ∀ t : ℝ, 0 ≤ t →
          |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius) ∧
      (∀ k : ℕ,
        |toRealQ411 (tbl.sinTab (m k)) - Real.sin (θ ((k : ℝ) * decisionPeriod))| ≤
          entryTol + trigBinHalfWidth mTrig + rhoTheta ∧
        |toRealQ411 (tbl.cosTab (m k)) - Real.cos (θ ((k : ℝ) * decisionPeriod))| ≤
          entryTol + trigBinHalfWidth mTrig + rhoTheta) := by
  intro δ θ ω u m wQ hOde hδ hCtrl
  have hAllowed := q411_box_ibp_cell_allowed_sound net tbl cert.allowed hBox
  have hMain : ∀ (i₀ : Fin nθ) (j₀ : Fin nω),
      cert.good i₀ j₀ = true → InCell nθ nω i₀ j₀ (θ 0) (ω 0) →
      ∃ k : ℕ, k ≤ cert.rank i₀ j₀ ∧ k ≤ cert.maxRank ∧
        ∃ n : Int,
          |θ ((k : ℝ) * decisionPeriod) - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
          |ω ((k : ℝ) * decisionPeriod)| ≤ targetRadius ∧
          ∀ t : ℝ, (k : ℝ) * decisionPeriod ≤ t →
            |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius :=
    fun i₀ j₀ hG hIn =>
      pendulum_cell_cert_soundness net tbl cert rhoTheta rhoOmega δ θ ω u m wQ i₀ j₀
        hCert hAllowed hOde hδ hCtrl hG hIn
  refine ⟨hMain, ?_, ?_, ?_⟩
  · rintro ⟨⟨n₀, hθ0⟩, hω0⟩
    obtain ⟨i₀, j₀, hSt, hIn⟩ := start_box_cell_cover hnθ hnω hθ0 hω0
    obtain ⟨k, _, hkMax, n, h1, h2, h3⟩ := hMain i₀ j₀ (hStartGood i₀ j₀ hSt) hIn
    exact ⟨k, hkMax, n, h1, h2, h3⟩
  · intro n ⟨hθ0, hω0⟩
    obtain ⟨i₀, j₀, hHit, hA, hV⟩ := target_box_cell_cover hnθ hnω n hθ0 hω0
    have hSt : cert.stay i₀ j₀ = true := hCert.2.1 i₀ j₀ hHit
    have hstay := stay_forever net tbl cert rhoTheta rhoOmega δ θ ω u m wQ hCert hAllowed hOde
      hδ hCtrl 0 n i₀ j₀ hSt (by simpa using hA) (by simpa using hV)
    simpa using hstay
  · intro k
    exact trigTableValid_angleBin_err hTrig (hCtrl k).1.1

private lemma continuousOn_zoh_prefix {f : ℝ → ℝ}
    (h : ∀ k : ℕ, ContinuousOn f
      (Set.Icc ((k : ℝ) * decisionPeriod) (((k : ℝ) + 1) * decisionPeriod))) :
    ∀ N : ℕ, ContinuousOn f (Set.Icc 0 ((N : ℝ) * decisionPeriod))
  | 0 => by
    have h0 := h 0
    simp only [Nat.cast_zero, zero_mul] at h0 ⊢
    exact h0.mono (Set.Icc_subset_Icc_right (by unfold decisionPeriod; norm_num))
  | N + 1 => by
    have hN := continuousOn_zoh_prefix h N
    have hU : Set.Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * decisionPeriod) =
        Set.Icc 0 ((N : ℝ) * decisionPeriod) ∪
        Set.Icc ((N : ℝ) * decisionPeriod) (((N : ℝ) + 1) * decisionPeriod) := by
      have heq : (((N + 1 : ℕ) : ℝ) * decisionPeriod) = ((N : ℝ) + 1) * decisionPeriod := by
        push_cast; ring
      rw [heq]
      exact (Set.Icc_union_Icc_eq_Icc
        (mul_nonneg (Nat.cast_nonneg N) (by unfold decisionPeriod; norm_num))
        (by unfold decisionPeriod; linarith)).symm
    rw [hU]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hN, h N⟩

private lemma ge_of_zoh_deriv_nonneg {f : ℝ → ℝ} {T : ℝ}
    (hCont : ∀ k : ℕ, ContinuousOn f
      (Set.Icc ((k : ℝ) * decisionPeriod) (((k : ℝ) + 1) * decisionPeriod)))
    (hDeriv : ∀ (k : ℕ) (x : ℝ),
      x ∈ Set.Ioo ((k : ℝ) * decisionPeriod) (((k : ℝ) + 1) * decisionPeriod) →
      x < T → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    ∀ (N : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → b ≤ (N : ℝ) * decisionPeriod → f a ≤ f b
  | 0, a, b, ha, hab, _, hbN => by
    simp only [Nat.cast_zero, zero_mul] at hbN
    have heq : a = b := by linarith
    rw [heq]
  | N + 1, a, b, ha, hab, hbT, hbN => by
    by_cases h1 : b ≤ (N : ℝ) * decisionPeriod
    · exact ge_of_zoh_deriv_nonneg hCont hDeriv N a b ha hab hbT h1
    · have hN1 : (((N + 1 : ℕ) : ℝ) * decisionPeriod) = ((N : ℝ) + 1) * decisionPeriod := by
        push_cast; ring
      rw [hN1] at hbN
      by_cases h2 : (N : ℝ) * decisionPeriod ≤ a
      · exact ge_of_exists_hasDerivAt_nonneg hab
          ((hCont N).mono (Set.Icc_subset_Icc h2 hbN))
          (fun x hx => hDeriv N x ⟨lt_of_le_of_lt h2 hx.1, lt_of_lt_of_le hx.2 hbN⟩
            (lt_of_lt_of_le hx.2 hbT))
      · have hle1 := ge_of_zoh_deriv_nonneg hCont hDeriv N a ((N : ℝ) * decisionPeriod) ha
          (le_of_lt (not_le.mp h2)) (le_trans (le_of_lt (not_le.mp h1)) hbT) le_rfl
        have hle2 := ge_of_exists_hasDerivAt_nonneg (le_of_lt (not_le.mp h1))
          ((hCont N).mono (Set.Icc_subset_Icc le_rfl hbN))
          (fun x hx => hDeriv N x ⟨hx.1, lt_of_lt_of_le hx.2 hbN⟩ (lt_of_lt_of_le hx.2 hbT))
        exact le_trans hle1 hle2

private lemma witness_periodic_wobble :
    ∃ θ ω : ℝ → ℝ,
      PendulumZOHSolution θ ω (1 / 200)
        (fun k => if k % 2 = 0 then ⟨5, by omega⟩ else ⟨3, by omega⟩) ∧
      θ (1 / 10) = -(1 / 2000) ∧
      ω 0 = -(1 / 100) ∧
      (∀ t : ℝ, 0 ≤ t → |θ t| ≤ targetRadius ∧ |ω t| ≤ targetRadius) := by
  let idx : ℝ → Int := fun t => Int.floor (5 * t)
  let s : ℝ → ℝ := fun t => t - (idx t : ℝ) / 5
  let sgn : ℝ → ℝ := fun t => if idx t % 2 = 0 then 1 else -1
  let θ : ℝ → ℝ := fun t => sgn t * (-(1 / 100) * s t + (1 / 20) * (s t) ^ 2)
  let ω : ℝ → ℝ := fun t => sgn t * (-(1 / 100) + (1 / 10) * s t)
  have hs_bounds : ∀ t : ℝ, 0 ≤ s t ∧ s t < 1 / 5 := by
    intro t
    have h1 := Int.floor_le (5 * t)
    have h2 := Int.lt_floor_add_one (5 * t)
    dsimp [s, idx]
    exact ⟨by linarith, by linarith⟩
  have hsgn_abs : ∀ t : ℝ, |sgn t| = 1 := by
    intro t; dsimp [sgn]; split_ifs <;> norm_num
  have hθ_abs : ∀ t : ℝ, |θ t| ≤ 1 / 2000 := by
    intro t
    have hs := hs_bounds t
    dsimp [θ]
    rw [abs_mul, hsgn_abs t, one_mul]
    have hq : -(1 / 100) * s t + (1 / 20) * (s t) ^ 2 =
        -(1 / 20) * (s t * (1 / 5 - s t)) := by ring
    have h1 : 0 ≤ s t * (1 / 5 - s t) := mul_nonneg hs.1 (by linarith)
    have h2 : s t * (1 / 5 - s t) ≤ 1 / 100 := by nlinarith [sq_nonneg (s t - 1 / 10)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hω_abs : ∀ t : ℝ, |ω t| ≤ 1 / 100 := by
    intro t
    have hs := hs_bounds t
    dsimp [ω]
    rw [abs_mul, hsgn_abs t, one_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨θ, ω, ?_, ?_, ?_, ?_⟩
  · intro k
    let sg : ℝ := if k % 2 = 0 then 1 else -1
    let pθ : ℝ → ℝ := fun t =>
      sg * (-(1 / 100) * (t - (k : ℝ) * decisionPeriod) +
        (1 / 20) * (t - (k : ℝ) * decisionPeriod) ^ 2)
    let pω : ℝ → ℝ := fun t =>
      sg * (-(1 / 100) + (1 / 10) * (t - (k : ℝ) * decisionPeriod))
    have heq_on : ∀ t ∈ Set.Icc ((k : ℝ) * decisionPeriod) (((k : ℝ) + 1) * decisionPeriod),
        θ t = pθ t ∧ ω t = pω t := by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hfl : idx t = (k : Int) := by
          dsimp [idx]
          rw [Int.floor_eq_iff]
          have h1 := ht.1; unfold decisionPeriod at h1 hlt
          push_cast; exact ⟨by linarith, by linarith⟩
        have hs_eq : s t = t - (k : ℝ) * decisionPeriod := by
          dsimp [s]; rw [hfl]; unfold decisionPeriod; push_cast; ring
        have hpar : ((k : Int) % 2 = 0) ↔ (k % 2 = 0) := by omega
        have hsg : sgn t = sg := by
          dsimp [sgn, sg]; rw [hfl]
          by_cases hk : k % 2 = 0
          · have hk' : (k : Int) % 2 = 0 := hpar.mpr hk
            simp [hk, hk']
          · have hk' : ¬ ((k : Int) % 2 = 0) := fun h => hk (hpar.mp h)
            simp [hk, hk']
        dsimp [θ, ω, pθ, pω]
        rw [hsg, hs_eq]
        exact ⟨rfl, rfl⟩
      · have hfl : idx (((k : ℝ) + 1) * decisionPeriod) = (k : Int) + 1 := by
          dsimp [idx]
          rw [Int.floor_eq_iff]
          unfold decisionPeriod; push_cast
          exact ⟨by linarith, by linarith⟩
        have hs_eq : s (((k : ℝ) + 1) * decisionPeriod) = 0 := by
          dsimp [s]; rw [hfl]; unfold decisionPeriod; push_cast; ring
        have hsg_neg : sgn (((k : ℝ) + 1) * decisionPeriod) = -sg := by
          dsimp [sgn, sg]; rw [hfl]
          by_cases hk : k % 2 = 0
          · have h1 : ¬ (((k : Int) + 1) % 2 = 0) := by omega
            simp [hk, h1]
          · have h1 : ((k : Int) + 1) % 2 = 0 := by omega
            simp [hk, h1]
        have hdt : ((k : ℝ) + 1) * decisionPeriod - (k : ℝ) * decisionPeriod = 1 / 5 := by
          unfold decisionPeriod; ring
        dsimp [θ, ω, pθ, pω]
        rw [hs_eq, hsg_neg, hdt]
        exact ⟨by ring, by ring⟩
    have hpθ_cont : Continuous pθ := by unfold pθ; fun_prop
    have hpω_cont : Continuous pω := by unfold pω; fun_prop
    refine ⟨hpθ_cont.continuousOn.congr (fun t ht => (heq_on t ht).1),
      hpω_cont.continuousOn.congr (fun t ht => (heq_on t ht).2), ?_⟩
    intro t ht
    have hnhds : Set.Ioo ((k : ℝ) * decisionPeriod) (((k : ℝ) + 1) * decisionPeriod) ∈ nhds t :=
      Ioo_mem_nhds ht.1 ht.2
    have hevθ : θ =ᶠ[nhds t] pθ := Filter.eventually_of_mem hnhds
      (fun x hx => (heq_on x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).1)
    have hevω : ω =ᶠ[nhds t] pω := Filter.eventually_of_mem hnhds
      (fun x hx => (heq_on x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).2)
    have hdθp : HasDerivAt pθ (pω t) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - (k : ℝ) * decisionPeriod) 1 t :=
        (hasDerivAt_id' t).sub_const _
      have h1 := ((hsub.const_mul (-(1 / 100 : ℝ))).add
        ((hsub.pow 2).const_mul (1 / 20 : ℝ))).const_mul sg
      have heq_f : pθ =ᶠ[nhds t] (fun y => sg *
          (((fun y => -(1 / 100 : ℝ) * (y - (k : ℝ) * decisionPeriod)) +
            fun y => (1 / 20 : ℝ) * ((fun x => x - (k : ℝ) * decisionPeriod) ^ 2) y) y)) :=
        Filter.Eventually.of_forall (fun x => by dsimp [pθ])
      exact (h1.congr_of_eventuallyEq heq_f).congr_deriv (by
        dsimp [pω]; simp only [pow_one, mul_one]; ring)
    have hdωp : HasDerivAt pω (sg * (1 / 10)) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - (k : ℝ) * decisionPeriod) 1 t :=
        (hasDerivAt_id' t).sub_const _
      have h1 := ((hasDerivAt_const t (-(1 / 100 : ℝ))).add
        (hsub.const_mul (1 / 10 : ℝ))).const_mul sg
      convert h1 using 1
      ring
    have hωt : ω t = pω t := (heq_on t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).2
    refine ⟨hωt ▸ hdθp.congr_of_eventuallyEq hevθ, sg * (1 / 10),
      hdωp.congr_of_eventuallyEq hevω, ?_⟩
    have hu : torqueReal (if k % 2 = 0 then ⟨5, by omega⟩ else ⟨3, by omega⟩) =
        sg * (1 / 10) := by
      dsimp [sg]; unfold torqueReal
      split_ifs <;> norm_num
    rw [hu]
    have hsub : sg * (1 / 10) - (Real.sin (θ t) + sg * (1 / 10)) = -Real.sin (θ t) := by ring
    rw [hsub, abs_neg]
    have hsin_le : |Real.sin (θ t)| ≤ |θ t| := by
      have h1 := Real.abs_sin_sub_sin_le (θ t) 0
      simpa using h1
    linarith [hθ_abs t]
  · have hfl : idx (1 / 10) = 0 := by
      dsimp [idx]; rw [Int.floor_eq_iff]; norm_num
    dsimp [θ, sgn, s]; rw [hfl]; norm_num
  · have hfl : idx 0 = 0 := by
      dsimp [idx]; rw [Int.floor_eq_iff]; norm_num
    dsimp [ω, sgn, s]; rw [hfl]; norm_num
  · intro t _
    unfold targetRadius
    exact ⟨by linarith [hθ_abs t], by linarith [hω_abs t]⟩

private lemma witness_upright_instability (θ ω : ℝ → ℝ)
    (hOde : PendulumZOHSolution θ ω 0 (fun _ => ⟨4, by omega⟩))
    (hθ0 : θ 0 = 1 / 10) (hω0 : ω 0 = 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 3, ∀ n : Int, stayRadius < |θ t - 2 * Real.pi * (n : ℝ)| := by
  have hθ_cont3 : ContinuousOn θ (Set.Icc (0 : ℝ) 3) := by
    have h15 := continuousOn_zoh_prefix (fun k => (hOde k).1) 15
    have h3 : ((15 : ℕ) : ℝ) * decisionPeriod = 3 := by unfold decisionPeriod; norm_num
    rwa [h3] at h15
  have hω_cont3 : ContinuousOn ω (Set.Icc (0 : ℝ) 3) := by
    have h15 := continuousOn_zoh_prefix (fun k => (hOde k).2.1) 15
    have h3 : ((15 : ℕ) : ℝ) * decisionPeriod = 3 := by unfold decisionPeriod; norm_num
    rwa [h3] at h15
  have hexits : ∃ t₁ ∈ Set.Icc (0 : ℝ) 3, 1 / 2 < θ t₁ := by
    by_contra hall
    push Not at hall
    let Lθ : ℝ → ℝ := fun t =>
      (99 / 1000) * Real.cosh ((9 / 10) * t) - (1 / 900) * Real.sinh ((9 / 10) * t)
    let Lω : ℝ → ℝ := fun t =>
      (891 / 10000) * Real.sinh ((9 / 10) * t) - (1 / 1000) * Real.cosh ((9 / 10) * t)
    have hLθ_cont : Continuous Lθ := by unfold Lθ; fun_prop
    have hLω_cont : Continuous Lω := by unfold Lω; fun_prop
    have hLθ_deriv : ∀ t : ℝ, HasDerivAt Lθ (Lω t) t := by
      intro t
      have hm : HasDerivAt (fun x : ℝ => (9 / 10 : ℝ) * x) (9 / 10) t := by
        simpa using (hasDerivAt_id' t).const_mul (9 / 10 : ℝ)
      have h1 := ((hm.cosh.const_mul (99 / 1000 : ℝ)).sub
        (hm.sinh.const_mul (1 / 900 : ℝ)))
      convert h1 using 1
      dsimp [Lω]; ring
    have hLω_deriv : ∀ t : ℝ, HasDerivAt Lω ((81 / 100) * Lθ t) t := by
      intro t
      have hm : HasDerivAt (fun x : ℝ => (9 / 10 : ℝ) * x) (9 / 10) t := by
        simpa using (hasDerivAt_id' t).const_mul (9 / 10 : ℝ)
      have h1 := ((hm.sinh.const_mul (891 / 10000 : ℝ)).sub
        (hm.cosh.const_mul (1 / 1000 : ℝ)))
      convert h1 using 1
      dsimp [Lθ]; ring
    have hLθ_pos : ∀ t : ℝ, 0 < Lθ t := by
      intro t
      dsimp [Lθ]
      rw [Real.cosh_eq, Real.sinh_eq]
      have h1 : 0 < Real.exp ((9 / 10) * t) := Real.exp_pos _
      have h2 : 0 < Real.exp (-((9 / 10) * t)) := Real.exp_pos _
      linarith
    have hsin_lb : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → (81 / 100) * x ≤ Real.sin x := by
      intro x hx0 hx1
      have ht := (sin_cos_taylor_bound 1 x).2
      have hsum : (∑ k ∈ Finset.range 1,
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) = x := by
        simp [Nat.factorial]
      rw [hsum, abs_of_nonneg hx0] at ht
      have hab := abs_le.mp ht
      have hfac : ((2 * 1 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac] at hab
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hx3 : x ^ (2 * 1 + 1) ≤ (1 / 4) * x := by
        have hp : x ^ (2 * 1 + 1) = x ^ 2 * x := by ring
        rw [hp]; nlinarith
      linarith
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 3 | θ t ≤ Lθ t ∨ ω t ≤ Lω t}
    have hS_empty : S = ∅ := by
      by_contra hne
      have hne' : S.Nonempty := Set.ne_empty_iff_nonempty.mp hne
      let g : ℝ → ℝ := fun t => max (Lθ t - θ t) (Lω t - ω t)
      have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 3) :=
        ContinuousOn.sup (hLθ_cont.continuousOn.sub hθ_cont3)
          (hLω_cont.continuousOn.sub hω_cont3)
      have hS_eq : S = Set.Icc (0 : ℝ) 3 ∩ g ⁻¹' Set.Ici 0 := by
        ext t
        simp only [S, g, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
          le_max_iff, sub_nonneg]
      have hS_closed : IsClosed S := by
        rw [hS_eq]
        exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_compact : IsCompact S :=
        isCompact_Icc.of_isClosed_subset hS_closed (fun t ht => ht.1)
      obtain ⟨tStar, htStar_mem, htStar_min⟩ := hS_compact.exists_isLeast hne'
      have h0_not : (0 : ℝ) ∉ S := by
        intro h0
        have hLθ0 : Lθ 0 = 99 / 1000 := by simp [Lθ]
        have hLω0 : Lω 0 = -(1 / 1000) := by simp [Lω]
        rcases h0.2 with h1 | h2 <;> linarith
      have htStar_pos : 0 < tStar :=
        lt_of_le_of_ne htStar_mem.1.1 (fun h => h0_not (h ▸ htStar_mem))
      have habove : ∀ t ∈ Set.Ioo (0 : ℝ) tStar, Lθ t < θ t ∧ Lω t < ω t := by
        intro t ht
        have ht_not : t ∉ S := fun hm => not_le_of_gt ht.2 (htStar_min hm)
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 3 :=
          ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) htStar_mem.1.2⟩
        have hnot_or : ¬ (θ t ≤ Lθ t ∨ ω t ≤ Lω t) := fun h => ht_not ⟨ht_icc, h⟩
        push Not at hnot_or
        exact hnot_or
      have hθ_ge : θ 0 - Lθ 0 ≤ θ tStar - Lθ tStar :=
        ge_of_zoh_deriv_nonneg (T := tStar)
          (fun k => (hOde k).1.sub hLθ_cont.continuousOn)
          (fun k x hx hxt => by
            have hx0 : 0 < x := lt_of_le_of_lt
              (mul_nonneg (Nat.cast_nonneg k) (by unfold decisionPeriod; norm_num)) hx.1
            have hab := habove x ⟨hx0, hxt⟩
            exact ⟨ω x - Lω x, (hOde k).2.2 x hx |>.1.sub (hLθ_deriv x), by linarith⟩)
          15 0 tStar le_rfl (le_of_lt htStar_pos) le_rfl
          (by unfold decisionPeriod; linarith [htStar_mem.1.2])
      have hω_ge : ω 0 - Lω 0 ≤ ω tStar - Lω tStar :=
        ge_of_zoh_deriv_nonneg (T := tStar)
          (fun k => (hOde k).2.1.sub hLω_cont.continuousOn)
          (fun k x hx hxt => by
            have hx0 : 0 < x := lt_of_le_of_lt
              (mul_nonneg (Nat.cast_nonneg k) (by unfold decisionPeriod; norm_num)) hx.1
            have hab := habove x ⟨hx0, hxt⟩
            obtain ⟨_, a, ha, ha_err⟩ := (hOde k).2.2 x hx
            have hu4 : torqueReal ⟨4, by omega⟩ = 0 := by unfold torqueReal; norm_num
            rw [hu4, add_zero] at ha_err
            have ha_eq : a = Real.sin (θ x) := sub_eq_zero.mp (abs_nonpos_iff.mp ha_err)
            have hθ_le : θ x ≤ 1 / 2 :=
              hall x ⟨le_of_lt hx0, le_trans (le_of_lt hxt) htStar_mem.1.2⟩
            have hθ_pos : 0 ≤ θ x := le_of_lt (lt_trans (hLθ_pos x) hab.1)
            have hsin := hsin_lb (θ x) hθ_pos hθ_le
            exact ⟨a - (81 / 100) * Lθ x, ha.sub (hLω_deriv x), by rw [ha_eq]; linarith⟩)
          15 0 tStar le_rfl (le_of_lt htStar_pos) le_rfl
          (by unfold decisionPeriod; linarith [htStar_mem.1.2])
      have hLθ0 : Lθ 0 = 99 / 1000 := by simp [Lθ]
      have hLω0 : Lω 0 = -(1 / 1000) := by simp [Lω]
      rcases htStar_mem.2 with h1 | h2 <;> linarith
    have h3_not : (3 : ℝ) ∉ S := by rw [hS_empty]; exact Set.notMem_empty 3
    have hLθ3_lt : Lθ 3 < θ 3 := by
      have hnot : ¬ (θ 3 ≤ Lθ 3 ∨ ω 3 ≤ Lω 3) :=
        fun h => h3_not ⟨⟨by norm_num, le_rfl⟩, h⟩
      push Not at hnot
      exact hnot.1
    have hexp2 : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      intro x hx
      have h := ge_of_exists_hasDerivAt_nonneg hx
        (by fun_prop : Continuous (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2))).continuousOn
        (fun t ht => by
          have hp : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + t) t := by
            convert ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
              ((hasDerivAt_pow 2 t).div_const 2) using 1
            norm_num
          exact ⟨Real.exp t - (1 + t), (Real.hasDerivAt_exp t).sub hp,
            by linarith [Real.add_one_le_exp t]⟩)
      simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_self] at h
      linarith
    have hexp3 : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
      intro x hx
      have h := ge_of_exists_hasDerivAt_nonneg hx
        (by fun_prop : Continuous
          (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))).continuousOn
        (fun t ht => by
          have hp : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3 / 6)
              (1 + t + t ^ 2 / 2) t := by
            convert (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
              ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 3 t).div_const 6) using 1
            norm_num; ring
          exact ⟨Real.exp t - (1 + t + t ^ 2 / 2), (Real.hasDerivAt_exp t).sub hp,
            by linarith [hexp2 t (le_of_lt ht.1)]⟩)
      simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_self] at h
      linarith
    have hLθ3_gt : 1 / 2 < Lθ 3 := by
      dsimp [Lθ]
      rw [Real.cosh_eq, Real.sinh_eq]
      have he1 := hexp3 (27 / 10) (by norm_num)
      have he2 : 0 < Real.exp (-(27 / 10 : ℝ)) := Real.exp_pos _
      have harg : (9 / 10 : ℝ) * 3 = 27 / 10 := by norm_num
      rw [harg]
      linarith
    have h3_le := hall 3 ⟨by norm_num, le_rfl⟩
    linarith
  obtain ⟨t₁, ht₁, hθt₁⟩ := hexits
  have hivt := intermediate_value_Icc ht₁.1
    (hθ_cont3.mono (Set.Icc_subset_Icc_right ht₁.2))
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (θ 0) (θ t₁) := ⟨by linarith, le_of_lt hθt₁⟩
  obtain ⟨t, ht, hθt⟩ := hivt hmem
  refine ⟨t, ⟨ht.1, le_trans ht.2 ht₁.2⟩, fun n => ?_⟩
  rw [hθt]
  unfold stayRadius
  by_cases hn0 : n = 0
  · subst hn0; norm_num
  · by_cases hpos : 0 < n
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : Int) ≤ n by omega)
      have hge : 2 * Real.pi * (n : ℝ) ≥ 6 := by nlinarith [Real.pi_gt_d6]
      rw [abs_of_neg (by linarith)]; linarith
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ (-1 : Int) by omega)
      have hle : 2 * Real.pi * (n : ℝ) ≤ -6 := by nlinarith [Real.pi_gt_d6]
      rw [abs_of_pos (by linarith)]; linarith

theorem pendulum_witnesses_and_controls :
    (PendulumZOHSolution (fun _ => 0) (fun _ => 0) 0 (fun _ => ⟨4, by omega⟩) ∧
      |(0 : ℝ)| ≤ targetRadius ∧ |(0 : ℝ)| ≤ stayRadius) ∧
    (∃ θ ω : ℝ → ℝ,
      PendulumZOHSolution θ ω (1 / 200)
        (fun k => if k % 2 = 0 then ⟨5, by omega⟩ else ⟨3, by omega⟩) ∧
      θ (1 / 10) = -(1 / 2000) ∧
      ω 0 = -(1 / 100) ∧
      (∀ t : ℝ, 0 ≤ t → |θ t| ≤ targetRadius ∧ |ω t| ≤ targetRadius)) ∧
    (∀ θ ω : ℝ → ℝ,
      PendulumZOHSolution θ ω 0 (fun _ => ⟨4, by omega⟩) →
      θ 0 = 1 / 10 → ω 0 = 0 →
      ∃ t ∈ Set.Icc (0 : ℝ) 3, ∀ n : Int, stayRadius < |θ t - 2 * Real.pi * (n : ℝ)|) ∧
    (∀ {nθ nω : ℕ} (cert : CellCert nθ nω) (i : Fin nθ) (j : Fin nω) (k : Fin 9),
      cert.good i j = true →
      isTargetCell nθ nω i j = false →
      cert.allowed i j k = true →
      InFlowEndCells nθ nω (q30FlowStep nθ nω cert.deltaQ30 i j k) i j →
      ¬ CellCertValid cert) ∧
    (PendulumZOHSolution (fun _ => Real.pi) (fun _ => 0) 0 (fun _ => ⟨4, by omega⟩) ∧
      ∀ n : Int, targetRadius < |Real.pi - 2 * Real.pi * (n : ℝ)|) ∧
    (let θ : ℝ → ℝ := fun t => 2998 / 10000 + (209 / 20000) * t - (209 / 4000) * t ^ 2
     let ω : ℝ → ℝ := fun t => 209 / 20000 - (209 / 2000) * t
     PendulumIntervalODE θ ω 0 decisionPeriod (torqueReal ⟨0, by omega⟩) (1 / 200) ∧
     (|θ 0| ≤ stayRadius ∧ |ω 0| ≤ stayRadius) ∧
     (|θ decisionPeriod| ≤ stayRadius ∧ |ω decisionPeriod| ≤ stayRadius) ∧
     (∀ n : Int, stayRadius < |θ (decisionPeriod / 2) - 2 * Real.pi * (n : ℝ)|)) := by
  refine ⟨?_, witness_periodic_wobble, witness_upright_instability, ?_, ?_, ?_⟩
  · refine ⟨fun _ => ⟨continuousOn_const, continuousOn_const, fun t _ =>
        ⟨hasDerivAt_const t (0 : ℝ), 0, hasDerivAt_const t (0 : ℝ),
          by unfold torqueReal; simp⟩⟩,
      by unfold targetRadius; norm_num, by unfold stayRadius; norm_num⟩
  · intro nθ nω cert i j k hGood hNotTgt hAll hSelf hValid
    have h1 := (hValid.1 i j hGood).2
    rcases h1 with hTgt | hStep
    · rw [hTgt] at hNotTgt; exact Bool.noConfusion hNotTgt
    · have h2 := (hStep k hAll).2 i j hSelf
      exact lt_irrefl _ h2.2
  · refine ⟨fun _ => ⟨continuousOn_const, continuousOn_const, fun t _ =>
        ⟨hasDerivAt_const t Real.pi, 0, hasDerivAt_const t (0 : ℝ),
          by unfold torqueReal; simp [Real.sin_pi]⟩⟩,
      fun n => ?_⟩
    unfold targetRadius
    by_cases hpos : 0 < n
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : Int) ≤ n by omega)
      have hge : 2 * Real.pi * (n : ℝ) - Real.pi ≥ Real.pi := by nlinarith [Real.pi_gt_d6]
      rw [abs_of_neg (by linarith [Real.pi_gt_d6])]; linarith [Real.pi_gt_d6]
    · have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ (0 : Int) by omega)
      have hge : Real.pi - 2 * Real.pi * (n : ℝ) ≥ Real.pi := by nlinarith [Real.pi_gt_d6]
      rw [abs_of_pos (by linarith [Real.pi_gt_d6])]; linarith [Real.pi_gt_d6]
  · intro θ ω
    refine ⟨⟨by unfold θ; fun_prop, by unfold ω; fun_prop, fun t ht => ?_⟩, ?_, ?_, ?_⟩
    · have hdθ : HasDerivAt θ (ω t) t := by
        have h1 := ((hasDerivAt_const t (2998 / 10000 : ℝ)).add
          ((hasDerivAt_id' t).const_mul (209 / 20000 : ℝ))).sub
          ((hasDerivAt_pow 2 t).const_mul (209 / 4000 : ℝ))
        convert h1 using 1
        dsimp [ω]; norm_num; ring
      have hdω : HasDerivAt ω (-(209 / 2000)) t := by
        have h1 := (hasDerivAt_const t (209 / 20000 : ℝ)).sub
          ((hasDerivAt_id' t).const_mul (209 / 2000 : ℝ))
        convert h1 using 1
        ring
      refine ⟨hdθ, -(209 / 2000), hdω, ?_⟩
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 / 5 := by have := ht.2; unfold decisionPeriod at this; exact this
      have hθ_lo : 2998 / 10000 ≤ θ t := by
        dsimp [θ]
        have hq : (209 / 20000 : ℝ) * t - (209 / 4000) * t ^ 2 =
            (209 / 4000) * (t * (1 / 5 - t)) := by ring
        have hpos : 0 ≤ t * (1 / 5 - t) := mul_nonneg (le_of_lt ht0) (by linarith)
        linarith
      have hθ_hi : θ t ≤ 3004 / 10000 := by
        dsimp [θ]
        have hsq : 0 ≤ (t - 1 / 10) ^ 2 := sq_nonneg _
        linarith
      have htay := (sin_cos_taylor_bound 2 (θ t)).2
      have hsum : (∑ k ∈ Finset.range 2,
          (-1 : ℝ) ^ k * (θ t) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
          θ t - (θ t) ^ 3 / 6 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num; ring
      rw [hsum, abs_of_nonneg (by linarith : 0 ≤ θ t)] at htay
      have hrem : (θ t) ^ (2 * 2 + 1) / ((2 * 2 + 1).factorial : ℝ) ≤ 1 / 40000 := by
        have hfac : ((2 * 2 + 1).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
        rw [hfac]
        have hp5 : (θ t) ^ 5 ≤ (3004 / 10000 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by linarith) hθ_hi 5
        have hnum : (3004 / 10000 : ℝ) ^ 5 / 120 ≤ 1 / 40000 := by norm_num
        linarith
      have hpoly_lo : 2952 / 10000 ≤ θ t - (θ t) ^ 3 / 6 := by
        have hp3 : (θ t) ^ 3 ≤ (3004 / 10000 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hθ_hi 3
        have hnum : (2998 / 10000 : ℝ) - (3004 / 10000 : ℝ) ^ 3 / 6 ≥ 2952 / 10000 := by norm_num
        linarith
      have hpoly_hi : θ t - (θ t) ^ 3 / 6 ≤ 2960 / 10000 := by
        have hp3 : (2998 / 10000 : ℝ) ^ 3 ≤ (θ t) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hθ_lo 3
        have hnum : (3004 / 10000 : ℝ) - (2998 / 10000 : ℝ) ^ 3 / 6 ≤ 2960 / 10000 := by norm_num
        linarith
      have hu0 : torqueReal ⟨0, by omega⟩ = -(4 / 10) := by unfold torqueReal; norm_num
      rw [hu0]
      have hab := abs_le.mp (le_trans htay hrem)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · dsimp [θ, ω]; unfold stayRadius; norm_num
    · dsimp [θ, ω]; unfold decisionPeriod stayRadius; norm_num
    · intro n
      dsimp [θ]; unfold decisionPeriod stayRadius
      by_cases hn0 : n = 0
      · subst hn0; norm_num
      · by_cases hpos : 0 < n
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : Int) ≤ n by omega)
          have hge : 2 * Real.pi * (n : ℝ) ≥ 6 := by nlinarith [Real.pi_gt_d6]
          rw [abs_of_neg (by linarith)]; linarith
        · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ (-1 : Int) by omega)
          have hle : 2 * Real.pi * (n : ℝ) ≤ -6 := by nlinarith [Real.pi_gt_d6]
          rw [abs_of_pos (by linarith)]; linarith

assert_pure_kernel checkTrigTable_sound
assert_pure_kernel q411_box_ibp_cell_allowed_sound
assert_pure_kernel q411_mirror_strict_allowed_sound
assert_pure_kernel pendulum_gronwall_cosh_sinh_enclosure
assert_pure_kernel q30_flow_step_sound
assert_pure_kernel pendulum_cell_cert_soundness
assert_pure_kernel pendulum_q30_box_ibp_cert_from_start_box
assert_pure_kernel pendulum_witnesses_and_controls

assert_statement_coupled checkTrigTable_sound [checkTrigTableEntry, TrigTableValid]
assert_statement_coupled q411_box_ibp_cell_allowed_sound [CellAllowedByBoxIbp, CellAllowedSound]
assert_statement_coupled q411_mirror_strict_allowed_sound [
  IsMirrorPairedNet, mirrorBox, q411BoxIbpStrictAllowed, mirrorFin9, evalQ411Net]
assert_statement_coupled pendulum_gronwall_cosh_sinh_enclosure [
  PendulumIntervalODE, Real.cosh, Real.sinh]
set_option maxHeartbeats 3200000 in
assert_statement_coupled q30_flow_step_sound [
  q30FlowStep, PendulumIntervalODE, InFlowEndCells, InCell]
set_option maxHeartbeats 3200000 in
assert_statement_coupled pendulum_cell_cert_soundness [
  CellCertValid, CellAllowedSound, PendulumZOHSolution, SensorConsistent, InCell,
  targetRadius, stayRadius]
set_option maxHeartbeats 3200000 in
assert_statement_coupled pendulum_q30_box_ibp_cert_from_start_box [
  CellCertValid, CellAllowedByBoxIbp, TrigTableValid, PendulumZOHSolution, SensorConsistent,
  isStartCell, targetRadius, stayRadius]
assert_statement_coupled pendulum_witnesses_and_controls [
  PendulumZOHSolution, PendulumIntervalODE, CellCertValid, q30FlowStep, targetRadius, stayRadius]

end PhysProof.NeuralControl
