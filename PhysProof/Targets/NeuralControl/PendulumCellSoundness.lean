import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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
  (∀ (r : Fin p2) (q : Fin p1),
    let er : Fin (2 * p2) := ⟨2 * r.val, by have hr := r.isLt; omega⟩
    let or_ : Fin (2 * p2) := ⟨2 * r.val + 1, by have hr := r.isLt; omega⟩
    let eq_ : Fin (2 * p1) := ⟨2 * q.val, by have hq := q.isLt; omega⟩
    let oq : Fin (2 * p1) := ⟨2 * q.val + 1, by have hq := q.isLt; omega⟩
    net.w2 or_ eq_ = net.w2 er oq ∧
    net.w2 or_ oq = net.w2 er eq_ ∧
    net.b2 or_ = net.b2 er) ∧
  (∀ (k : Fin 9) (r : Fin p2),
    let er : Fin (2 * p2) := ⟨2 * r.val, by have hr := r.isLt; omega⟩
    let or_ : Fin (2 * p2) := ⟨2 * r.val + 1, by have hr := r.isLt; omega⟩
    net.w3 (mirrorFin9 k) er = net.w3 k or_ ∧
    net.w3 (mirrorFin9 k) or_ = net.w3 k er ∧
    net.b3 (mirrorFin9 k) = net.b3 k)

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

theorem argmaxFin9_spec (y : Fin 9 → Int) :
    ∀ j : Fin 9,
      y j ≤ y (argmaxFin9 y) ∧
      (j.val < (argmaxFin9 y).val → y j < y (argmaxFin9 y)) := by
  sorry

theorem checkTrigTable_sound {mTrig : ℕ} (tbl : TrigTable mTrig) (hm : 0 < mTrig)
    (hChk : ∀ m : Fin mTrig, checkTrigTableEntry tbl m = true) :
    TrigTableValid tbl (1 / 4096 + 1 / 1000000) := by
  sorry

theorem trig_table_sensor_fidelity {mTrig : ℕ} (tbl : TrigTable mTrig)
    (entryTol ρθ θ : ℝ) (m : Fin mTrig)
    (hTrig : TrigTableValid tbl entryTol)
    (hBin : AngleBinConsistent mTrig ρθ θ m) :
    |toRealQ411 (tbl.sinTab m) - Real.sin θ| ≤ entryTol + trigBinHalfWidth mTrig + ρθ ∧
    |toRealQ411 (tbl.cosTab m) - Real.cos θ| ≤ entryTol + trigBinHalfWidth mTrig + ρθ := by
  sorry

theorem q411_box_ibp_sound {h1 h2 : ℕ} (net : Q411Net h1 h2) (box : InputBox3)
    (sQ cQ wQ : Int)
    (hs : box.sLo ≤ sQ ∧ sQ ≤ box.sHi)
    (hc : box.cLo ≤ cQ ∧ cQ ≤ box.cHi)
    (hw : box.wLo ≤ wQ ∧ wQ ≤ box.wHi) :
    q411BoxIbpAllowed net box (evalQ411Net net sQ cQ wQ) = true := by
  sorry

theorem q411_mirror_strict_allowed_sound {p1 p2 : ℕ} (net : Q411Net (2 * p1) (2 * p2))
    (box : InputBox3) (sQ cQ wQ : Int)
    (hMir : IsMirrorPairedNet net)
    (hs : (mirrorBox box).sLo ≤ sQ ∧ sQ ≤ (mirrorBox box).sHi)
    (hc : (mirrorBox box).cLo ≤ cQ ∧ cQ ≤ (mirrorBox box).cHi)
    (hw : (mirrorBox box).wLo ≤ wQ ∧ wQ ≤ (mirrorBox box).wHi) :
    q411BoxIbpStrictAllowed net box (mirrorFin9 (evalQ411Net net sQ cQ wQ)) = true := by
  sorry

theorem q411_box_ibp_cell_allowed_sound {h1 h2 mTrig nθ nω : ℕ}
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig)
    (allowed : Fin nθ → Fin nω → Fin 9 → Bool)
    (hBox : CellAllowedByBoxIbp net tbl allowed) :
    CellAllowedSound net tbl nθ nω rhoTheta rhoOmega allowed := by
  sorry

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
  sorry

theorem pendulum_c2_chord_sag_bound (f f' : ℝ → ℝ) (a b M : ℝ)
    (hCont : ContinuousOn f (Set.Icc a b))
    (hDeriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hLip : ∀ t ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt f' d t ∧ |d| ≤ M) :
    ∀ t ∈ Set.Icc a b,
      min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f t ∧
      f t ≤ max (f a) (f b) + M * (b - a) ^ 2 / 8 := by
  sorry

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
  sorry

theorem pendulum_stay_from_target_box {h1 h2 mTrig nθ nω : ℕ}
    (hnθ : 0 < nθ) (hnω : 0 < nω)
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig) (cert : CellCert nθ nω)
    (ρθ ρω δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin mTrig) (wQ : ℕ → Int)
    (n : Int)
    (hCert : CellCertValid cert)
    (hAllowed : CellAllowedSound net tbl nθ nω ρθ ρω cert.allowed)
    (hOde : PendulumZOHSolution θ ω δ u)
    (hδ : δ ≤ toRealQ30 cert.deltaQ30)
    (hCtrl : ∀ k : ℕ,
      SensorConsistent mTrig ρθ ρω
        (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
      u k = evalQ411Net net (tbl.sinTab (m k)) (tbl.cosTab (m k)) (wQ k))
    (hInit : |θ 0 - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧ |ω 0| ≤ targetRadius) :
    ∀ t : ℝ, 0 ≤ t →
      |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius := by
  sorry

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
  sorry

theorem pendulum_q30_box_ibp_cert_soundness {h1 h2 mTrig nθ nω : ℕ}
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig) (cert : CellCert nθ nω)
    (δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin mTrig) (wQ : ℕ → Int)
    (i₀ : Fin nθ) (j₀ : Fin nω)
    (hCert : CellCertValid cert)
    (hBox : CellAllowedByBoxIbp net tbl cert.allowed)
    (hOde : PendulumZOHSolution θ ω δ u)
    (hδ : δ ≤ toRealQ30 cert.deltaQ30)
    (hCtrl : ∀ k : ℕ,
      SensorConsistent mTrig rhoTheta rhoOmega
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
  sorry

theorem pendulum_cell_cert_from_start_box {h1 h2 mTrig nθ nω : ℕ}
    (hnθ : 0 < nθ) (hnω : 0 < nω)
    (net : Q411Net h1 h2) (tbl : TrigTable mTrig) (cert : CellCert nθ nω)
    (entryTol ρθ ρω δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin mTrig) (wQ : ℕ → Int)
    (hCert : CellCertValid cert)
    (hAllowed : CellAllowedSound net tbl nθ nω ρθ ρω cert.allowed)
    (hStartGood : ∀ (i : Fin nθ) (j : Fin nω), isStartCell nθ nω i j = true →
      cert.good i j = true)
    (hTrig : TrigTableValid tbl entryTol)
    (hOde : PendulumZOHSolution θ ω δ u)
    (hδ : δ ≤ toRealQ30 cert.deltaQ30)
    (hCtrl : ∀ k : ℕ,
      SensorConsistent mTrig ρθ ρω
        (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
      u k = evalQ411Net net (tbl.sinTab (m k)) (tbl.cosTab (m k)) (wQ k))
    (hStart : (∃ n₀ : Int, |θ 0 - (2 * (n₀ : ℝ) + 1) * Real.pi| ≤ startRadius) ∧
      |ω 0| ≤ startRadius) :
    (∃ k : ℕ, k ≤ cert.maxRank ∧
      ∃ n : Int,
        |θ ((k : ℝ) * decisionPeriod) - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
        |ω ((k : ℝ) * decisionPeriod)| ≤ targetRadius ∧
        ∀ t : ℝ, (k : ℝ) * decisionPeriod ≤ t →
          |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius) ∧
    (∀ k : ℕ,
      |toRealQ411 (tbl.sinTab (m k)) - Real.sin (θ ((k : ℝ) * decisionPeriod))| ≤
        entryTol + trigBinHalfWidth mTrig + ρθ ∧
      |toRealQ411 (tbl.cosTab (m k)) - Real.cos (θ ((k : ℝ) * decisionPeriod))| ≤
        entryTol + trigBinHalfWidth mTrig + ρθ) := by
  sorry

theorem pendulum_upright_equilibrium_witness :
    PendulumZOHSolution (fun _ => 0) (fun _ => 0) 0 (fun _ => ⟨4, by omega⟩) ∧
    (|(0 : ℝ)| ≤ targetRadius ∧ |(0 : ℝ)| ≤ stayRadius) := by
  sorry

theorem pendulum_switching_zoh_witness :
    ∃ θ ω : ℝ → ℝ,
      PendulumZOHSolution θ ω (1 / 200)
        (fun k => if k % 2 = 0 then ⟨5, by omega⟩ else ⟨3, by omega⟩) ∧
      θ (1 / 10) = -(1 / 2000) ∧
      ω 0 = -(1 / 100) ∧
      (∀ t : ℝ, 0 ≤ t → |θ t| ≤ targetRadius ∧ |ω t| ≤ targetRadius) := by
  sorry

theorem pendulum_uncontrolled_upright_leaves_stay (θ ω : ℝ → ℝ)
    (hOde : PendulumZOHSolution θ ω 0 (fun _ => ⟨4, by omega⟩))
    (hInitθ : θ 0 = 1 / 10) (hInitω : ω 0 = 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 3, ∀ n : Int, stayRadius < |θ t - 2 * Real.pi * (n : ℝ)| := by
  sorry

theorem pendulum_self_loop_rejected {nθ nω : ℕ} (cert : CellCert nθ nω)
    (i : Fin nθ) (j : Fin nω) (k : Fin 9)
    (hGood : cert.good i j = true)
    (hNotTarget : isTargetCell nθ nω i j = false)
    (hAllowed : cert.allowed i j k = true)
    (hLoop : InFlowEndCells nθ nω (q30FlowStep nθ nω cert.deltaQ30 i j k) i j) :
    ¬ CellCertValid cert := by
  sorry

theorem pendulum_passive_hanging_never_reaches_target :
    PendulumZOHSolution (fun _ => Real.pi) (fun _ => 0) 0 (fun _ => ⟨4, by omega⟩) ∧
    (∀ n : Int, targetRadius < |Real.pi - 2 * Real.pi * (n : ℝ)|) := by
  sorry

theorem pendulum_discrete_hit_without_intersample_excursion :
    let θ : ℝ → ℝ := fun t => 2998 / 10000 + (209 / 20000) * t - (209 / 4000) * t ^ 2
    let ω : ℝ → ℝ := fun t => 209 / 20000 - (209 / 2000) * t
    PendulumIntervalODE θ ω 0 decisionPeriod (torqueReal ⟨0, by omega⟩) (1 / 200) ∧
    (|θ 0| ≤ stayRadius ∧ |ω 0| ≤ stayRadius) ∧
    (|θ decisionPeriod| ≤ stayRadius ∧ |ω decisionPeriod| ≤ stayRadius) ∧
    (∀ n : Int, stayRadius < |θ (decisionPeriod / 2) - 2 * Real.pi * (n : ℝ)|) := by
  sorry

end PhysProof.NeuralControl
