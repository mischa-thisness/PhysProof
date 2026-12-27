import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Wave 3 unstable 12D/16D/20D Q4.11 CROWN-BaB KernelReplay — Pure CIC_0 CROWN checks for three toy rings of coupled unstable cells (quad, maglev and orbital are only labels), on 21 of the 249 boxes that tile a 2D slice. -/

namespace PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert

open PhysProof.ZeroAxiomKit

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def qScale : Int := 1048576
def qScaleNat : Nat := 1048576
def qWeightStep : Int := 512
def qWeightStepNat : Nat := 512
def q2 : Int := qScale * qScale
def q3 : Int := q2 * qScale
def q4 : Int := q2 * q2
def q6 : Int := q3 * q3
def q2Nat : Nat := qScaleNat * qScaleNat
def q3Nat : Nat := q2Nat * qScaleNat
def q4Nat : Nat := q2Nat * q2Nat
def q6Nat : Nat := q3Nat * q3Nat
def dtQ20 : Int := 41943
def uClipQ20 : Int := 4718592
def sliceLoQ20 : Int := (-996147 : Int)
def sliceHiQ20 : Int := 996147

def intLe (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLt (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with | true => t | false => f

def intMax (a b : Int) : Int := bcond (intLe a b) b a
def intMin (a b : Int) : Int := bcond (intLe a b) a b

def iabs (x : Int) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

def edivFloorNat (a : Int) (s : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n / s)
  | Int.negSucc n => Int.negSucc (n / s)

def edivCeilNat (a : Int) (s : Nat) : Int :=
  edivFloorNat (a + Int.ofNat s - 1) s

def emodZeroNat (a : Int) (s : Nat) : Bool :=
  match a with
  | Int.ofNat n => Nat.beq (n % s) 0
  | Int.negSucc n => Nat.beq ((n + 1) % s) 0

def isQ411 (w : Int) : Bool :=
  emodZeroNat w qWeightStepNat && intLe (-32768 * qWeightStep) w && intLe w (32767 * qWeightStep)

def listMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: listMap f xs

def listAppend {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: listAppend xs ys

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => match p x with | true => listAll p xs | false => false

def listLen {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => listLen xs + 1

def listGetI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: tl, n + 1 => listGetI tl n

def listGetRow : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: tl, n + 1 => listGetRow tl n

def zipWith2 {α β γ : Type} (f : α → β → γ) : List α → List β → List γ
  | [], _ => []
  | a :: as, bs => match bs with | [] => [] | b :: bs' => f a b :: zipWith2 f as bs'

def zipWith3 {α β γ δ : Type} (f : α → β → γ → δ) : List α → List β → List γ → List δ
  | [], _, _ => []
  | a :: as, bs, cs =>
    match bs with
    | [] => []
    | b :: bs' =>
      match cs with
      | [] => []
      | c :: cs' => f a b c :: zipWith3 f as bs' cs'

def sumIAcc : List Int → Int → Int
  | [], acc => acc
  | x :: xs, acc => sumIAcc xs (acc + x)

def sumI (xs : List Int) : Int := sumIAcc xs 0

def dotIAcc : List Int → List Int → Int → Int
  | [], _, acc => acc
  | a :: as, bs, acc => match bs with | [] => acc | b :: bs' => dotIAcc as bs' (acc + a * b)

def dotI (a b : List Int) : Int := dotIAcc a b 0

def dotAbsIAcc : List Int → List Int → Int → Int
  | [], _, acc => acc
  | a :: as, bs, acc => match bs with | [] => acc | b :: bs' => dotAbsIAcc as bs' (acc + iabs a * b)

def dotAbsI (a b : List Int) : Int := dotAbsIAcc a b 0

def addVec (a b : List Int) : List Int := zipWith2 (fun x y => x + y) a b
def scaleAddVec (fac : Int) (src dst : List Int) : List Int :=
  match intEq fac 0 with | true => dst | false => zipWith2 (fun s d => d + fac * s) src dst

def zerosI : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zerosI n

structure MlpSpec where
  inDim : Nat
  hidDim : Nat
  outDim : Nat
  w1 : List (List Int)
  b1 : List Int
  w2 : List (List Int)
  b2 : List Int

structure PlantSpec where
  dim : Nat
  actDim : Nat
  isCube : Bool
  kQ : Int
  kNl : Int
  omegaNl : Int
  kV : Int
  kCpl : Int
  cplShift : Nat
  bU : Int
  pQQ : Int
  pQV : Int
  pVV : Int
  rSafeSq : Int
  vBallMax : Int
  rho : Int
  gammaCbf : Int
  etaClf : Int
  etaCbf : Int
  transRad : Int
  ctrl : MlpSpec
  clfRes : MlpSpec
  cbfRes : MlpSpec

structure LeafBox where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  kind : Nat

def allQ411List (xs : List Int) : Bool := listAll isQ411 xs
def allQ411Mat (m : List (List Int)) : Bool := listAll allQ411List m

def checkMlpValid (m : MlpSpec) (nonnegW2 zeroBias : Bool) : Bool :=
  Nat.beq (listLen m.w1) m.hidDim && Nat.beq (listLen m.b1) m.hidDim &&
  Nat.beq (listLen m.w2) m.outDim && Nat.beq (listLen m.b2) m.outDim &&
  listAll (fun r => Nat.beq (listLen r) m.inDim) m.w1 &&
  listAll (fun r => Nat.beq (listLen r) m.hidDim) m.w2 &&
  allQ411Mat m.w1 && allQ411List m.b1 && allQ411Mat m.w2 && allQ411List m.b2 &&
  bcond nonnegW2 (listAll (fun r => listAll (fun v => intLe 0 v) r) m.w2) true &&
  bcond zeroBias (listAll (fun v => intEq v 0) m.b1 && listAll (fun v => intEq v 0) m.b2) true

def checkPlantValid (sp : PlantSpec) : Bool :=
  Nat.beq sp.dim (2 * sp.actDim) &&
  isQ411 sp.pQQ && isQ411 sp.pQV && isQ411 sp.pVV &&
  intLt 0 sp.pQQ && intLt 0 sp.pVV && intLt 0 (sp.pQQ * sp.pVV - sp.pQV * sp.pQV) &&
  intLt 0 sp.rho && intLt sp.rho qScale &&
  intLt 0 sp.gammaCbf && intLe sp.gammaCbf qScale &&
  intLt 0 sp.etaClf && intLt 0 sp.etaCbf &&
  checkMlpValid sp.ctrl false false &&
  checkMlpValid sp.clfRes true true &&
  checkMlpValid sp.cbfRes false false

def boxLoHiGo (actDim : Nat) (transRad : Int) (lf : LeafBox) : Nat → Nat → List Int × List Int
  | 0, _ => ([], [])
  | n + 1, i =>
    let (ls, hs) := boxLoHiGo actDim transRad lf n (i + 1)
    let (l, h) :=
      bcond (Nat.beq i 0) (lf.x0, lf.x1)
        (bcond (Nat.beq i actDim) (lf.y0, lf.y1) (-transRad, transRad))
    (l :: ls, h :: hs)

def boxLoHi (dim actDim : Nat) (transRad : Int) (lf : LeafBox) : List Int × List Int :=
  boxLoHiGo actDim transRad lf dim 0

def layer1PreGo : List Int → List Int → List Int → Int → Int → Int × Int
  | [], _, _, nl, nu => (edivFloorNat nl qScaleNat, edivCeilNat nu qScaleNat)
  | w :: rw, ls, hs, nl, nu =>
    match ls with
    | [] => (edivFloorNat nl qScaleNat, edivCeilNat nu qScaleNat)
    | l :: rl =>
      match hs with
      | [] => (edivFloorNat nl qScaleNat, edivCeilNat nu qScaleNat)
      | h :: rh =>
        match intLe 0 w with
        | true => layer1PreGo rw rl rh (nl + w * l) (nu + w * h)
        | false => layer1PreGo rw rl rh (nl + w * h) (nu + w * l)

def layer1Pre (row lo hi : List Int) (b : Int) : Int × Int :=
  layer1PreGo row lo hi (b * qScale) (b * qScale)

def reluRelax (l1 u1 : Int) : Int × Int × Int :=
  match intLe 0 l1 with
  | true => (qScale, qScale, 0)
  | false =>
    match intLe u1 0 with
    | true => (0, 0, 0)
    | false =>
      let denom := u1 - l1
      let denomNat := match denom with | Int.ofNat n => n | Int.negSucc _ => 1
      let lu := edivFloorNat (u1 * qScale) denomNat
      let ou1 := edivCeilNat (-lu * l1) qScaleNat
      let ou2 := edivCeilNat (u1 * (qScale - lu)) qScaleNat
      let ou := intMax ou1 ou2
      (lu, lu, ou)

def crownAccum : List Int → List (List Int) → List Int → List (Int × Int × Int) → List Int → List Int → Int → Int → List Int × List Int × Int × Int
  | [], _, _, _, aL, aU, cL, cU => (aL, aU, cL, cU)
  | w2 :: wt, w1s, b1s, rs, aL, aU, cL, cU =>
    match w1s with
    | [] => (aL, aU, cL, cU)
    | w1r :: w1t =>
      match b1s with
      | [] => (aL, aU, cL, cU)
      | b1j :: b1t =>
        match rs with
        | [] => (aL, aU, cL, cU)
        | (llj, luj, ouj) :: rt =>
          match intEq w2 0 with
          | true => crownAccum wt w1t b1t rt aL aU cL cU
          | false =>
            match intLt 0 w2 with
            | true =>
              crownAccum wt w1t b1t rt (scaleAddVec (w2 * llj) w1r aL) (scaleAddVec (w2 * luj) w1r aU)
                (cL + w2 * (llj * qScale * b1j)) (cU + w2 * (luj * qScale * b1j + q2 * ouj))
            | false =>
              crownAccum wt w1t b1t rt (scaleAddVec (w2 * luj) w1r aL) (scaleAddVec (w2 * llj) w1r aU)
                (cL + w2 * (luj * qScale * b1j + q2 * ouj)) (cU + w2 * (llj * qScale * b1j))

def crownEvalOut (m : MlpSpec) (lo hi xc rad : List Int) (rels : List (Int × Int × Int)) : List (List Int) → List Int → List Int × List (List Int) × List Int × List Int × List Int
  | [], _ => ([], [], [], [], [])
  | w2Row :: w2Tl, b2s =>
    match b2s with
    | [] => ([], [], [], [], [])
    | b2k :: b2Tl =>
      let z := zerosI m.inDim
      let (aL, aU, cL, cU) := crownAccum w2Row m.w1 m.b1 rels z z (b2k * q3) (b2k * q3)
      let loNum := cL + sumI (zipWith3 (fun al l h => bcond (intLe 0 al) (al * l) (al * h)) aL lo hi)
      let hiNum := cU + sumI (zipWith3 (fun au l h => bcond (intLe 0 au) (au * h) (au * l)) aU lo hi)
      let uLo := edivFloorNat loNum q3Nat
      let uHi := edivCeilNat hiNum q3Nat
      let u0 := cU + dotI aU xc
      let l0 := cL + dotI aL xc
      let uc := edivFloorNat (u0 + l0) (2 * q3Nat)
      let aMid := zipWith2 (fun au al => edivFloorNat (au + al) (2 * q2Nat)) aU aL
      let errU := iabs (u0 - uc * q3) + sumI (zipWith3 (fun au am r => iabs (au - am * q2) * r) aU aMid rad)
      let errL := iabs (uc * q3 - l0) + sumI (zipWith3 (fun al am r => iabs (am * q2 - al) * r) aL aMid rad)
      let ek := edivCeilNat (intMax errU errL) q3Nat + 1
      let (ucs, aus, eus, ulos, uhis) := crownEvalOut m lo hi xc rad rels w2Tl b2Tl
      (uc :: ucs, aMid :: aus, ek :: eus, uLo :: ulos, uHi :: uhis)

def crownMlp (m : MlpSpec) (lo hi : List Int) : List Int × List (List Int) × List Int × List Int × List Int :=
  let xc := zipWith2 (fun l h => edivFloorNat (l + h) 2) lo hi
  let rad := zipWith3 (fun c l h => intMax (c - l) (h - c)) xc lo hi
  let rels := zipWith2 (fun row b => let (l1, u1) := layer1Pre row lo hi b; reluRelax l1 u1) m.w1 m.b1
  crownEvalOut m lo hi xc rad rels m.w2 m.b2

def ibpMlp (m : MlpSpec) (lo hi : List Int) : List Int × List Int :=
  let hs := zipWith2 (fun row b => let (l1, u1) := layer1Pre row lo hi b; (intMax 0 l1, intMax 0 u1)) m.w1 m.b1
  let hLo := listMap Prod.fst hs
  let hHi := listMap Prod.snd hs
  let outs := zipWith2 (fun row b => layer1Pre row hLo hHi b) m.w2 m.b2
  (listMap Prod.fst outs, listMap Prod.snd outs)

def nlCoordEnc (isCube : Bool) (omega c r : Int) : Int × Int × Int :=
  match isCube with
  | true =>
    let f0 := edivFloorNat (c * c * c) q2Nat
    let sl := edivFloorNat (3 * c * c) qScaleNat
    let ac := iabs c
    let rem := edivCeilNat (3 * ac * r * r + r * r * r) q2Nat
    (f0, sl, rem + 2 + edivCeilNat r qScaleNat)
  | false =>
    let tc := edivFloorNat (omega * c) qScaleNat
    let rt := edivCeilNat (omega * r) qScaleNat + 1
    let atc := iabs tc
    let tc2 := tc * tc
    let tc3 := tc2 * tc
    let tc4 := tc2 * tc2
    let tc5 := tc4 * tc
    let sinC := tc - edivFloorNat tc3 (6 * q2Nat) + edivFloorNat tc5 (120 * q4Nat)
    let cosC := qScale - edivFloorNat tc2 (2 * qScaleNat) + edivFloorNat tc4 (24 * q3Nat)
    let sl := edivFloorNat (omega * cosC) qScaleNat
    let atc3 := atc * atc * atc
    let atc6 := atc3 * atc3
    let atc7 := atc6 * atc
    let eSin := edivCeilNat atc7 (5040 * q6Nat) + 2
    let eCos := edivCeilNat (atc6 * rt) (720 * q6Nat) + edivCeilNat (2 * rt) qScaleNat
    let eLag := edivCeilNat (rt * rt) (2 * qScaleNat) + 1
    (sinC, sl, eSin + eCos + eLag + 2 + edivCeilNat r qScaleNat)

def clampCtrl (uc : Int) (au : List Int) (eu ulo uhi : Int) (dim : Nat) : Int × List Int × Int :=
  match intLe uhi uClipQ20 && intLe (-uClipQ20) ulo with
  | true => (uc, au, eu)
  | false =>
    let clLo := intMax (-uClipQ20) (intMin uClipQ20 ulo)
    let clHi := intMax (-uClipQ20) (intMin uClipQ20 uhi)
    let mid := edivFloorNat (clLo + clHi) 2
    (mid, zerosI dim, intMax (mid - clLo) (clHi - mid) + 1)

def clampCtrlList (dim : Nat) : List Int → List (List Int) → List Int → List Int → List Int → List Int × List (List Int) × List Int
  | [], _, _, _, _ => ([], [], [])
  | x :: xt, b, c, d, e =>
    match b with
    | [] => ([], [], [])
    | y :: yt =>
      match c with
      | [] => ([], [], [])
      | z :: zt =>
        match d with
        | [] => ([], [], [])
        | u :: ut =>
          match e with
          | [] => ([], [], [])
          | v :: vt =>
            let (x', y', z') := clampCtrl x y z u v dim
            let (rx, ry, rz) := clampCtrlList dim xt yt zt ut vt
            (x' :: rx, y' :: ry, z' :: rz)

def mkQRow (k actDim : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | r + 1, i => bcond (Nat.beq i k) qScale (bcond (Nat.beq i (actDim + k)) dtQ20 0) :: mkQRow k actDim r (i + 1)

def buildQRows (sp : PlantSpec) (xc : List Int) : Nat → Nat → List Int × List (List Int) × List Int
  | 0, _ => ([], [], [])
  | n + 1, k =>
    let ck := listGetI xc k + edivFloorNat (dtQ20 * listGetI xc (sp.actDim + k)) qScaleNat
    let (cs, js, es) := buildQRows sp xc n (k + 1)
    (ck :: cs, mkQRow k sp.actDim sp.dim 0 :: js, 1 :: es)

def mkVRow (sp : PlantSpec) (k cplIdx : Nat) (nlSl : Int) : Nat → Nat → List Int → List Int
  | 0, _, _ => []
  | r + 1, i, auRem =>
    let aui := match auRem with | x :: _ => x | [] => 0
    let auTl := match auRem with | _ :: tl => tl | [] => []
    let a0 := bcond (Nat.beq i k) (sp.kQ + nlSl) 0
    let a1 := bcond (Nat.beq i (sp.actDim + k)) sp.kV 0
    let a2 := bcond (Nat.beq i cplIdx) sp.kCpl 0
    let a3 := bcond (intEq aui 0) 0 (edivFloorNat (sp.bU * aui) qScaleNat)
    let val := edivFloorNat (dtQ20 * (a0 + a1 + a2 + a3)) qScaleNat + bcond (Nat.beq i (sp.actDim + k)) qScale 0
    val :: mkVRow sp k cplIdx nlSl r (i + 1) auTl

def buildVRows (sp : PlantSpec) (xc rad uC eU : List Int) (aU : List (List Int)) (jRound : Int) : Nat → Nat → List Int × List (List Int) × List Int
  | 0, _ => ([], [], [])
  | n + 1, k =>
    let qk := listGetI xc k
    let vk := listGetI xc (sp.actDim + k)
    let rk := listGetI rad k
    let (f0, fSl, fErr) := nlCoordEnc sp.isCube sp.omegaNl qk rk
    let cplIdx := (k + sp.actDim - sp.cplShift) % sp.actDim
    let uck := listGetI uC k
    let euk := listGetI eU k
    let auk := listGetRow aU k
    let accNum := sp.kQ * qk + sp.kNl * f0 + sp.kV * vk + sp.kCpl * listGetI xc cplIdx + sp.bU * uck
    let ck := vk + edivFloorNat (dtQ20 * edivFloorNat accNum qScaleNat) qScaleNat
    let nlSl := edivFloorNat (sp.kNl * fSl) qScaleNat
    let accErr := edivCeilNat (sp.kNl * fErr) qScaleNat + edivCeilNat (sp.bU * euk) qScaleNat + 2 + edivCeilNat rk qScaleNat
    let ek := edivCeilNat (dtQ20 * accErr) qScaleNat + edivCeilNat jRound qScaleNat + 2
    let (cs, js, es) := buildVRows sp xc rad uC eU aU jRound n (k + 1)
    (ck :: cs, mkVRow sp k cplIdx nlSl sp.dim 0 auk :: js, ek :: es)

def closedLoopStep (sp : PlantSpec) (lo hi : List Int) (useIbp : Bool) : List Int × List (List Int) × List Int :=
  let xc := zipWith2 (fun l h => edivFloorNat (l + h) 2) lo hi
  let rad := zipWith3 (fun c l h => intMax (c - l) (h - c)) xc lo hi
  let (uC, aU, eU) :=
    match useIbp with
    | true =>
      let (ulos, uhis) := ibpMlp sp.ctrl lo hi
      let trips := zipWith2 (fun ul uh =>
        let clLo := intMax (-uClipQ20) (intMin uClipQ20 ul)
        let clHi := intMax (-uClipQ20) (intMin uClipQ20 uh)
        let mid := edivFloorNat (clLo + clHi) 2
        (mid, zerosI sp.dim, intMax (mid - clLo) (clHi - mid) + 1)) ulos uhis
      (listMap (fun t => t.1) trips, listMap (fun t => t.2.1) trips, listMap (fun t => t.2.2) trips)
    | false =>
      let (ucs0, aus0, eus0, ulos0, uhis0) := crownMlp sp.ctrl lo hi
      clampCtrlList sp.dim ucs0 aus0 eus0 ulos0 uhis0
  let jRound := 2 * sumI rad
  let (cQ, jQ, eQ) := buildQRows sp xc sp.actDim 0
  let (cV, jV, eV) := buildVRows sp xc rad uC eU aU jRound sp.actDim 0
  (listAppend cQ cV, listAppend jQ jV, listAppend eQ eV)

def quadBoxBoundsGo (sp : PlantSpec) (lo hi : List Int) (det : Int) (pVVNat pQQNat : Nat) : Nat → Nat → Int → Int → Int × Int
  | 0, _, loS, hiS => (edivFloorNat loS q2Nat, edivCeilNat hiS q2Nat)
  | n + 1, k, loS, hiS =>
    let ql := listGetI lo k
    let qh := listGetI hi k
    let vl := listGetI lo (sp.actDim + k)
    let vh := listGetI hi (sp.actDim + k)
    let v1 := sp.pQQ * ql * ql + 2 * sp.pQV * ql * vl + sp.pVV * vl * vl
    let v2 := sp.pQQ * ql * ql + 2 * sp.pQV * ql * vh + sp.pVV * vh * vh
    let v3 := sp.pQQ * qh * qh + 2 * sp.pQV * qh * vl + sp.pVV * vl * vl
    let v4 := sp.pQQ * qh * qh + 2 * sp.pQV * qh * vh + sp.pVV * vh * vh
    let mx := intMax (intMax v1 v2) (intMax v3 v4)
    let mn := intMin (intMin v1 v2) (intMin v3 v4)
    let qm := bcond (intLt 0 ql) ql (bcond (intLt qh 0) (-qh) 0)
    let vm := bcond (intLt 0 vl) vl (bcond (intLt vh 0) (-vh) 0)
    let lbQ := edivFloorNat (det * qm * qm) pVVNat
    let lbV := edivFloorNat (det * vm * vm) pQQNat
    let cLo0 := intMax 0 (intMax lbQ lbV)
    let sameSign := intLe 0 sp.pQV && ((intLe 0 ql && intLe 0 vl) || (intLe qh 0 && intLe vh 0))
    let cLo := bcond sameSign (intMax cLo0 mn) cLo0
    quadBoxBoundsGo sp lo hi det pVVNat pQQNat n (k + 1) (loS + cLo) (hiS + mx)

def quadBoxBounds (sp : PlantSpec) (lo hi : List Int) : Int × Int :=
  let det := sp.pQQ * sp.pVV - sp.pQV * sp.pQV
  let pVVNat := match sp.pVV with | Int.ofNat n => n | Int.negSucc _ => 1
  let pQQNat := match sp.pQQ with | Int.ofNat n => n | Int.negSucc _ => 1
  quadBoxBoundsGo sp lo hi det pVVNat pQQNat sp.actDim 0 0 0

def mulPGoQ (sp : PlantSpec) (vec : List Int) : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, k => (sp.pQQ * listGetI vec k + sp.pQV * listGetI vec (sp.actDim + k)) :: mulPGoQ sp vec n (k + 1)

def mulPGoV (sp : PlantSpec) (vec : List Int) : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, k => (sp.pQV * listGetI vec k + sp.pVV * listGetI vec (sp.actDim + k)) :: mulPGoV sp vec n (k + 1)

def mulP (sp : PlantSpec) (vec : List Int) : List Int :=
  listAppend (mulPGoQ sp vec sp.actDim 0) (mulPGoV sp vec sp.actDim 0)

def transposeMatGo (m : List (List Int)) : Nat → Nat → List (List Int)
  | 0, _ => []
  | n + 1, c => listMap (fun r => listGetI r c) m :: transposeMatGo m n (c + 1)

def transposeMat (m : List (List Int)) (cols : Nat) : List (List Int) :=
  transposeMatGo m cols 0

def corrLinLoop (pcNext : List Int) (rhoVal : Int) : List (List Int) → List Int → List Int → Int → Int → Int × Int
  | [], _, _, lv, ld => (lv, ld)
  | col :: ct, pxcs, rads, lv, ld =>
    match pxcs with
    | [] => (lv, ld)
    | pxi :: pt =>
      match rads with
      | [] => (lv, ld)
      | ri :: rt =>
        let cpj := dotI pcNext col
        corrLinLoop pcNext rhoVal ct pt rt (lv + iabs (2 * cpj) * ri) (ld + iabs (2 * (cpj - rhoVal * pxi)) * ri)

def corrPEntry (sp : PlantSpec) (i j : Nat) : Int :=
  bcond (Nat.beq i j) (bcond (Nat.blt i sp.actDim) sp.pQQ sp.pVV)
    (bcond ((Nat.blt i sp.actDim && Nat.beq j (i + sp.actDim)) || (Nat.blt j sp.actDim && Nat.beq i (j + sp.actDim))) sp.pQV 0)

def corrQInner (sp : PlantSpec) (rhoVal : Int) (i : Nat) (pji : List Int) (ri : Int) : List (List Int) → List Int → Nat → Int → Int → Int × Int
  | [], _, _, av, ad => (av, ad)
  | colj :: ct, radsJ, j, av, ad =>
    match radsJ with
    | [] => (av, ad)
    | rj :: rjt =>
      match intEq rj 0 with
      | true => corrQInner sp rhoVal i pji ri ct rjt (j + 1) av ad
      | false =>
        let qvn := dotI pji colj
        let qdf := qvn - rhoVal * qScale * corrPEntry sp i j
        match Nat.beq i j with
        | true => corrQInner sp rhoVal i pji ri ct rjt (j + 1) (av + bcond (intLt 0 qvn) (qvn * ri * ri) 0) (ad + bcond (intLt 0 qdf) (qdf * ri * ri) 0)
        | false => corrQInner sp rhoVal i pji ri ct rjt (j + 1) (av + iabs qvn * ri * rj) (ad + iabs qdf * ri * rj)

def corrQOuter (sp : PlantSpec) (rhoVal : Int) (jCols : List (List Int)) (rad : List Int) : List (List Int) → List Int → Nat → Int → Int → Int × Int
  | [], _, _, qv, qd => (qv, qd)
  | pji :: pjt, radsI, i, qv, qd =>
    match radsI with
    | [] => (qv, qd)
    | ri :: rit =>
      match intEq ri 0 with
      | true => corrQOuter sp rhoVal jCols rad pjt rit (i + 1) qv qd
      | false =>
        let (qv', qd') := corrQInner sp rhoVal i pji ri jCols rad 0 qv qd
        corrQOuter sp rhoVal jCols rad pjt rit (i + 1) qv' qd'

def corrErrLoop (actDim : Nat) (apq apqv apv : Int) (maxXlin eNext : List Int) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let mxq := listGetI maxXlin k
    let mxv := listGetI maxXlin (actDim + k)
    let eq := listGetI eNext k
    let ev := listGetI eNext (actDim + k)
    let tk := 2 * (apq * mxq * eq + apqv * (mxq * ev + mxv * eq) + apv * mxv * ev) + (apq * eq * eq + 2 * apqv * eq * ev + apv * ev * ev)
    corrErrLoop actDim apq apqv apv maxXlin eNext n (k + 1) (acc + qScale * tk)

def corrQuadDiffUpper (sp : PlantSpec) (xc rad cNext : List Int) (jMat : List (List Int)) (eNext : List Int) (rhoVal : Int) : Int × Int :=
  let pcNext := mulP sp cNext
  let pxc := mulP sp xc
  let cTermVn := qScale * dotI cNext pcNext
  let cTermDf := cTermVn - rhoVal * dotI xc pxc
  let jCols := transposeMat jMat sp.dim
  let (linVn, linDf) := corrLinLoop pcNext rhoVal jCols pxc rad 0 0
  let pjCols := listMap (mulP sp) jCols
  let (qVn5, qDf5) := corrQOuter sp rhoVal jCols rad pjCols rad 0 0 0
  let maxXlin := zipWith2 (fun cm row => iabs cm + edivCeilNat (dotAbsI row rad) qScaleNat) cNext jMat
  let errQ4 := corrErrLoop sp.actDim (iabs sp.pQQ) (iabs sp.pQV) (iabs sp.pVV) maxXlin eNext sp.actDim 0 0
  let vnUb := edivCeilNat (cTermVn + linVn + errQ4) q3Nat + edivCeilNat qVn5 q4Nat
  let dvUb := edivCeilNat (cTermDf + linDf + errQ4) q3Nat + edivCeilNat qDf5 q4Nat
  (dvUb, vnUb)

def checkLeaf (sp : PlantSpec) (lf : LeafBox) (useIbp : Bool) : Bool :=
  let (lo, hi) := boxLoHi sp.dim sp.actDim sp.transRad lf
  let xc := zipWith2 (fun l h => edivFloorNat (l + h) 2) lo hi
  let rad := zipWith3 (fun c l h => intMax (c - l) (h - c)) xc lo hi
  let (vLo, vHi) := quadBoxBounds sp lo hi
  let (_, _, _, cbfLoL, cbfHiL) := crownMlp sp.cbfRes lo hi
  let cbfLo := listGetI cbfLoL 0
  let cbfHi := listGetI cbfHiL 0
  let hLo := sp.rSafeSq - vHi + cbfLo
  let hHi := sp.rSafeSq - vLo + cbfHi
  match Nat.beq lf.kind 2 with
  | true => intLe hHi (-sp.etaCbf)
  | false =>
    let (cNext, jMat, eNext) := closedLoopStep sp lo hi useIbp
    let nextLo := zipWith3 (fun cm row em => cm - (edivCeilNat (dotAbsI row rad) qScaleNat + em)) cNext jMat eNext
    let nextHi := zipWith3 (fun cm row em => cm + (edivCeilNat (dotAbsI row rad) qScaleNat + em)) cNext jMat eNext
    let (_, _, _, clfXLoL, _) := crownMlp sp.clfRes lo hi
    let (_, _, _, _, clfNHiL) := crownMlp sp.clfRes nextLo nextHi
    let clfDiff := listGetI clfNHiL 0 - edivFloorNat (sp.rho * listGetI clfXLoL 0) qScaleNat
    let (_, _, _, cbfNLoL, _) := crownMlp sp.cbfRes nextLo nextHi
    let oneMinusG := qScale - sp.gammaCbf
    let (dvQ, vnQ) := corrQuadDiffUpper sp xc rad cNext jMat eNext sp.rho
    let dvTot := dvQ + clfDiff
    let (dvCbfQ, _) := corrQuadDiffUpper sp xc rad cNext jMat eNext oneMinusG
    let cbfResLb := listGetI cbfNLoL 0 - edivCeilNat (oneMinusG * cbfHi) qScaleNat
    let dhLb := edivFloorNat (sp.gammaCbf * sp.rSafeSq) qScaleNat - dvCbfQ + cbfResLb
    match Nat.beq lf.kind 0 with
    | true => intLe vHi sp.vBallMax && intLe (vnQ + listGetI clfNHiL 0) sp.vBallMax && intLe sp.etaCbf hLo
    | false => intLe dvTot (-sp.etaClf) && intLe sp.etaCbf dhLb

def checkLeafInRoot (lf : LeafBox) : Bool :=
  intLe sliceLoQ20 lf.x0 && intLt lf.x0 lf.x1 && intLe lf.x1 sliceHiQ20 &&
  intLe sliceLoQ20 lf.y0 && intLt lf.y0 lf.y1 && intLe lf.y1 sliceHiQ20

def leavesDisjoint (a b : LeafBox) : Bool :=
  intLe a.x1 b.x0 || intLe b.x1 a.x0 || intLe a.y1 b.y0 || intLe b.y1 a.y0

def allDisjointWith (a : LeafBox) : List LeafBox → Bool
  | [] => true
  | b :: bs => match leavesDisjoint a b with | true => allDisjointWith a bs | false => false

def allPairwiseDisjoint : List LeafBox → Bool
  | [] => true
  | a :: rest => match allDisjointWith a rest with | true => allPairwiseDisjoint rest | false => false

def sumLeafAreaAcc : List LeafBox → Int → Int
  | [], acc => acc
  | lf :: rest, acc => sumLeafAreaAcc rest (acc + (lf.x1 - lf.x0) * (lf.y1 - lf.y0))

def sumLeafArea (lfs : List LeafBox) : Int := sumLeafAreaAcc lfs 0

def checkPartition (lfs : List LeafBox) : Bool :=
  let rootArea := (sliceHiQ20 - sliceLoQ20) * (sliceHiQ20 - sliceLoQ20)
  listAll checkLeafInRoot lfs && intEq (sumLeafArea lfs) rootArea && allPairwiseDisjoint lfs

def zeroMlp (m : MlpSpec) : MlpSpec :=
  ⟨m.inDim, m.hidDim, m.outDim, listMap (fun r => listMap (fun _ => 0) r) m.w1, listMap (fun _ => 0) m.b1, listMap (fun r => listMap (fun _ => 0) r) m.w2, listMap (fun _ => 0) m.b2⟩

def tamperIdx (delta : Int) : List Int → Nat → List Int
  | [], _ => []
  | x :: xs, 0 => (x + delta) :: xs
  | x :: xs, n + 1 => x :: tamperIdx delta xs n

def tamperHead (delta : Int) (xs : List Int) : List Int := tamperIdx delta xs 0

def tamperRowCol (cIdx : Nat) (delta : Int) : List (List Int) → Nat → List (List Int)
  | [], _ => []
  | r :: rs, 0 => tamperIdx delta r cIdx :: rs
  | r :: rs, n + 1 => r :: tamperRowCol cIdx delta rs n

def quad12Ctrl : MlpSpec where
  inDim := 12
  hidDim := 12
  outDim := 6
  w1 := [[1403904, 0, 0, 0, 0, 0, 722432, 0, 0, 0, 0, 0], [(-1393664 : Int), 0, 0, 0, 0, 0, (-716288 : Int), 0, 0, 0, 0, 0], [0, 1661952, 0, 0, 0, (-69120 : Int), 0, 1038848, 0, 0, 0, (-56832 : Int)], [0, (-1707008 : Int), 0, 0, 0, (-57344 : Int), 0, (-1054208 : Int), 0, 0, 0, (-46080 : Int)], [0, 0, 1682944, 0, 0, (-64512 : Int), 0, 0, 1024512, 0, 0, (-56320 : Int)], [0, 0, (-1668608 : Int), 0, 0, (-65024 : Int), 0, 0, (-1083392 : Int), 0, 0, (-75776 : Int)], [0, 0, 0, 1695744, 0, (-73216 : Int), 0, 0, 0, 1059328, 0, (-61440 : Int)], [0, 0, 0, (-1688064 : Int), 0, (-78848 : Int), 0, 0, 0, (-1033216 : Int), 0, (-66048 : Int)], [0, 0, 0, 0, 1606656, (-95744 : Int), 512, 0, 0, 0, 1005056, (-80896 : Int)], [0, 0, 0, 0, (-1720320 : Int), (-68096 : Int), 0, 0, 0, 0, (-1021952 : Int), (-58368 : Int)], [0, 0, 0, 0, 0, 1701888, 0, 0, 0, 0, 0, 1039872], [0, 0, 0, 0, 0, (-1242112 : Int), (-313344 : Int), 0, 0, 0, 0, (-498688 : Int)]]
  b1 := [319488, 324608, 80896, (-82944 : Int), 81920, 83968, (-83456 : Int), 81920, 79360, (-82944 : Int), (-80384 : Int), 512]
  w2 := [[(-661504 : Int), 673280, 0, 0, (-512 : Int), 0, 0, 0, (-45568 : Int), 0, 0, 0], [0, 0, (-989696 : Int), 1040384, 48128, 60416, 0, 48128, 61952, 0, 0, 0], [0, 0, 0, 0, (-992768 : Int), 993792, 0, 0, 0, 0, 0, 0], [0, 0, (-40960 : Int), 0, (-44032 : Int), (-45568 : Int), (-1006080 : Int), 954880, (-65024 : Int), 0, 0, 0], [0, 0, 45056, 0, 66048, 59904, 0, 54272, (-922112 : Int), 1022464, 0, 0], [0, 0, 120832, 129536, 106496, 105472, 130048, 140288, 143360, 201216, (-1012224 : Int), 300544]]
  b2 := [(-3072 : Int), 58368, (-2048 : Int), (-58368 : Int), 51200, (-45056 : Int)]

def quad12ClfRes : MlpSpec where
  inDim := 12
  hidDim := 4
  outDim := 1
  w1 := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  b1 := [0, 0, 0, 0]
  w2 := [[0, 0, 0, 0]]
  b2 := [0]

def quad12CbfRes : MlpSpec where
  inDim := 12
  hidDim := 4
  outDim := 1
  w1 := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, (-512 : Int), 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  b1 := [(-7680 : Int), 431616, (-9728 : Int), (-13824 : Int)]
  w2 := [[0, 13312, 0, 0]]
  b2 := [8192]

def quad12Spec : PlantSpec where
  dim := 12
  actDim := 6
  isCube := false
  kQ := 1730150
  kNl := 367002
  omegaNl := 1887437
  kV := 188744
  kCpl := 230687
  cplShift := 1
  bU := 5452595
  pQQ := 1048576
  pQV := 262144
  pVV := 262144
  rSafeSq := 713216
  vBallMax := 78848
  rho := 1032192
  gammaCbf := 131072
  etaClf := 526
  etaCbf := 13199
  transRad := 15729
  ctrl := quad12Ctrl
  clfRes := quad12ClfRes
  cbfRes := quad12CbfRes

def quad12Leaves : List LeafBox := [
  ⟨(-996147 : Int), (-747111 : Int), (-996147 : Int), (-747111 : Int), 2⟩, ⟨(-996147 : Int), (-747111 : Int), (-747111 : Int), (-498074 : Int), 2⟩, ⟨(-996147 : Int), (-747111 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-996147 : Int), (-747111 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-996147 : Int), (-747111 : Int), 0, 249036, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 249036, 498073, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 498073, 747110, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 747110, 996147, 1⟩,
  ⟨(-747111 : Int), (-498074 : Int), (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-747111 : Int), (-498074 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-747111 : Int), (-498074 : Int), 0, 249036, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 249036, 498073, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 498073, 747110, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 747110, 996147, 1⟩,
  ⟨(-498074 : Int), (-249037 : Int), (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-747111 : Int), (-498074 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-498074 : Int), (-249037 : Int), 498073, 747110, 1⟩, ⟨(-498074 : Int), (-249037 : Int), 747110, 996147, 1⟩, ⟨(-249037 : Int), 0, (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-249037 : Int), 0, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨(-249037 : Int), 0, 0, 249036, 0⟩, ⟨(-249037 : Int), 0, 249036, 498073, 0⟩, ⟨(-249037 : Int), 0, 747110, 996147, 1⟩, ⟨0, 249036, (-996147 : Int), (-747111 : Int), 1⟩,
  ⟨0, 249036, (-498074 : Int), (-249037 : Int), 0⟩, ⟨0, 249036, (-249037 : Int), 0, 0⟩, ⟨0, 249036, 498073, 747110, 1⟩, ⟨0, 249036, 747110, 996147, 1⟩,
  ⟨249036, 498073, (-996147 : Int), (-747111 : Int), 1⟩, ⟨249036, 498073, (-747111 : Int), (-498074 : Int), 1⟩, ⟨249036, 498073, 0, 249036, 1⟩, ⟨249036, 498073, 249036, 498073, 1⟩,
  ⟨249036, 498073, 498073, 747110, 1⟩, ⟨249036, 498073, 747110, 996147, 1⟩, ⟨498073, 747110, (-996147 : Int), (-747111 : Int), 1⟩, ⟨498073, 747110, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨498073, 747110, (-498074 : Int), (-249037 : Int), 1⟩, ⟨498073, 747110, (-249037 : Int), 0, 1⟩, ⟨498073, 747110, 0, 249036, 1⟩, ⟨498073, 747110, 249036, 498073, 1⟩,
  ⟨498073, 747110, 498073, 747110, 1⟩, ⟨498073, 747110, 747110, 996147, 1⟩, ⟨747110, 996147, (-996147 : Int), (-747111 : Int), 1⟩, ⟨747110, 996147, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨747110, 996147, (-498074 : Int), (-249037 : Int), 1⟩, ⟨747110, 996147, (-249037 : Int), 0, 1⟩, ⟨747110, 996147, 0, 249036, 1⟩, ⟨747110, 996147, 249036, 498073, 1⟩,
  ⟨747110, 996147, 498073, 747110, 2⟩, ⟨747110, 996147, 747110, 996147, 2⟩, ⟨(-498074 : Int), (-373556 : Int), 0, 249036, 1⟩, ⟨(-498074 : Int), (-373556 : Int), 249036, 498073, 1⟩,
  ⟨(-373556 : Int), (-249037 : Int), 249036, 498073, 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-124519 : Int), 0, (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-124519 : Int), 0, (-249037 : Int), 0, 0⟩,
  ⟨(-249037 : Int), (-124519 : Int), 498073, 747110, 1⟩, ⟨(-124519 : Int), 0, 498073, 747110, 1⟩, ⟨0, 249036, (-747111 : Int), (-622593 : Int), 1⟩, ⟨0, 249036, (-622593 : Int), (-498074 : Int), 1⟩,
  ⟨0, 124518, 0, 249036, 0⟩, ⟨0, 249036, 373554, 498073, 1⟩, ⟨249036, 373554, (-498074 : Int), (-249037 : Int), 1⟩, ⟨373554, 498073, (-498074 : Int), (-249037 : Int), 1⟩,
  ⟨373554, 498073, (-249037 : Int), 0, 1⟩, ⟨(-373556 : Int), (-249037 : Int), 0, 124518, 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-249037 : Int), (-124519 : Int), 1⟩, ⟨124518, 249036, 124518, 249036, 1⟩,
  ⟨0, 124518, 249036, 373554, 0⟩, ⟨124518, 249036, 249036, 373554, 1⟩, ⟨249036, 373554, (-124519 : Int), 0, 1⟩, ⟨(-373556 : Int), (-311297 : Int), 124518, 249036, 1⟩,
  ⟨(-311297 : Int), (-249037 : Int), 124518, 249036, 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-124519 : Int), (-62260 : Int), 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-62260 : Int), 0, 0⟩, ⟨124518, 186777, 0, 124518, 0⟩,
  ⟨186777, 249036, 0, 124518, 1⟩, ⟨249036, 311295, (-249037 : Int), (-124519 : Int), 1⟩, ⟨311295, 373554, (-249037 : Int), (-124519 : Int), 1⟩
]

def quad12TightestSafe : LeafBox := ⟨(-124519 : Int), 0, (-498074 : Int), (-249037 : Int), 1⟩
def quad12PosQuadSafe : LeafBox := ⟨0, 249036, 498073, 747110, 1⟩
def quad12TightestUnsafe : LeafBox := ⟨747110, 996147, 498073, 747110, 2⟩
def quad12TrapBallLeaf : LeafBox := ⟨(-249037 : Int), 0, 0, 249036, 0⟩
def quad12QuadrantSafeLeaves : List LeafBox := [⟨0, 249036, 498073, 747110, 1⟩, ⟨0, 249036, (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-996147 : Int), (-747111 : Int), 0, 249036, 1⟩, ⟨(-996147 : Int), (-747111 : Int), (-498074 : Int), (-249037 : Int), 1⟩]

def quad12Tamper1LSBBias : PlantSpec := { quad12Spec with ctrl := { quad12Ctrl with b2 := tamperIdx (-512 : Int) quad12Ctrl.b2 0 } }
def quad12Tamper1LSBW1 : PlantSpec := { quad12Spec with ctrl := { quad12Ctrl with w1 := tamperRowCol 6 (-512 : Int) quad12Ctrl.w1 0 } }
def quad12DeadstickU0 : PlantSpec := { quad12Spec with ctrl := zeroMlp quad12Ctrl }
def quad12ForgedUnsafeAsBall : LeafBox := { quad12TightestUnsafe with kind := 0 }

theorem quad12_spec_valid : checkPlantValid quad12Spec = true := rfl
theorem quad12_partition_complete : checkPartition quad12Leaves = true := rfl
theorem quad12_leaf_count : listLen quad12Leaves = 83 := rfl
theorem quad12_tightest_safe_crown_ok : checkLeaf quad12Spec quad12TightestSafe false = true := rfl
theorem quad12_quadrant_safe_crown_ok : listAll (fun lf => checkLeaf quad12Spec lf false) quad12QuadrantSafeLeaves = true := rfl
theorem quad12_tightest_unsafe_sep_ok : checkLeaf quad12Spec quad12TightestUnsafe false = true := rfl
theorem quad12_trap_ball_invariant_ok : checkLeaf quad12Spec quad12TrapBallLeaf false = true := rfl
theorem quad12_naive_ibp_fails_tightest : checkLeaf quad12Spec quad12TightestSafe true = false := rfl
theorem quad12_m1_1lsb_bias_rejected : checkLeaf quad12Tamper1LSBBias quad12TightestSafe false = false := rfl
theorem quad12_m2_1lsb_weight_rejected : checkLeaf quad12Tamper1LSBW1 quad12TightestSafe false = false := rfl
theorem quad12_m3_deadstick_u0_rejected : checkLeaf quad12DeadstickU0 quad12PosQuadSafe false = false := rfl
theorem quad12_m4_unsafe_breach_rejected : checkLeaf quad12Spec quad12ForgedUnsafeAsBall false = false := rfl

def maglev16Ctrl : MlpSpec where
  inDim := 16
  hidDim := 16
  outDim := 8
  w1 := [[1336832, 0, 0, 0, 0, 0, 0, 0, 753152, 0, 0, 0, 0, 0, 0, 0], [(-1319424 : Int), 0, 0, 0, 0, 0, 0, 0, (-751104 : Int), 0, 0, 0, 0, 0, 0, 0], [0, 1741824, 0, 0, 0, 0, 0, 0, 0, 1005568, 0, 0, 0, 0, 0, 0], [(-512 : Int), (-1654784 : Int), 0, 0, 0, 0, 0, 0, 512, (-1039360 : Int), 0, 0, 0, 0, 0, 0], [0, 0, 1620480, 0, 0, 0, 0, 0, 0, 0, 959488, 0, 0, 0, 0, 0], [0, 0, (-1714688 : Int), 0, 0, 0, 0, 0, 0, 0, (-1037824 : Int), 0, 0, 0, 0, 0], [0, 0, 0, 1665536, 0, 0, 0, 0, 0, 0, 0, 991232, 0, 0, 0, 0], [0, 0, 0, (-1750528 : Int), 0, 0, 0, 0, 0, 0, 0, (-1006592 : Int), 0, 0, 0, 0], [512, 0, 0, 0, 1654784, 0, 0, 0, 0, 0, 0, 0, 1011712, 0, 0, 0], [0, 0, 0, 0, (-1697792 : Int), 0, 0, 0, 0, 0, 0, 0, (-1022464 : Int), 0, 0, 0], [(-512 : Int), 0, 0, 0, 0, 1669120, 0, 0, (-4608 : Int), 0, 0, 0, 0, 1070592, 0, 0], [512, 0, 0, 0, 0, (-1700352 : Int), 0, 0, 3072, 0, 0, 0, 0, (-988160 : Int), 0, 0], [0, 0, 0, 0, 0, 0, 1674240, 0, 0, 0, 0, 0, 0, 0, 996352, 0], [0, 0, 0, 0, 0, 0, (-1613312 : Int), 0, 0, 0, 0, 0, 0, 0, (-1028608 : Int), 0], [512, 0, 0, 0, 0, 0, 0, 1602048, 0, 0, 0, 0, 0, 0, 0, 1071104], [0, 0, 0, 0, 0, 0, 0, (-1737216 : Int), 0, 0, 0, 0, 0, 0, 0, (-1019904 : Int)]]
  b1 := [313856, 312832, (-81408 : Int), 79360, 76288, (-81408 : Int), (-78336 : Int), (-80896 : Int), 78336, (-80384 : Int), 83968, 81920, (-78848 : Int), 77824, (-78848 : Int), 81408]
  w2 := [[(-669696 : Int), 678912, 0, (-23040 : Int), (-11264 : Int), 0, 0, 0, 0, 0, 27648, (-12288 : Int), 0, (-5632 : Int), 0, 6656], [0, 0, (-974336 : Int), 903680, (-81920 : Int), 0, 0, 0, (-49152 : Int), 0, (-50176 : Int), (-71168 : Int), 0, (-73216 : Int), 0, (-92160 : Int)], [0, 0, 0, 42496, (-883712 : Int), 973312, 0, 0, 46592, 0, 51712, 69632, 0, 64512, 0, 83456], [0, 0, 0, 0, 0, 0, (-967680 : Int), 929280, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 36864, 55296, 0, 0, 0, (-962560 : Int), 939520, 39936, 80896, 0, 60928, 0, 78848], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-999424 : Int), 935936, 0, 0, 0, 0], [0, 0, 0, (-38912 : Int), (-47104 : Int), 0, 0, 0, (-57344 : Int), 0, (-46080 : Int), (-60416 : Int), (-981504 : Int), 909824, 0, (-87552 : Int)], [0, 0, 0, (-39936 : Int), (-71168 : Int), 0, 0, 0, (-44544 : Int), 0, (-34816 : Int), (-60928 : Int), 0, (-55808 : Int), (-987136 : Int), 923136]]
  b2 := [0, (-36352 : Int), 35840, 0, 44032, 6656, (-40960 : Int), (-47104 : Int)]

def maglev16ClfRes : MlpSpec where
  inDim := 16
  hidDim := 4
  outDim := 1
  w1 := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  b1 := [0, 0, 0, 0]
  w2 := [[0, 0, 0, 0]]
  b2 := [0]

def maglev16CbfRes : MlpSpec where
  inDim := 16
  hidDim := 4
  outDim := 1
  w1 := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  b1 := [20992, 5632, 119808, 86016]
  w2 := [[512, 0, 3072, 2560]]
  b2 := [7168]

def maglev16Spec : PlantSpec where
  dim := 16
  actDim := 8
  isCube := true
  kQ := 1939866
  kNl := 440402
  omegaNl := 1048576
  kV := 209715
  kCpl := 188744
  cplShift := 1
  bU := 5662310
  pQQ := 1048576
  pQV := 262144
  pVV := 262144
  rSafeSq := 713216
  vBallMax := 78848
  rho := 1032192
  gammaCbf := 131072
  etaClf := 402
  etaCbf := 10158
  transRad := 15729
  ctrl := maglev16Ctrl
  clfRes := maglev16ClfRes
  cbfRes := maglev16CbfRes

def maglev16Leaves : List LeafBox := [
  ⟨(-996147 : Int), (-747111 : Int), (-996147 : Int), (-747111 : Int), 2⟩, ⟨(-996147 : Int), (-747111 : Int), (-747111 : Int), (-498074 : Int), 2⟩, ⟨(-996147 : Int), (-747111 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-996147 : Int), (-747111 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-996147 : Int), (-747111 : Int), 0, 249036, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 249036, 498073, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 498073, 747110, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 747110, 996147, 1⟩,
  ⟨(-747111 : Int), (-498074 : Int), (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-747111 : Int), (-498074 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-747111 : Int), (-498074 : Int), 0, 249036, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 249036, 498073, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 498073, 747110, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 747110, 996147, 1⟩,
  ⟨(-498074 : Int), (-249037 : Int), (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-747111 : Int), (-498074 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-498074 : Int), (-249037 : Int), 498073, 747110, 1⟩, ⟨(-498074 : Int), (-249037 : Int), 747110, 996147, 1⟩, ⟨(-249037 : Int), 0, (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-249037 : Int), 0, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨(-249037 : Int), 0, 0, 249036, 0⟩, ⟨(-249037 : Int), 0, 249036, 498073, 0⟩, ⟨(-249037 : Int), 0, 747110, 996147, 1⟩, ⟨0, 249036, (-996147 : Int), (-747111 : Int), 1⟩,
  ⟨0, 249036, (-498074 : Int), (-249037 : Int), 0⟩, ⟨0, 249036, (-249037 : Int), 0, 0⟩, ⟨0, 249036, 498073, 747110, 1⟩, ⟨0, 249036, 747110, 996147, 1⟩,
  ⟨249036, 498073, (-996147 : Int), (-747111 : Int), 1⟩, ⟨249036, 498073, (-747111 : Int), (-498074 : Int), 1⟩, ⟨249036, 498073, 0, 249036, 1⟩, ⟨249036, 498073, 249036, 498073, 1⟩,
  ⟨249036, 498073, 498073, 747110, 1⟩, ⟨249036, 498073, 747110, 996147, 1⟩, ⟨498073, 747110, (-996147 : Int), (-747111 : Int), 1⟩, ⟨498073, 747110, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨498073, 747110, (-498074 : Int), (-249037 : Int), 1⟩, ⟨498073, 747110, (-249037 : Int), 0, 1⟩, ⟨498073, 747110, 0, 249036, 1⟩, ⟨498073, 747110, 249036, 498073, 1⟩,
  ⟨498073, 747110, 498073, 747110, 1⟩, ⟨498073, 747110, 747110, 996147, 1⟩, ⟨747110, 996147, (-996147 : Int), (-747111 : Int), 1⟩, ⟨747110, 996147, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨747110, 996147, (-498074 : Int), (-249037 : Int), 1⟩, ⟨747110, 996147, (-249037 : Int), 0, 1⟩, ⟨747110, 996147, 0, 249036, 1⟩, ⟨747110, 996147, 249036, 498073, 1⟩,
  ⟨747110, 996147, 498073, 747110, 2⟩, ⟨747110, 996147, 747110, 996147, 2⟩, ⟨(-498074 : Int), (-373556 : Int), 0, 249036, 1⟩, ⟨(-498074 : Int), (-373556 : Int), 249036, 498073, 1⟩,
  ⟨(-373556 : Int), (-249037 : Int), 249036, 498073, 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-124519 : Int), 0, (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-124519 : Int), 0, (-249037 : Int), 0, 0⟩,
  ⟨(-249037 : Int), (-124519 : Int), 498073, 747110, 1⟩, ⟨(-124519 : Int), 0, 498073, 747110, 1⟩, ⟨0, 249036, (-747111 : Int), (-622593 : Int), 1⟩, ⟨0, 249036, (-622593 : Int), (-498074 : Int), 1⟩,
  ⟨0, 124518, 0, 249036, 0⟩, ⟨0, 249036, 249036, 373554, 1⟩, ⟨0, 249036, 373554, 498073, 1⟩, ⟨249036, 373554, (-498074 : Int), (-249037 : Int), 1⟩,
  ⟨373554, 498073, (-498074 : Int), (-249037 : Int), 1⟩, ⟨373554, 498073, (-249037 : Int), 0, 1⟩, ⟨(-373556 : Int), (-249037 : Int), 0, 124518, 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-249037 : Int), (-124519 : Int), 1⟩,
  ⟨124518, 249036, 124518, 249036, 1⟩, ⟨249036, 373554, (-124519 : Int), 0, 1⟩, ⟨(-373556 : Int), (-311297 : Int), 124518, 249036, 1⟩, ⟨(-311297 : Int), (-249037 : Int), 124518, 249036, 1⟩,
  ⟨(-249037 : Int), (-124519 : Int), (-124519 : Int), (-62260 : Int), 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-62260 : Int), 0, 0⟩, ⟨124518, 186777, 0, 124518, 0⟩, ⟨186777, 249036, 0, 124518, 1⟩,
  ⟨249036, 311295, (-249037 : Int), (-124519 : Int), 1⟩, ⟨311295, 373554, (-249037 : Int), (-124519 : Int), 1⟩
]

def maglev16TightestSafe : LeafBox := ⟨0, 249036, 249036, 373554, 1⟩
def maglev16PosQuadSafe : LeafBox := ⟨0, 249036, 498073, 747110, 1⟩
def maglev16TightestUnsafe : LeafBox := ⟨747110, 996147, 498073, 747110, 2⟩
def maglev16TrapBallLeaf : LeafBox := ⟨(-249037 : Int), 0, 0, 249036, 0⟩
def maglev16QuadrantSafeLeaves : List LeafBox := [⟨0, 249036, 498073, 747110, 1⟩, ⟨0, 249036, (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-996147 : Int), (-747111 : Int), 0, 249036, 1⟩, ⟨(-996147 : Int), (-747111 : Int), (-498074 : Int), (-249037 : Int), 1⟩]

def maglev16Tamper1LSBBias : PlantSpec := { maglev16Spec with ctrl := { maglev16Ctrl with b2 := tamperIdx 512 maglev16Ctrl.b2 0 } }
def maglev16Tamper1LSBW1 : PlantSpec := { maglev16Spec with ctrl := { maglev16Ctrl with w1 := tamperRowCol 0 512 maglev16Ctrl.w1 0 } }
def maglev16DeadstickU0 : PlantSpec := { maglev16Spec with ctrl := zeroMlp maglev16Ctrl }
def maglev16ForgedUnsafeAsBall : LeafBox := { maglev16TightestUnsafe with kind := 0 }

theorem maglev16_spec_valid : checkPlantValid maglev16Spec = true := rfl
theorem maglev16_partition_complete : checkPartition maglev16Leaves = true := rfl
theorem maglev16_leaf_count : listLen maglev16Leaves = 82 := rfl
theorem maglev16_tightest_safe_crown_ok : checkLeaf maglev16Spec maglev16TightestSafe false = true := rfl
theorem maglev16_quadrant_safe_crown_ok : listAll (fun lf => checkLeaf maglev16Spec lf false) maglev16QuadrantSafeLeaves = true := rfl
theorem maglev16_tightest_unsafe_sep_ok : checkLeaf maglev16Spec maglev16TightestUnsafe false = true := rfl
theorem maglev16_trap_ball_invariant_ok : checkLeaf maglev16Spec maglev16TrapBallLeaf false = true := rfl
theorem maglev16_naive_ibp_fails_tightest : checkLeaf maglev16Spec maglev16TightestSafe true = false := rfl
theorem maglev16_m1_1lsb_bias_rejected : checkLeaf maglev16Tamper1LSBBias maglev16TightestSafe false = false := rfl
theorem maglev16_m2_1lsb_weight_rejected : checkLeaf maglev16Tamper1LSBW1 maglev16TightestSafe false = false := rfl
theorem maglev16_m3_deadstick_u0_rejected : checkLeaf maglev16DeadstickU0 maglev16PosQuadSafe false = false := rfl
theorem maglev16_m4_unsafe_breach_rejected : checkLeaf maglev16Spec maglev16ForgedUnsafeAsBall false = false := rfl

def orbital20Ctrl : MlpSpec where
  inDim := 20
  hidDim := 20
  outDim := 10
  w1 := [[1286144, 0, 0, 0, 0, 0, 0, (-512 : Int), 0, 0, 729088, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(-1270784 : Int), 0, 0, 0, 0, 0, 0, (-512 : Int), 0, 0, (-697856 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0], [512, 1695232, 0, 0, 0, 0, 0, (-22016 : Int), 0, 0, 0, 1026560, 0, 0, 0, 0, 0, (-18432 : Int), 0, 0], [0, (-1636352 : Int), 0, 0, 0, 0, 0, (-40960 : Int), 0, 0, 0, (-1024000 : Int), 0, 0, 0, 0, 0, (-35328 : Int), 0, 0], [512, 0, 1684480, 0, 0, (-512 : Int), 0, (-45056 : Int), 0, 0, 0, 0, 1045504, 0, 0, 0, 0, (-38912 : Int), (-12288 : Int), 0], [0, 0, (-1753600 : Int), 0, 0, 0, 0, (-38400 : Int), 0, 0, 0, 0, (-980480 : Int), 0, 0, 0, 0, (-32768 : Int), 0, 0], [512, 0, 0, 1667584, 0, 0, 0, (-30208 : Int), 0, 0, 0, 0, 0, 1070592, 0, 4096, 0, (-27136 : Int), 0, 0], [(-512 : Int), 0, 0, (-1695744 : Int), 0, 0, 0, (-41472 : Int), 0, 0, 0, 0, 0, (-1049088 : Int), 0, 0, 0, (-36864 : Int), 0, 0], [0, 0, 0, 0, 1759232, 0, 0, (-70656 : Int), 0, 0, 0, 0, 0, 0, 1027584, 0, 0, (-61952 : Int), 0, 0], [0, 0, 0, 0, (-1711616 : Int), 0, 0, (-38400 : Int), 0, 0, 0, 0, 0, 0, (-984064 : Int), 0, 0, (-38400 : Int), 0, 0], [0, 0, 0, 0, 0, 1686528, 0, (-14336 : Int), 0, 0, 0, 0, 0, 0, 0, 1037824, 0, (-14848 : Int), 0, 0], [0, 0, 0, 0, (-512 : Int), (-1669120 : Int), 0, (-40960 : Int), 0, 0, 0, 0, 0, 0, 0, (-1065984 : Int), 0, (-36864 : Int), 0, 0], [0, 0, 0, 0, 0, 0, 1712128, (-25600 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 1001984, (-21504 : Int), 0, 0], [0, 0, 0, 0, 0, 0, (-1691136 : Int), (-24064 : Int), 0, 0, 0, 0, 0, 0, 0, 0, (-1084928 : Int), (-20992 : Int), 0, 0], [0, 0, 0, 0, 0, 0, (-10240 : Int), 1672704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1025024, 0, 0], [(-298496 : Int), 0, 0, 0, 0, 0, 0, (-1137664 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-518656 : Int), 0, 0], [0, 0, 0, 0, 0, 0, 0, (-28672 : Int), 1722368, 0, 512, 0, 0, 0, 0, 0, 0, (-23552 : Int), 1057792, 0], [0, 0, 0, 0, 0, 0, 0, (-20992 : Int), (-1661440 : Int), 0, 0, 0, 0, 0, 0, 0, 0, (-18432 : Int), (-991232 : Int), 0], [(-2048 : Int), 0, 0, 0, 0, 0, 0, (-19456 : Int), 0, 1650176, (-2048 : Int), 0, 0, 0, 0, 0, 0, (-13312 : Int), 0, 1079808], [1024, 0, 0, 0, 0, 0, 0, (-22528 : Int), 0, (-1681408 : Int), 8192, 0, 0, 0, 0, 0, 0, (-19456 : Int), 0, (-1031680 : Int)]]
  b1 := [335360, 337408, (-80896 : Int), 79360, (-81920 : Int), (-81920 : Int), 82432, 82944, (-84480 : Int), 80384, (-80384 : Int), 81920, 80384, (-82432 : Int), (-79360 : Int), 512, 81920, (-78848 : Int), 83456, 87552]
  w2 := [[(-667136 : Int), 680960, (-512 : Int), (-1024 : Int), 0, (-2048 : Int), (-1536 : Int), (-2048 : Int), 0, 6656, 0, (-23552 : Int), 6656, 0, 0, 0, (-17920 : Int), 0, 26624, (-35840 : Int)], [(-512 : Int), 0, (-970240 : Int), 1015808, 0, 0, (-86528 : Int), (-82432 : Int), 0, (-31744 : Int), 0, (-34816 : Int), (-27648 : Int), 0, 0, 0, (-33280 : Int), 0, (-56832 : Int), (-73728 : Int)], [0, 0, 0, 0, (-1038336 : Int), 990720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, (-1063424 : Int), 1026560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, (-62464 : Int), 0, 2048, (-80384 : Int), (-78848 : Int), (-974336 : Int), 956928, 0, (-31744 : Int), (-27648 : Int), 0, 0, 0, (-29184 : Int), 0, (-54272 : Int), (-38400 : Int)], [0, 0, 0, (-73216 : Int), 0, 0, (-79360 : Int), (-74752 : Int), 0, (-65536 : Int), (-955392 : Int), 935936, (-33280 : Int), 0, 0, 0, (-32768 : Int), 0, (-62464 : Int), (-42496 : Int)], [0, 0, 0, 69632, 0, 0, 78848, 81920, 0, 41472, 0, 41472, (-959488 : Int), 988672, 0, 0, 34816, 0, 56832, 43520], [0, 0, 68608, 87040, 155648, 84992, 60416, 66560, 276992, 77312, 49152, 68608, 56832, 63488, (-974848 : Int), 122368, 53760, 71680, 24064, 26112], [0, 0, 0, 87040, 0, 0, 84992, 78336, 0, 35840, 0, 44032, 30208, 0, 0, 0, (-988160 : Int), 989696, 56320, 39424], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1028096 : Int), 1009152]]
  b2 := [(-2048 : Int), (-42496 : Int), 0, 2048, (-40960 : Int), (-35840 : Int), 37376, (-38400 : Int), 40960, (-2560 : Int)]

def orbital20ClfRes : MlpSpec where
  inDim := 20
  hidDim := 4
  outDim := 1
  w1 := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  b1 := [0, 0, 0, 0]
  w2 := [[0, 0, 0, 0]]
  b2 := [0]

def orbital20CbfRes : MlpSpec where
  inDim := 20
  hidDim := 4
  outDim := 1
  w1 := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  b1 := [(-15872 : Int), (-22528 : Int), (-16384 : Int), 125440]
  w2 := [[0, 0, 0, 2560]]
  b2 := [5120]

def orbital20Spec : PlantSpec where
  dim := 20
  actDim := 10
  isCube := false
  kQ := 1625293
  kNl := 314573
  omegaNl := 1677722
  kV := 167772
  kCpl := 157286
  cplShift := 2
  bU := 5662310
  pQQ := 1048576
  pQV := 262144
  pVV := 262144
  rSafeSq := 713216
  vBallMax := 78848
  rho := 1032192
  gammaCbf := 131072
  etaClf := 573
  etaCbf := 14999
  transRad := 15729
  ctrl := orbital20Ctrl
  clfRes := orbital20ClfRes
  cbfRes := orbital20CbfRes

def orbital20Leaves : List LeafBox := [
  ⟨(-996147 : Int), (-747111 : Int), (-996147 : Int), (-747111 : Int), 2⟩, ⟨(-996147 : Int), (-747111 : Int), (-747111 : Int), (-498074 : Int), 2⟩, ⟨(-996147 : Int), (-747111 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-996147 : Int), (-747111 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-996147 : Int), (-747111 : Int), 0, 249036, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 249036, 498073, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 498073, 747110, 1⟩, ⟨(-996147 : Int), (-747111 : Int), 747110, 996147, 1⟩,
  ⟨(-747111 : Int), (-498074 : Int), (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-747111 : Int), (-498074 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-747111 : Int), (-498074 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-747111 : Int), (-498074 : Int), 0, 249036, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 249036, 498073, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 498073, 747110, 1⟩, ⟨(-747111 : Int), (-498074 : Int), 747110, 996147, 1⟩,
  ⟨(-498074 : Int), (-249037 : Int), (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-747111 : Int), (-498074 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-498074 : Int), (-249037 : Int), (-249037 : Int), 0, 1⟩,
  ⟨(-498074 : Int), (-249037 : Int), 498073, 747110, 1⟩, ⟨(-498074 : Int), (-249037 : Int), 747110, 996147, 1⟩, ⟨(-249037 : Int), 0, (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-249037 : Int), 0, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨(-249037 : Int), 0, 0, 249036, 0⟩, ⟨(-249037 : Int), 0, 249036, 498073, 0⟩, ⟨(-249037 : Int), 0, 747110, 996147, 1⟩, ⟨0, 249036, (-996147 : Int), (-747111 : Int), 1⟩,
  ⟨0, 249036, (-498074 : Int), (-249037 : Int), 0⟩, ⟨0, 249036, (-249037 : Int), 0, 0⟩, ⟨0, 249036, 498073, 747110, 1⟩, ⟨0, 249036, 747110, 996147, 1⟩,
  ⟨249036, 498073, (-996147 : Int), (-747111 : Int), 1⟩, ⟨249036, 498073, (-747111 : Int), (-498074 : Int), 1⟩, ⟨249036, 498073, 0, 249036, 1⟩, ⟨249036, 498073, 249036, 498073, 1⟩,
  ⟨249036, 498073, 498073, 747110, 1⟩, ⟨249036, 498073, 747110, 996147, 1⟩, ⟨498073, 747110, (-996147 : Int), (-747111 : Int), 1⟩, ⟨498073, 747110, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨498073, 747110, (-498074 : Int), (-249037 : Int), 1⟩, ⟨498073, 747110, (-249037 : Int), 0, 1⟩, ⟨498073, 747110, 0, 249036, 1⟩, ⟨498073, 747110, 249036, 498073, 1⟩,
  ⟨498073, 747110, 498073, 747110, 1⟩, ⟨498073, 747110, 747110, 996147, 1⟩, ⟨747110, 996147, (-996147 : Int), (-747111 : Int), 1⟩, ⟨747110, 996147, (-747111 : Int), (-498074 : Int), 1⟩,
  ⟨747110, 996147, (-498074 : Int), (-249037 : Int), 1⟩, ⟨747110, 996147, (-249037 : Int), 0, 1⟩, ⟨747110, 996147, 0, 249036, 1⟩, ⟨747110, 996147, 249036, 498073, 1⟩,
  ⟨747110, 996147, 498073, 747110, 2⟩, ⟨747110, 996147, 747110, 996147, 2⟩, ⟨(-498074 : Int), (-373556 : Int), 0, 249036, 1⟩, ⟨(-498074 : Int), (-373556 : Int), 249036, 498073, 1⟩,
  ⟨(-373556 : Int), (-249037 : Int), 249036, 498073, 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-498074 : Int), (-249037 : Int), 1⟩, ⟨(-124519 : Int), 0, (-249037 : Int), 0, 0⟩, ⟨(-249037 : Int), (-124519 : Int), 498073, 747110, 1⟩,
  ⟨(-124519 : Int), 0, 498073, 747110, 1⟩, ⟨0, 249036, (-747111 : Int), (-622593 : Int), 1⟩, ⟨0, 249036, (-622593 : Int), (-498074 : Int), 1⟩, ⟨0, 124518, 0, 249036, 0⟩,
  ⟨0, 249036, 373554, 498073, 1⟩, ⟨249036, 373554, (-498074 : Int), (-249037 : Int), 1⟩, ⟨373554, 498073, (-498074 : Int), (-249037 : Int), 1⟩, ⟨373554, 498073, (-249037 : Int), 0, 1⟩,
  ⟨(-373556 : Int), (-249037 : Int), 0, 124518, 1⟩, ⟨(-124519 : Int), 0, (-498074 : Int), (-373556 : Int), 1⟩, ⟨(-124519 : Int), 0, (-373556 : Int), (-249037 : Int), 0⟩, ⟨(-249037 : Int), (-124519 : Int), (-249037 : Int), (-124519 : Int), 1⟩,
  ⟨124518, 249036, 124518, 249036, 1⟩, ⟨0, 124518, 249036, 373554, 0⟩, ⟨124518, 249036, 249036, 373554, 1⟩, ⟨249036, 373554, (-124519 : Int), 0, 1⟩,
  ⟨(-373556 : Int), (-311297 : Int), 124518, 249036, 1⟩, ⟨(-311297 : Int), (-249037 : Int), 124518, 249036, 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-124519 : Int), (-62260 : Int), 1⟩, ⟨(-249037 : Int), (-124519 : Int), (-62260 : Int), 0, 0⟩,
  ⟨124518, 186777, 0, 124518, 0⟩, ⟨186777, 249036, 0, 124518, 1⟩, ⟨249036, 311295, (-249037 : Int), (-124519 : Int), 1⟩, ⟨311295, 373554, (-249037 : Int), (-124519 : Int), 1⟩
]

def orbital20TightestSafe : LeafBox := ⟨(-373556 : Int), (-249037 : Int), 249036, 498073, 1⟩
def orbital20PosQuadSafe : LeafBox := ⟨0, 249036, 498073, 747110, 1⟩
def orbital20TightestUnsafe : LeafBox := ⟨747110, 996147, 498073, 747110, 2⟩
def orbital20TrapBallLeaf : LeafBox := ⟨(-249037 : Int), 0, 0, 249036, 0⟩
def orbital20QuadrantSafeLeaves : List LeafBox := [⟨0, 249036, 498073, 747110, 1⟩, ⟨0, 249036, (-996147 : Int), (-747111 : Int), 1⟩, ⟨(-996147 : Int), (-747111 : Int), 0, 249036, 1⟩, ⟨(-996147 : Int), (-747111 : Int), (-498074 : Int), (-249037 : Int), 1⟩]

def orbital20Tamper1LSBBias : PlantSpec := { orbital20Spec with ctrl := { orbital20Ctrl with b2 := tamperIdx 512 orbital20Ctrl.b2 0 } }
def orbital20Tamper1LSBW1 : PlantSpec := { orbital20Spec with ctrl := { orbital20Ctrl with w2 := tamperRowCol 1 512 orbital20Ctrl.w2 0 } }
def orbital20DeadstickU0 : PlantSpec := { orbital20Spec with ctrl := zeroMlp orbital20Ctrl }
def orbital20ForgedUnsafeAsBall : LeafBox := { orbital20TightestUnsafe with kind := 0 }

theorem orbital20_spec_valid : checkPlantValid orbital20Spec = true := rfl
theorem orbital20_partition_complete : checkPartition orbital20Leaves = true := rfl
theorem orbital20_leaf_count : listLen orbital20Leaves = 84 := rfl
theorem orbital20_tightest_safe_crown_ok : checkLeaf orbital20Spec orbital20TightestSafe false = true := rfl
theorem orbital20_quadrant_safe_crown_ok : listAll (fun lf => checkLeaf orbital20Spec lf false) orbital20QuadrantSafeLeaves = true := rfl
theorem orbital20_tightest_unsafe_sep_ok : checkLeaf orbital20Spec orbital20TightestUnsafe false = true := rfl
theorem orbital20_trap_ball_invariant_ok : checkLeaf orbital20Spec orbital20TrapBallLeaf false = true := rfl
theorem orbital20_naive_ibp_fails_tightest : checkLeaf orbital20Spec orbital20TightestSafe true = false := rfl
theorem orbital20_m1_1lsb_bias_rejected : checkLeaf orbital20Tamper1LSBBias orbital20TightestSafe false = false := rfl
theorem orbital20_m2_1lsb_weight_rejected : checkLeaf orbital20Tamper1LSBW1 orbital20TightestSafe false = false := rfl
theorem orbital20_m3_deadstick_u0_rejected : checkLeaf orbital20DeadstickU0 orbital20PosQuadSafe false = false := rfl
theorem orbital20_m4_unsafe_breach_rejected : checkLeaf orbital20Spec orbital20ForgedUnsafeAsBall false = false := rfl

theorem wave3_unstable_12d_16d_20d_crown_kernel_replay_cert :
    checkPlantValid quad12Spec = true ∧
    checkPartition quad12Leaves = true ∧
    checkLeaf quad12Spec quad12TightestSafe false = true ∧
    listAll (fun lf => checkLeaf quad12Spec lf false) quad12QuadrantSafeLeaves = true ∧
    checkLeaf quad12Spec quad12TightestUnsafe false = true ∧
    checkLeaf quad12Spec quad12TrapBallLeaf false = true ∧
    checkLeaf quad12Spec quad12TightestSafe true = false ∧
    checkLeaf quad12Tamper1LSBBias quad12TightestSafe false = false ∧
    checkLeaf quad12Tamper1LSBW1 quad12TightestSafe false = false ∧
    checkLeaf quad12DeadstickU0 quad12PosQuadSafe false = false ∧
    checkLeaf quad12Spec quad12ForgedUnsafeAsBall false = false ∧
    checkPlantValid maglev16Spec = true ∧
    checkPartition maglev16Leaves = true ∧
    checkLeaf maglev16Spec maglev16TightestSafe false = true ∧
    listAll (fun lf => checkLeaf maglev16Spec lf false) maglev16QuadrantSafeLeaves = true ∧
    checkLeaf maglev16Spec maglev16TightestUnsafe false = true ∧
    checkLeaf maglev16Spec maglev16TrapBallLeaf false = true ∧
    checkLeaf maglev16Spec maglev16TightestSafe true = false ∧
    checkLeaf maglev16Tamper1LSBBias maglev16TightestSafe false = false ∧
    checkLeaf maglev16Tamper1LSBW1 maglev16TightestSafe false = false ∧
    checkLeaf maglev16DeadstickU0 maglev16PosQuadSafe false = false ∧
    checkLeaf maglev16Spec maglev16ForgedUnsafeAsBall false = false ∧
    checkPlantValid orbital20Spec = true ∧
    checkPartition orbital20Leaves = true ∧
    checkLeaf orbital20Spec orbital20TightestSafe false = true ∧
    listAll (fun lf => checkLeaf orbital20Spec lf false) orbital20QuadrantSafeLeaves = true ∧
    checkLeaf orbital20Spec orbital20TightestUnsafe false = true ∧
    checkLeaf orbital20Spec orbital20TrapBallLeaf false = true ∧
    checkLeaf orbital20Spec orbital20TightestSafe true = false ∧
    checkLeaf orbital20Tamper1LSBBias orbital20TightestSafe false = false ∧
    checkLeaf orbital20Tamper1LSBW1 orbital20TightestSafe false = false ∧
    checkLeaf orbital20DeadstickU0 orbital20PosQuadSafe false = false ∧
    checkLeaf orbital20Spec orbital20ForgedUnsafeAsBall false = false :=
  ⟨quad12_spec_valid, quad12_partition_complete, quad12_tightest_safe_crown_ok, quad12_quadrant_safe_crown_ok, quad12_tightest_unsafe_sep_ok, quad12_trap_ball_invariant_ok, quad12_naive_ibp_fails_tightest, quad12_m1_1lsb_bias_rejected, quad12_m2_1lsb_weight_rejected, quad12_m3_deadstick_u0_rejected, quad12_m4_unsafe_breach_rejected, maglev16_spec_valid, maglev16_partition_complete, maglev16_tightest_safe_crown_ok, maglev16_quadrant_safe_crown_ok, maglev16_tightest_unsafe_sep_ok, maglev16_trap_ball_invariant_ok, maglev16_naive_ibp_fails_tightest, maglev16_m1_1lsb_bias_rejected, maglev16_m2_1lsb_weight_rejected, maglev16_m3_deadstick_u0_rejected, maglev16_m4_unsafe_breach_rejected, orbital20_spec_valid, orbital20_partition_complete, orbital20_tightest_safe_crown_ok, orbital20_quadrant_safe_crown_ok, orbital20_tightest_unsafe_sep_ok, orbital20_trap_ball_invariant_ok, orbital20_naive_ibp_fails_tightest, orbital20_m1_1lsb_bias_rejected, orbital20_m2_1lsb_weight_rejected, orbital20_m3_deadstick_u0_rejected, orbital20_m4_unsafe_breach_rejected⟩

assert_zero_axioms wave3_unstable_12d_16d_20d_crown_kernel_replay_cert

end PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert
