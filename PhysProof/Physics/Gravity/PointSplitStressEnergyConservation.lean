import PhysProof.Linter
import PhysProof.Physics.Gravity.CurvedFieldConservation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! Point-Split Stress-Energy Conservation — Divergence and conservation for smooth biscalar differences on curved patches; reference-state renormalization, Hadamard smoothness, and semiclassical backreaction stay open. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open scoped ContDiff

namespace PhysProof.PointSplitStressEnergyConservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def partialX (a : ι) (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  pd a (fun z => w z y) x

def partialY (b : ι) (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  pd b (fun z => w x z) y

def kleinGordonX (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ)
    (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  covariantDalembertian g (fun z => w z y) x - m ^ 2 * w x y

def kleinGordonY (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ)
    (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  covariantDalembertian g (fun z => w x z) y - m ^ 2 * w x y

def pointSplitStressEnergy (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ)
    (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    1 / 2 * (partialX a (partialY b w) x x + partialX b (partialY a w) x x) -
      1 / 2 * g x a b *
        ((∑ c, ∑ d, (g x)⁻¹ c d * partialX c (partialY d w) x x) + m ^ 2 * w x x)

omit [Fintype ι] in
private theorem partialX_eq_fderiv [Finite ι] {w : (ι → ℝ) → (ι → ℝ) → ℝ} {x y : ι → ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x, y)) (a : ι) :
    partialX a w x y = fderiv ℝ (Function.uncurry w) (x, y) (Pi.single a 1, 0) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : HasFDerivAt (fun z : ι → ℝ => (z, y))
      ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod (0 : (ι → ℝ) →L[ℝ] (ι → ℝ))) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hcomp := HasFDerivAt.comp (g := Function.uncurry w) x hw.hasFDerivAt h1
  change fderiv ℝ (Function.uncurry w ∘ fun z : ι → ℝ => (z, y)) x (Pi.single a 1) = _
  rw [hcomp.fderiv]
  rfl

omit [Fintype ι] in
private theorem partialY_eq_fderiv [Finite ι] {w : (ι → ℝ) → (ι → ℝ) → ℝ} {x y : ι → ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x, y)) (b : ι) :
    partialY b w x y = fderiv ℝ (Function.uncurry w) (x, y) (0, Pi.single b 1) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : HasFDerivAt (fun z : ι → ℝ => (x, z))
      ((0 : (ι → ℝ) →L[ℝ] (ι → ℝ)).prod (ContinuousLinearMap.id ℝ (ι → ℝ))) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hcomp := HasFDerivAt.comp (g := Function.uncurry w) y hw.hasFDerivAt h1
  change fderiv ℝ (Function.uncurry w ∘ fun z : ι → ℝ => (x, z)) y (Pi.single b 1) = _
  rw [hcomp.fderiv]
  rfl

omit [Fintype ι] in
private theorem pd_diag_eq [Finite ι] {w : (ι → ℝ) → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x, x)) (c : ι) :
    pd c (fun z => w z z) x = partialX c w x x + partialY c w x x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : HasFDerivAt (fun z : ι → ℝ => (z, z))
      ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod (ContinuousLinearMap.id ℝ (ι → ℝ))) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  have hcomp := HasFDerivAt.comp (g := Function.uncurry w)
    (f := fun z : ι → ℝ => (z, z)) x hw.hasFDerivAt h1
  have hpd : pd c (fun z => w z z) x =
      fderiv ℝ (Function.uncurry w) (x, x) (Pi.single c 1, Pi.single c 1) := by
    change fderiv ℝ (Function.uncurry w ∘ fun z : ι → ℝ => (z, z)) x (Pi.single c 1) = _
    rw [hcomp.fderiv]
    rfl
  rw [hpd, partialX_eq_fderiv hw c, partialY_eq_fderiv hw c]
  have hsplit : (Pi.single c (1 : ℝ), Pi.single c (1 : ℝ)) =
      ((Pi.single c (1 : ℝ), (0 : ι → ℝ)) + ((0 : ι → ℝ), Pi.single c (1 : ℝ))) := by
    ext i <;> simp
  rw [hsplit, map_add]

private theorem contDiffOn_partialX {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) (a : ι) :
    ContDiffOn ℝ ∞ (Function.uncurry (partialX a w)) V :=
  ((hw.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const).congr fun _ hp =>
    partialX_eq_fderiv ((hw.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)) a

private theorem contDiffOn_partialY {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) (b : ι) :
    ContDiffOn ℝ ∞ (Function.uncurry (partialY b w)) V :=
  ((hw.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const).congr fun _ hp =>
    partialY_eq_fderiv ((hw.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)) b

omit [DecidableEq ι] in
private theorem contDiffOn_diag {U : Set (ι → ℝ)} {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hdiag : ∀ x ∈ U, (x, x) ∈ V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) :
    ContDiffOn ℝ ∞ (fun x => w x x) U :=
  hw.comp (contDiffOn_id.prodMk contDiffOn_id) hdiag

omit [DecidableEq ι] in
private theorem differentiableAt_sliceX {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x y : ι → ℝ} (hp : (x, y) ∈ V) :
    DifferentiableAt ℝ (fun z => w z y) x :=
  ((hw.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).comp x
    (differentiableAt_id.prodMk (differentiableAt_const y))

omit [DecidableEq ι] in
private theorem differentiableAt_sliceY {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x y : ι → ℝ} (hp : (x, y) ∈ V) :
    DifferentiableAt ℝ (fun z => w x z) y :=
  ((hw.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).comp y
    ((differentiableAt_const x).prodMk differentiableAt_id)

omit [Fintype ι] in
private theorem partialX_congr_on {V : Set ((ι → ℝ) × (ι → ℝ))}
    {f h : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hfh : ∀ p ∈ V, f p.1 p.2 = h p.1 p.2) {x y : ι → ℝ} (hp : (x, y) ∈ V) (a : ι) :
    partialX a f x y = partialX a h x y := by
  have hmem : {z : ι → ℝ | (z, y) ∈ V} ∈ 𝓝 x :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hV.mem_nhds hp)
  have heq : (fun z => f z y) =ᶠ[𝓝 x] (fun z => h z y) :=
    Filter.eventually_of_mem hmem fun z hz => hfh (z, y) hz
  rw [partialX, partialX, pd, pd, heq.fderiv_eq]

omit [Fintype ι] in
private theorem partialY_congr_on {V : Set ((ι → ℝ) × (ι → ℝ))}
    {f h : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hfh : ∀ p ∈ V, f p.1 p.2 = h p.1 p.2) {x y : ι → ℝ} (hp : (x, y) ∈ V) (b : ι) :
    partialY b f x y = partialY b h x y := by
  have hmem : {z : ι → ℝ | (x, z) ∈ V} ∈ 𝓝 y :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.mem_nhds hp)
  have heq : (fun z => f x z) =ᶠ[𝓝 y] (fun z => h x z) :=
    Filter.eventually_of_mem hmem fun z hz => hfh (x, z) hz
  rw [partialY, partialY, pd, pd, heq.fderiv_eq]

private theorem partialX_partialY_comm {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x y : ι → ℝ} (hp : (x, y) ∈ V)
    (a b : ι) :
    partialX a (partialY b w) x y = partialY b (partialX a w) x y := by
  have hat : ContDiffAt ℝ ∞ (Function.uncurry w) (x, y) := hw.contDiffAt (hV.mem_nhds hp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry w)) (x, y) :=
    (hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hpy : Function.uncurry (partialY b w) =ᶠ[𝓝 (x, y)]
      fun p => fderiv ℝ (Function.uncurry w) p (0, Pi.single b 1) :=
    Filter.eventually_of_mem (hV.mem_nhds hp) fun _ hpm =>
      partialY_eq_fderiv ((hw.contDiffAt (hV.mem_nhds hpm)).differentiableAt (by simp)) b
  have hpx : Function.uncurry (partialX a w) =ᶠ[𝓝 (x, y)]
      fun p => fderiv ℝ (Function.uncurry w) p (Pi.single a 1, 0) :=
    Filter.eventually_of_mem (hV.mem_nhds hp) fun _ hpm =>
      partialX_eq_fderiv ((hw.contDiffAt (hV.mem_nhds hpm)).differentiableAt (by simp)) a
  have hlhs : partialX a (partialY b w) x y =
      fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, y) (Pi.single a 1, 0) (0, Pi.single b 1) := by
    rw [partialX_eq_fderiv
        (((contDiffOn_partialY hV hw b).contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)) a,
      hpy.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hrhs : partialY b (partialX a w) x y =
      fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, y) (0, Pi.single b 1) (Pi.single a 1, 0) := by
    rw [partialY_eq_fderiv
        (((contDiffOn_partialX hV hw a).contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)) b,
      hpx.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hlhs, hrhs]
  exact (hat.isSymmSndFDerivAt (by simp)).eq _ _

private theorem partialX_partialX_comm {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x y : ι → ℝ} (hp : (x, y) ∈ V)
    (a b : ι) :
    partialX a (partialX b w) x y = partialX b (partialX a w) x y := by
  have hat : ContDiffAt ℝ ∞ (fun z => w z y) x :=
    (hw.contDiffAt (hV.mem_nhds hp)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z => w z y)) x :=
    (hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ u v : ι, partialX u (partialX v w) x y =
      fderiv ℝ (fderiv ℝ (fun z => w z y)) x (Pi.single u 1) (Pi.single v 1) := by
    intro u v
    have h1 : (fun z => partialX v w z y) = fun z => fderiv ℝ (fun t => w t y) z (Pi.single v 1) :=
      rfl
    rw [partialX, h1, pd, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hat.isSymmSndFDerivAt (by simp)).eq _ _

private theorem partialY_partialY_comm {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x y : ι → ℝ} (hp : (x, y) ∈ V)
    (a b : ι) :
    partialY a (partialY b w) x y = partialY b (partialY a w) x y := by
  have hat : ContDiffAt ℝ ∞ (fun z => w x z) y :=
    (hw.contDiffAt (hV.mem_nhds hp)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z => w x z)) y :=
    (hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ u v : ι, partialY u (partialY v w) x y =
      fderiv ℝ (fderiv ℝ (fun z => w x z)) y (Pi.single u 1) (Pi.single v 1) := by
    intro u v
    have h1 : (fun z => partialY v w x z) = fun z => fderiv ℝ (fun t => w x t) z (Pi.single v 1) :=
      rfl
    rw [partialY, h1, pd, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hat.isSymmSndFDerivAt (by simp)).eq _ _

private theorem partialY_partialX_partialY_comm {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x y : ι → ℝ} (hp : (x, y) ∈ V)
    (a b c : ι) :
    partialY a (partialX b (partialY c w)) x y = partialY c (partialX b (partialY a w)) x y := by
  rw [partialY_congr_on hV (fun p hpm => partialX_partialY_comm hV hw hpm b c) hp a,
    partialY_partialY_comm hV (contDiffOn_partialX hV hw b) hp a c,
    partialY_congr_on hV (fun p hpm => (partialX_partialY_comm hV hw hpm b a).symm) hp c]

private theorem partialY_partialX_partialX_eq {V : Set ((ι → ℝ) × (ι → ℝ))}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ} (hV : IsOpen V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x y : ι → ℝ} (hp : (x, y) ∈ V)
    (e a b : ι) :
    partialY e (partialX a (partialX b w)) x y = partialX a (partialX b (partialY e w)) x y := by
  rw [← partialX_partialY_comm hV (contDiffOn_partialX hV hw b) hp a e,
    partialX_congr_on hV (fun p hpm => (partialX_partialY_comm hV hw hpm b e).symm) hp a]

private theorem divergence_half_add {U : Set (ι → ℝ)} {g A B : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hA : Smooth U A) (hB : Smooth U B)
    {x : ι → ℝ} (hx : x ∈ U) (e : ι) :
    divergence g (fun y => (1 / 2 : ℝ) • (A y + B y)) e x =
      1 / 2 * (divergence g A e x + divergence g B e x) := by
  have hrA : Smooth U (raise g A) := hg.smooth_inv.mul hA
  have hrB : Smooth U (raise g B) := hg.smooth_inv.mul hB
  have hraise : ∀ y, raise g (fun z => (1 / 2 : ℝ) • (A z + B z)) y =
      (1 / 2 : ℝ) • (raise g A y + raise g B y) := fun y => by
    simp only [raise, Matrix.mul_smul, Matrix.mul_add]
  have hd : ∀ d, pd d (fun y => raise g (fun z => (1 / 2 : ℝ) • (A z + B z)) y d e) x =
      1 / 2 * (pd d (fun y => raise g A y d e) x + pd d (fun y => raise g B y d e) x) := by
    intro d
    have hdA := hrA.apply_differentiableAt hg.isOpen hx d e
    have hdB := hrB.apply_differentiableAt hg.isOpen hx d e
    rw [← pd_add hdA hdB, ← pd_const_mul (1 / 2) (hdA.fun_add hdB)]
    exact pd_congr hg.isOpen (fun y _ => by rw [hraise y]; rfl) hx d
  unfold divergence
  rw [Finset.sum_congr rfl fun d _ => hd d]
  simp only [hraise, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add,
    mul_left_comm _ (1 / 2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem divergence_diag_biscalar {U : Set (ι → ℝ)} {V : Set ((ι → ℝ) × (ι → ℝ))}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {F : ι → ι → (ι → ℝ) → (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hV : IsOpen V) (hdiag : ∀ y ∈ U, (y, y) ∈ V)
    (hF : ∀ a b, ContDiffOn ℝ ∞ (Function.uncurry (F a b)) V)
    {x : ι → ℝ} (hx : x ∈ U) (e : ι) :
    divergence g (fun y => Matrix.of fun a b => F a b y y) e x =
      ∑ d, ∑ a, (g x)⁻¹ d a *
        (partialX d (F a e) x x + partialY d (F a e) x x -
          ∑ c, christoffel g c d a x * F c e x x) -
        ∑ d, ∑ f, christoffel g f d e x * (∑ a, (g x)⁻¹ d a * F a f x x) := by
  have hFd : ∀ a b, ContDiffOn ℝ ∞ (fun y => F a b y y) U := fun a b =>
    contDiffOn_diag hdiag (hF a b)
  have hraise : ∀ y d f, raise g (fun z => Matrix.of fun a b => F a b z z) y d f =
      ∑ a, (g y)⁻¹ d a * F a f y y := fun _ _ _ => rfl
  have hd_term : ∀ d, pd d (fun y => raise g (fun z => Matrix.of fun a b => F a b z z) y d e) x =
      ∑ a, (pd d (fun y => (g y)⁻¹ d a) x * F a e x x +
        (g x)⁻¹ d a * (partialX d (F a e) x x + partialY d (F a e) x x)) := by
    intro d
    rw [pd_congr hg.isOpen (fun y _ => hraise y d e) hx d,
      pd_sum Finset.univ fun a _ =>
        (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a).fun_mul
          (differentiableAt_of_smoothOn hg.isOpen (hFd a e) hx)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd_mul (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a)
        (differentiableAt_of_smoothOn hg.isOpen (hFd a e) hx),
      pd_diag_eq (((hF a e).contDiffAt (hV.mem_nhds (hdiag x hx))).differentiableAt (by simp)) d]
  have hpart1 : ∑ d, ∑ a, (∑ k, christoffel g d d k x * (g x)⁻¹ k a) * F a e x x =
      ∑ d, ∑ f, christoffel g d d f x * (∑ a, (g x)⁻¹ f a * F a e x x) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => by ring
  have hpart2 : ∑ d, ∑ a, (∑ k, (g x)⁻¹ d k * christoffel g a d k x) * F a e x x =
      ∑ d, ∑ a, (g x)⁻¹ d a * ∑ c, christoffel g c d a x * F c e x x := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  unfold divergence
  rw [Finset.sum_congr rfl fun d _ => hd_term d]
  simp only [hraise, mpd_inv_apply hg hx, sub_mul, neg_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hpart1, hpart2]
  ring

private theorem partialY_kleinGordonX {V : Set ((ι → ℝ) × (ι → ℝ))}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {m : ℝ} {w : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hV : IsOpen V) (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V)
    {x : ι → ℝ} (hx : (x, x) ∈ V) (e : ι) :
    partialY e (kleinGordonX g m w) x x =
      (∑ d, ∑ a, (g x)⁻¹ d a *
        (partialX d (partialX a (partialY e w)) x x -
          ∑ c, christoffel g c d a x * partialX c (partialY e w) x x)) -
        m ^ 2 * partialY e w x x := by
  have hdx : ∀ c, DifferentiableAt ℝ (fun z => partialX c w x z) x := fun c =>
    differentiableAt_sliceY hV (contDiffOn_partialX hV hw c) hx
  have hdxx : ∀ a b, DifferentiableAt ℝ (fun z => partialX a (partialX b w) x z) x := fun a b =>
    differentiableAt_sliceY hV (contDiffOn_partialX hV (contDiffOn_partialX hV hw b) a) hx
  have hinner : ∀ d a, DifferentiableAt ℝ (fun z =>
      (g x)⁻¹ d a * (partialX d (partialX a w) x z -
        ∑ c, christoffel g c d a x * partialX c w x z)) x := fun d a =>
    ((hdxx d a).fun_sub (DifferentiableAt.fun_sum fun c _ => (hdx c).const_mul _)).const_mul _
  have hbox : DifferentiableAt ℝ (fun z => covariantDalembertian g (fun u => w u z) x) x :=
    DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun a _ => hinner d a
  have hdw : DifferentiableAt ℝ (fun z => w x z) x := differentiableAt_sliceY hV hw hx
  change pd e (fun z => covariantDalembertian g (fun u => w u z) x - m ^ 2 * w x z) x = _
  rw [pd_sub hbox (hdw.const_mul (m ^ 2)), pd_const_mul (m ^ 2) hdw]
  congr 1
  change pd e (fun z => ∑ d, ∑ a, (g x)⁻¹ d a *
      (partialX d (partialX a w) x z -
        ∑ c, christoffel g c d a x * partialX c w x z)) x = _
  rw [pd_sum Finset.univ fun d _ => DifferentiableAt.fun_sum fun a _ => hinner d a]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_sum Finset.univ fun a _ => hinner d a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_const_mul _ ((hdxx d a).fun_sub (DifferentiableAt.fun_sum fun c _ => (hdx c).const_mul _)),
    pd_sub (hdxx d a) (DifferentiableAt.fun_sum fun c _ => (hdx c).const_mul _),
    pd_sum Finset.univ fun c _ => (hdx c).const_mul _]
  congr 1
  change partialY e (partialX d (partialX a w)) x x -
      ∑ c, pd e (fun z => christoffel g c d a x * partialX c w x z) x = _
  rw [partialY_partialX_partialX_eq hV hw hx e d a]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pd_const_mul _ (hdx c)]
  change christoffel g c d a x * partialY e (partialX c w) x x = _
  rw [← partialX_partialY_comm hV hw hx c e]

private theorem partialX_kleinGordonY {V : Set ((ι → ℝ) × (ι → ℝ))}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {m : ℝ} {w : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hV : IsOpen V) (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V)
    {x : ι → ℝ} (hx : (x, x) ∈ V) (e : ι) :
    partialX e (kleinGordonY g m w) x x =
      (∑ d, ∑ a, (g x)⁻¹ d a *
        (partialY d (partialX e (partialY a w)) x x -
          ∑ c, christoffel g c d a x * partialX e (partialY c w) x x)) -
        m ^ 2 * partialX e w x x := by
  have hdy : ∀ c, DifferentiableAt ℝ (fun z => partialY c w z x) x := fun c =>
    differentiableAt_sliceX hV (contDiffOn_partialY hV hw c) hx
  have hdyy : ∀ a b, DifferentiableAt ℝ (fun z => partialY a (partialY b w) z x) x := fun a b =>
    differentiableAt_sliceX hV (contDiffOn_partialY hV (contDiffOn_partialY hV hw b) a) hx
  have hinner : ∀ d a, DifferentiableAt ℝ (fun z =>
      (g x)⁻¹ d a * (partialY d (partialY a w) z x -
        ∑ c, christoffel g c d a x * partialY c w z x)) x := fun d a =>
    ((hdyy d a).fun_sub (DifferentiableAt.fun_sum fun c _ => (hdy c).const_mul _)).const_mul _
  have hbox : DifferentiableAt ℝ (fun z => covariantDalembertian g (fun u => w z u) x) x :=
    DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun a _ => hinner d a
  have hdw : DifferentiableAt ℝ (fun z => w z x) x := differentiableAt_sliceX hV hw hx
  change pd e (fun z => covariantDalembertian g (fun u => w z u) x - m ^ 2 * w z x) x = _
  rw [pd_sub hbox (hdw.const_mul (m ^ 2)), pd_const_mul (m ^ 2) hdw]
  congr 1
  change pd e (fun z => ∑ d, ∑ a, (g x)⁻¹ d a *
      (partialY d (partialY a w) z x -
        ∑ c, christoffel g c d a x * partialY c w z x)) x = _
  rw [pd_sum Finset.univ fun d _ => DifferentiableAt.fun_sum fun a _ => hinner d a]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_sum Finset.univ fun a _ => hinner d a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_const_mul _ ((hdyy d a).fun_sub (DifferentiableAt.fun_sum fun c _ => (hdy c).const_mul _)),
    pd_sub (hdyy d a) (DifferentiableAt.fun_sum fun c _ => (hdy c).const_mul _),
    pd_sum Finset.univ fun c _ => (hdy c).const_mul _]
  congr 1
  change partialX e (partialY d (partialY a w)) x x -
      ∑ c, pd e (fun z => christoffel g c d a x * partialY c w z x) x = _
  rw [partialX_partialY_comm hV (contDiffOn_partialY hV hw a) hx e d]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pd_const_mul _ (hdy c)]
  rfl

private theorem pd_pointSplit_trace_part {U : Set (ι → ℝ)} {V : Set ((ι → ℝ) × (ι → ℝ))}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {m : ℝ} {w : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hV : IsOpen V) (hdiag : ∀ y ∈ U, (y, y) ∈ V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) {x : ι → ℝ} (hx : x ∈ U) (e : ι) :
    pd e (fun y => 1 / 2 *
        ((∑ c, ∑ d, (g y)⁻¹ c d * partialX c (partialY d w) y y) + m ^ 2 * w y y)) x =
      1 / 2 *
        ((∑ d, ∑ a, (g x)⁻¹ d a * partialX d (partialX e (partialY a w)) x x +
          ∑ d, ∑ a, (g x)⁻¹ d a * partialY d (partialX a (partialY e w)) x x) -
          (∑ d, ∑ f, christoffel g f d e x * (∑ a, (g x)⁻¹ d a * partialX f (partialY a w) x x) +
           ∑ d, ∑ f, christoffel g f d e x * (∑ a, (g x)⁻¹ d a * partialX a (partialY f w) x x)) +
          m ^ 2 * (partialX e w x x + partialY e w x x)) := by
  have hxy : ∀ c d, ContDiffOn ℝ ∞ (Function.uncurry (partialX c (partialY d w))) V := fun c d =>
    contDiffOn_partialX hV (contDiffOn_partialY hV hw d) c
  have hdx : ∀ c d, DifferentiableAt ℝ (fun y => partialX c (partialY d w) y y) x := fun c d =>
    differentiableAt_of_smoothOn hg.isOpen (contDiffOn_diag hdiag (hxy c d)) hx
  have htr_inner : ∀ c, DifferentiableAt ℝ
      (fun y => ∑ d, (g y)⁻¹ c d * partialX c (partialY d w) y y) x := fun c =>
    DifferentiableAt.fun_sum fun d _ =>
      (hg.smooth_inv.apply_differentiableAt hg.isOpen hx c d).fun_mul (hdx c d)
  have htr : DifferentiableAt ℝ
      (fun y => ∑ c, ∑ d, (g y)⁻¹ c d * partialX c (partialY d w) y y) x :=
    DifferentiableAt.fun_sum fun c _ => htr_inner c
  have hwd : DifferentiableAt ℝ (fun y => w y y) x :=
    differentiableAt_of_smoothOn hg.isOpen (contDiffOn_diag hdiag hw) hx
  rw [pd_const_mul (1 / 2) (htr.fun_add (hwd.const_mul (m ^ 2))),
    pd_add htr (hwd.const_mul (m ^ 2)), pd_const_mul (m ^ 2) hwd,
    pd_diag_eq ((hw.contDiffAt (hV.mem_nhds (hdiag x hx))).differentiableAt (by simp)) e,
    pd_sum Finset.univ fun c _ => htr_inner c]
  have hterm : ∀ c, pd e (fun y => ∑ d, (g y)⁻¹ c d * partialX c (partialY d w) y y) x =
      ∑ d, (pd e (fun y => (g y)⁻¹ c d) x * partialX c (partialY d w) x x +
        (g x)⁻¹ c d * (partialX e (partialX c (partialY d w)) x x +
          partialY e (partialX c (partialY d w)) x x)) := by
    intro c
    rw [pd_sum Finset.univ fun d _ =>
      (hg.smooth_inv.apply_differentiableAt hg.isOpen hx c d).fun_mul (hdx c d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pd_mul (hg.smooth_inv.apply_differentiableAt hg.isOpen hx c d) (hdx c d),
      pd_diag_eq (((hxy c d).contDiffAt (hV.mem_nhds (hdiag x hx))).differentiableAt (by simp)) e]
  simp only [hterm, Finset.sum_add_distrib, mul_add]
  have hinv_part : ∑ c, ∑ d, pd e (fun y => (g y)⁻¹ c d) x * partialX c (partialY d w) x x =
      -(∑ d, ∑ f, christoffel g f d e x * (∑ a, (g x)⁻¹ d a * partialX f (partialY a w) x x) +
        ∑ d, ∑ f, christoffel g f d e x * (∑ a, (g x)⁻¹ d a * partialX a (partialY f w) x x)) := by
    simp only [mpd_inv_apply hg hx, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    have h1 : ∑ c, ∑ d, (∑ k, christoffel g c e k x * (g x)⁻¹ k d) *
          partialX c (partialY d w) x x =
        ∑ d, ∑ f, christoffel g f d e x *
          (∑ a, (g x)⁻¹ d a * partialX f (partialY a w) x x) := by
      calc ∑ c, ∑ d, (∑ k, christoffel g c e k x * (g x)⁻¹ k d) *
              partialX c (partialY d w) x x
          = ∑ c, ∑ k, christoffel g c e k x *
              (∑ d, (g x)⁻¹ k d * partialX c (partialY d w) x x) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by ring
        _ = ∑ k, ∑ c, christoffel g c k e x *
              (∑ a, (g x)⁻¹ k a * partialX c (partialY a w) x x) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by
              rw [hg.christoffel_symm hx c e k]
    have h2 : ∑ c, ∑ d, (∑ k, (g x)⁻¹ c k * christoffel g d e k x) *
          partialX c (partialY d w) x x =
        ∑ d, ∑ f, christoffel g f d e x *
          (∑ a, (g x)⁻¹ d a * partialX a (partialY f w) x x) := by
      rw [Finset.sum_comm]
      calc ∑ d, ∑ c, (∑ k, (g x)⁻¹ c k * christoffel g d e k x) *
              partialX c (partialY d w) x x
          = ∑ d, ∑ k, christoffel g d e k x *
              (∑ c, (g x)⁻¹ k c * partialX c (partialY d w) x x) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by
              rw [inv_symm_apply hg hx c k]; ring
        _ = ∑ k, ∑ d, christoffel g d k e x *
              (∑ a, (g x)⁻¹ k a * partialX a (partialY d w) x x) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by
              rw [hg.christoffel_symm hx d e k]
    rw [h1, h2]
    ring
  have hhess1 : ∑ c, ∑ d, (g x)⁻¹ c d * partialX e (partialX c (partialY d w)) x x =
      ∑ d, ∑ a, (g x)⁻¹ d a * partialX d (partialX e (partialY a w)) x x :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [partialX_partialX_comm hV (contDiffOn_partialY hV hw d) (hdiag x hx) e c]
  have hhess2 : ∑ c, ∑ d, (g x)⁻¹ c d * partialY e (partialX c (partialY d w)) x x =
      ∑ d, ∑ a, (g x)⁻¹ d a * partialY d (partialX a (partialY e w)) x x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    rw [inv_symm_apply hg hx a d, partialY_partialX_partialY_comm hV hw (hdiag x hx) e a d]
  rw [hinv_part, hhess1, hhess2]
  ring

private theorem partialX_kleinGordonY_eq_partialY_kleinGordonX_of_symm
    {g : (ι → ℝ) → Matrix ι ι ℝ} {m : ℝ} {w : (ι → ℝ) → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hsym : ∀ᶠ p : (ι → ℝ) × (ι → ℝ) in 𝓝 (x, x), w p.1 p.2 = w p.2 p.1) (e : ι) :
    partialX e (kleinGordonY g m w) x x = partialY e (kleinGordonX g m w) x x := by
  rw [Filter.Eventually, mem_nhds_prod_iff] at hsym
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := hsym
  obtain ⟨O, hO_sub, hO_open, hxO⟩ := mem_nhds_iff.1 (Filter.inter_mem hs₁ hs₂)
  have hO_sym : ∀ u ∈ O, ∀ v ∈ O, w u v = w v u := fun u hu v hv =>
    hsub (show (u, v) ∈ s₁ ×ˢ s₂ from ⟨(hO_sub hu).1, (hO_sub hv).2⟩)
  have hkg : ∀ u ∈ O, kleinGordonY g m w u x = kleinGordonX g m w x u := by
    intro u hu
    have hpd1 : ∀ b, ∀ y ∈ O, pd b (fun z => w u z) y = pd b (fun z => w z u) y := fun b y hy =>
      pd_congr hO_open (fun z hz => hO_sym u hu z hz) hy b
    have hpd2 : ∀ a b, pd a (pd b (fun z => w u z)) x = pd a (pd b (fun z => w z u)) x :=
      fun a b => pd_congr hO_open (fun y hy => hpd1 b y hy) hxO a
    unfold kleinGordonY kleinGordonX covariantDalembertian
    rw [hO_sym u hu x hxO]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hpd2 a b]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpd1 c x hxO]
  exact pd_congr hO_open hkg hxO e

theorem pointSplit_stressEnergy_divergence_and_conservation
    {U : Set (ι → ℝ)} {V : Set ((ι → ℝ) × (ι → ℝ))}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {m : ℝ}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U)
    (hV : IsOpen V) (hdiag : ∀ x ∈ U, (x, x) ∈ V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) :
    Smooth U (pointSplitStressEnergy g m w) ∧
    (∀ x ∈ U, (pointSplitStressEnergy g m w x)ᵀ = pointSplitStressEnergy g m w x) ∧
    (∀ x ∈ U, ∀ e : ι,
      divergence g (pointSplitStressEnergy g m w) e x =
        1 / 2 * (partialY e (kleinGordonX g m w) x x +
          partialX e (kleinGordonY g m w) x x)) ∧
    (∀ x ∈ U, (∀ᶠ p : (ι → ℝ) × (ι → ℝ) in 𝓝 (x, x), w p.1 p.2 = w p.2 p.1) →
      (∀ e : ι, divergence g (pointSplitStressEnergy g m w) e x =
        partialY e (kleinGordonX g m w) x x) ∧
      ((∀ᶠ y in 𝓝 x, kleinGordonX g m w x y = 0) →
        ∀ e : ι, divergence g (pointSplitStressEnergy g m w) e x = 0)) := by
  have hxy : ∀ a b, ContDiffOn ℝ ∞ (Function.uncurry (partialX a (partialY b w))) V := fun a b =>
    contDiffOn_partialX hV (contDiffOn_partialY hV hw b) a
  have hxy_diag : ∀ a b, ContDiffOn ℝ ∞ (fun x => partialX a (partialY b w) x x) U := fun a b =>
    contDiffOn_diag hdiag (hxy a b)
  have hK : ContDiffOn ℝ ∞ (fun y => 1 / 2 *
      ((∑ c, ∑ d, (g y)⁻¹ c d * partialX c (partialY d w) y y) + m ^ 2 * w y y)) U :=
    contDiffOn_const.mul
      ((ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ =>
        (hg.smooth_inv c d).mul (hxy_diag c d)).add
        (contDiffOn_const.mul (contDiffOn_diag hdiag hw)))
  have hSmooth : Smooth U (pointSplitStressEnergy g m w) := fun a b => by
    have heq : (fun x => pointSplitStressEnergy g m w x a b) =
        fun x => 1 / 2 * (partialX a (partialY b w) x x + partialX b (partialY a w) x x) -
          (1 / 2 * ((∑ c, ∑ d, (g x)⁻¹ c d * partialX c (partialY d w) x x) + m ^ 2 * w x x)) *
            g x a b := by
      ext x
      simp only [pointSplitStressEnergy, Matrix.of_apply]
      ring
    rw [heq]
    exact (contDiffOn_const.mul ((hxy_diag a b).add (hxy_diag b a))).sub (hK.mul (hg.smooth a b))
  have hSymm : ∀ x ∈ U, (pointSplitStressEnergy g m w x)ᵀ = pointSplitStressEnergy g m w x := by
    intro x hx
    ext a b
    simp only [Matrix.transpose_apply, pointSplitStressEnergy, Matrix.of_apply]
    rw [hg.symm_apply hx b a]
    ring
  have hDiv : ∀ x ∈ U, ∀ e : ι,
      divergence g (pointSplitStressEnergy g m w) e x =
        1 / 2 * (partialY e (kleinGordonX g m w) x x +
          partialX e (kleinGordonY g m w) x x) := by
    intro x hx e
    set A₁ : (ι → ℝ) → Matrix ι ι ℝ :=
      fun y => Matrix.of fun a b => partialX a (partialY b w) y y
    set A₂ : (ι → ℝ) → Matrix ι ι ℝ :=
      fun y => Matrix.of fun a b => partialX b (partialY a w) y y
    set K : (ι → ℝ) → ℝ :=
      fun y => 1 / 2 * ((∑ c, ∑ d, (g y)⁻¹ c d * partialX c (partialY d w) y y) + m ^ 2 * w y y)
    have hA₁s : Smooth U A₁ := fun a b => hxy_diag a b
    have hA₂s : Smooth U A₂ := fun a b => hxy_diag b a
    have hSs : Smooth U (fun y => (1 / 2 : ℝ) • (A₁ y + A₂ y)) := fun a b =>
      contDiffOn_const.mul ((hA₁s a b).add (hA₂s a b))
    have hKgs : Smooth U (fun y => K y • g y) := fun a b => hK.mul (hg.smooth a b)
    have hT_eq : pointSplitStressEnergy g m w =
        fun y => (1 / 2 : ℝ) • (A₁ y + A₂ y) - K y • g y := by
      ext y a b
      simp only [pointSplitStressEnergy, A₁, A₂, K, Matrix.of_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have hdivA₁ := divergence_diag_biscalar hg hV hdiag hxy hx e
    have hdivA₂ := divergence_diag_biscalar hg hV hdiag (fun a b => hxy b a) hx e
    have hpdK := pd_pointSplit_trace_part (m := m) hg hV hdiag hw hx e
    have hkgX := partialY_kleinGordonX (g := g) (m := m) hV hw (hdiag x hx) e
    have hkgY := partialX_kleinGordonY (g := g) (m := m) hV hw (hdiag x hx) e
    rw [hT_eq, divergence_sub hg hSs hKgs hx e, divergence_half_add hg hA₁s hA₂s hx e,
      divergence_smul_metric hg hx (f := K) e]
    change 1 / 2 * (divergence g (fun y => Matrix.of fun a b => partialX a (partialY b w) y y) e x +
        divergence g (fun y => Matrix.of fun a b => partialX b (partialY a w) y y) e x) -
      pd e K x = _
    rw [hdivA₁, hdivA₂, hpdK, hkgX, hkgY]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  refine ⟨hSmooth, hSymm, hDiv, fun x hx hsym => ?_⟩
  have hcons_sym : ∀ e : ι,
      divergence g (pointSplitStressEnergy g m w) e x = partialY e (kleinGordonX g m w) x x := by
    intro e
    rw [hDiv x hx e, partialX_kleinGordonY_eq_partialY_kleinGordonX_of_symm hsym e]
    ring
  refine ⟨hcons_sym, fun hkg e => ?_⟩
  rw [hcons_sym e]
  have heq : (fun y => kleinGordonX g m w x y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := hkg
  rw [partialY, pd, heq.fderiv_eq]
  simp

omit [Fintype ι] in
private theorem pd_const_mul_uncond (c : ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) (a : ι) :
    pd a (fun z => c * φ z) x = c * pd a φ x := by
  by_cases hc : c = 0
  · subst hc
    simp [pd]
  · by_cases hφ : DifferentiableAt ℝ φ x
    · rw [pd, pd]
      change (fderiv ℝ (c • φ) x) (Pi.single a 1) = c * (fderiv ℝ φ x) (Pi.single a 1)
      rw [fderiv_const_smul hφ c]
      rfl
    · have hnot : ¬ DifferentiableAt ℝ (fun z => c * φ z) x := by
        intro h
        apply hφ
        have h' := h.const_smul c⁻¹
        have heq : (c⁻¹ • fun z => c * φ z) = φ := by
          ext z
          change c⁻¹ * (c * φ z) = φ z
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rwa [heq] at h'
      rw [pd, pd, fderiv_zero_of_not_differentiableAt hnot,
        fderiv_zero_of_not_differentiableAt hφ]
      simp

omit [Fintype ι] in
private theorem pd_mul_const_uncond (φ : (ι → ℝ) → ℝ) (c : ℝ) (x : ι → ℝ) (a : ι) :
    pd a (fun z => φ z * c) x = pd a φ x * c := by
  have heq : (fun z => φ z * c) = fun z => c * φ z := by ext z; ring
  rw [heq, pd_const_mul_uncond, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem pd_coord_comp4 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k c : Fin 4)
    (x : Fin 4 → ℝ) :
    pd c (fun z : Fin 4 → ℝ => ψ (z k)) x = if c = k then deriv ψ (x k) else 0 := by
  have hproj : HasFDerivAt (fun z : Fin 4 → ℝ => z k)
      (ContinuousLinearMap.proj k : (Fin 4 → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj k : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [pd_comp_real hψ hproj.differentiableAt c, pd, hproj.fderiv]
  change deriv ψ (x k) * (Pi.single c (1 : ℝ) : Fin 4 → ℝ) k = _
  by_cases h : c = k
  · subst h; simp
  · simp [h]

omit [Fintype ι] [DecidableEq ι] in
private theorem pd_prod01 {E C : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (hC : ContDiff ℝ ∞ C)
    (c : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) x =
      (if c = 0 then deriv E (x 0) else 0) * C (x 1) +
        E (x 0) * (if c = 1 then deriv C (x 1) else 0) := by
  have hdE : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => E (z 0)) x :=
    (hE.comp (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).differentiable
      (by simp) x
  have hdC : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => C (z 1)) x :=
    (hC.comp (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).differentiable
      (by simp) x
  rw [pd_mul hdE hdC, pd_coord_comp4 hE 0 c x, pd_coord_comp4 hC 1 c x]

omit [Fintype ι] [DecidableEq ι] in
private theorem covariantDalembertian_expFLRW1_prod01 {E C : ℝ → ℝ}
    (hE : ContDiff ℝ ∞ E) (hC : ContDiff ℝ ∞ C) (x : Fin 4 → ℝ) :
    covariantDalembertian (expFLRW 1) (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) x =
      Real.exp (-(2 * x 0)) *
        (-(deriv (deriv E) (x 0) + 2 * deriv E (x 0)) * C (x 1) +
          E (x 0) * deriv (deriv C) (x 1)) := by
  have hpd : ∀ b : Fin 4, pd b (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) =
      fun z => (if b = 0 then deriv E (z 0) else 0) * C (z 1) +
        E (z 0) * (if b = 1 then deriv C (z 1) else 0) := fun b => by
    ext z; exact pd_prod01 hE hC b z
  have hpd0 : pd 0 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) =
      fun z => deriv E (z 0) * C (z 1) := by
    ext z; rw [hpd 0]; simp
  have hpd1 : pd 1 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) =
      fun z => E (z 0) * deriv C (z 1) := by
    ext z; rw [hpd 1]; simp
  have hpd2 : pd 2 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) = fun _ => 0 := by
    ext z; rw [hpd 2]; simp
  have hpd3 : pd 3 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) = fun _ => 0 := by
    ext z; rw [hpd 3]; simp
  have h00 : pd 0 (pd 0 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1))) x =
      deriv (deriv E) (x 0) * C (x 1) := by
    rw [hpd0, pd_prod01 (contDiff_deriv_infty hE) hC 0 x]; simp
  have h11 : pd 1 (pd 1 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1))) x =
      E (x 0) * deriv (deriv C) (x 1) := by
    rw [hpd1, pd_prod01 hE (contDiff_deriv_infty hC) 1 x]; simp
  have h22 : pd 2 (pd 2 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1))) x = 0 := by
    rw [hpd2, pd_const]
  have h33 : pd 3 (pd 3 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1))) x = 0 := by
    rw [hpd3, pd_const]
  have hchr : ∀ a : Fin 4, ∑ c : Fin 4, expFLRWChristoffel 1 c a a *
      pd c (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) x = deriv E (x 0) * C (x 1) := by
    intro a
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [hpd0]
      unfold expFLRWChristoffel minkowskiDiag
      by_cases ha : a = 0 <;> simp [ha]
    · intro c _ hc
      unfold expFLRWChristoffel minkowskiDiag
      by_cases ha : a = 0 <;> simp [ha, hc]
    · simp
  unfold covariantDalembertian
  rw [expFLRW_inv]
  simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
    christoffel_expFLRW]
  have hdiag : ∀ a : Fin 4, ∑ b : Fin 4,
      Real.exp (-(2 * 1 * x 0)) * minkowskiDiag a b *
        (pd a (pd b (fun z => E (z 0) * C (z 1))) x -
          ∑ c : Fin 4, expFLRWChristoffel 1 c a b * pd c (fun z => E (z 0) * C (z 1)) x) =
      Real.exp (-(2 * x 0)) * minkowskiDiag a a *
        (pd a (pd a (fun z => E (z 0) * C (z 1))) x - deriv E (x 0) * C (x 1)) := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [hchr a]; simp only [mul_one]
    · intro b _ hba; simp [minkowskiDiag, Ne.symm hba]
    · simp
  rw [Finset.sum_congr rfl fun a _ => hdiag a]
  simp only [Fin.sum_univ_four, h00, h11, h22, h33, minkowskiDiag]
  norm_num
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem curved_4d_witness_T00 (x : Fin 4 → ℝ) :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let w : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ :=
      fun u v => Real.exp (-(u 0 + v 0)) * Real.cos (u 1 - v 1)
    pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) ∧
    pointSplitStressEnergy g 0 w x 0 0 ≠ 0 := by
  intro g w
  have hpy : ∀ b : Fin 4, ∀ u v : Fin 4 → ℝ,
      partialY b w u v =
        (if b = 0 then -Real.exp (-(u 0 + v 0)) else 0) * Real.cos (u 1 - v 1) +
          Real.exp (-(u 0 + v 0)) * (if b = 1 then Real.sin (u 1 - v 1) else 0) := by
    intro b u v
    let E : ℝ → ℝ := fun t => Real.exp (-(u 0 + t))
    let C : ℝ → ℝ := fun s => Real.cos (u 1 - s)
    have hE : ContDiff ℝ ∞ E := Real.contDiff_exp.comp (contDiff_const.add contDiff_id).neg
    have hC : ContDiff ℝ ∞ C := Real.contDiff_cos.comp (contDiff_const.sub contDiff_id)
    have hdE : deriv E (v 0) = -Real.exp (-(u 0 + v 0)) := by
      have h1 : HasDerivAt (fun t => -(u 0 + t)) (-1) (v 0) :=
        ((hasDerivAt_id (v 0)).const_add (u 0)).neg
      dsimp only [E]
      rw [h1.exp.deriv]
      ring
    have hdC : deriv C (v 1) = Real.sin (u 1 - v 1) := by
      have h1 : HasDerivAt (fun s => u 1 - s) (-1) (v 1) := by
        have h0 := (hasDerivAt_const (v 1) (u 1)).fun_sub (hasDerivAt_id (v 1))
        simpa using h0
      have h2 := (Real.hasDerivAt_cos (u 1 - v 1)).comp (v 1) h1
      change deriv (Real.cos ∘ fun s => u 1 - s) (v 1) = _
      rw [h2.deriv]
      ring
    change pd b (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) v = _
    rw [pd_prod01 hE hC b v, hdE, hdC]
  have hpxy00 : partialX 0 (partialY 0 w) x x = Real.exp (-(2 * x 0)) := by
    have hfun : (fun z => partialY 0 w z x) =
        fun z => (-Real.exp (-(z 0 + x 0))) * Real.cos (z 1 - x 1) := by
      ext z; rw [hpy 0 z x]; simp
    let E : ℝ → ℝ := fun t => -Real.exp (-(t + x 0))
    let C : ℝ → ℝ := fun s => Real.cos (s - x 1)
    have hE : ContDiff ℝ ∞ E :=
      (Real.contDiff_exp.comp (contDiff_id.add contDiff_const).neg).neg
    have hC : ContDiff ℝ ∞ C := Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)
    have hdE : deriv E (x 0) = Real.exp (-(x 0 + x 0)) := by
      have h1 : HasDerivAt (fun t => -(t + x 0)) (-1) (x 0) :=
        ((hasDerivAt_id (x 0)).add_const (x 0)).neg
      dsimp only [E]
      rw [h1.exp.fun_neg.deriv]
      ring
    unfold partialX
    rw [hfun]
    change pd 0 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) x = _
    rw [pd_prod01 hE hC 0 x, hdE]
    simp [C, two_mul]
  have hpxy11 : partialX 1 (partialY 1 w) x x = Real.exp (-(2 * x 0)) := by
    have hfun : (fun z => partialY 1 w z x) =
        fun z => Real.exp (-(z 0 + x 0)) * Real.sin (z 1 - x 1) := by
      ext z; rw [hpy 1 z x]; simp
    let E : ℝ → ℝ := fun t => Real.exp (-(t + x 0))
    let S : ℝ → ℝ := fun s => Real.sin (s - x 1)
    have hE : ContDiff ℝ ∞ E := Real.contDiff_exp.comp (contDiff_id.add contDiff_const).neg
    have hS : ContDiff ℝ ∞ S := Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)
    have hdS : deriv S (x 1) = Real.cos (x 1 - x 1) := by
      have h1 : HasDerivAt (fun s => s - x 1) 1 (x 1) := (hasDerivAt_id (x 1)).sub_const (x 1)
      have h2 := HasDerivAt.comp (h := fun s => s - x 1) (x 1)
        (Real.hasDerivAt_sin (x 1 - x 1)) h1
      change deriv (Real.sin ∘ fun s => s - x 1) (x 1) = _
      rw [h2.deriv]
      ring
    unfold partialX
    rw [hfun]
    change pd 1 (fun z : Fin 4 → ℝ => E (z 0) * S (z 1)) x = _
    rw [pd_prod01 hE hS 1 x, hdS]
    simp [E, two_mul]
  have hpxy22 : partialX 2 (partialY 2 w) x x = 0 := by
    have hfun : (fun z => partialY 2 w z x) = fun _ => 0 := by
      ext z; rw [hpy 2 z x]; simp
    unfold partialX
    rw [hfun, pd_const]
  have hpxy33 : partialX 3 (partialY 3 w) x x = 0 := by
    have hfun : (fun z => partialY 3 w z x) = fun _ => 0 := by
      ext z; rw [hpy 3 z x]; simp
    unfold partialX
    rw [hfun, pd_const]
  have htr : ∑ c : Fin 4, ∑ d : Fin 4, (g x)⁻¹ c d * partialX c (partialY d w) x x = 0 := by
    have hdiag : ∀ c : Fin 4, ∑ d : Fin 4, (g x)⁻¹ c d * partialX c (partialY d w) x x =
        Real.exp (-(2 * 1 * x 0)) * minkowskiDiag c c * partialX c (partialY c w) x x := by
      intro c
      rw [expFLRW_inv]
      simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply]
      rw [Finset.sum_eq_single c]
      · intro d _ hdc; simp [minkowskiDiag, Ne.symm hdc]
      · simp
    simp only [hdiag, Fin.sum_univ_four, hpxy00, hpxy11, hpxy22, hpxy33, minkowskiDiag]
    norm_num
  have hval : pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) := by
    simp only [pointSplitStressEnergy, Matrix.of_apply, hpxy00, htr]
    ring
  exact ⟨hval, by rw [hval]; exact (Real.exp_pos _).ne'⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem curved_4d_nonproduct_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let w : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ :=
      fun x y => Real.exp (-(x 0 + y 0)) * Real.cos (x 1 - y 1)
    IsMetricOn g univ ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    ContDiffOn ℝ ∞ (Function.uncurry w) univ ∧
    (∀ x y : Fin 4 → ℝ, w x y = w y x) ∧
    (¬ ∃ φ ψ : (Fin 4 → ℝ) → ℝ, ∀ x y : Fin 4 → ℝ, w x y = φ x * ψ y) ∧
    (∀ x y : Fin 4 → ℝ, kleinGordonX g 0 w x y = 0) ∧
    (∀ x : Fin 4 → ℝ,
      pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) ∧
      pointSplitStressEnergy g 0 w x 0 0 ≠ 0) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4,
      divergence g (pointSplitStressEnergy g 0 w) e x = 0) ∧
    (∀ x : Fin 4 → ℝ,
      kleinGordonX g 1 w x x = -Real.exp (-(2 * x 0)) ∧
      kleinGordonX g 1 w x x ≠ 0 ∧
      divergence g (pointSplitStressEnergy g 1 w) 0 x = Real.exp (-(2 * x 0)) ∧
      divergence g (pointSplitStressEnergy g 1 w) 0 x ≠ 0) := by
  intro g w
  have hg : IsMetricOn g univ := expFLRW_isMetricOn 1
  have hR : ∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0 :=
    (expFLRW_curved_null_to_tensor_witness (d := 4) (by omega)
      (α := 1) (c := 1) one_ne_zero one_ne_zero).2.1
  have hw_smooth : ContDiffOn ℝ ∞ (Function.uncurry w) univ := by
    have hp1 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 0) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have hp2 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 0) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hq1 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 1) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have hq2 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 1) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
    exact ((Real.contDiff_exp.comp (hp1.add hp2).neg).mul
      (Real.contDiff_cos.comp (hq1.sub hq2))).contDiffOn
  have hw_sym : ∀ x y : Fin 4 → ℝ, w x y = w y x := by
    intro x y
    simp only [w, add_comm (x 0) (y 0)]
    rw [← Real.cos_neg, neg_sub]
  have hnonprod : ¬ ∃ φ ψ : (Fin 4 → ℝ) → ℝ, ∀ x y : Fin 4 → ℝ, w x y = φ x * ψ y := by
    rintro ⟨φ, ψ, h⟩
    let x₀ : Fin 4 → ℝ := 0
    let x₁ : Fin 4 → ℝ := Pi.single 1 (Real.pi / 2)
    have h00 : w x₀ x₀ = 1 := by simp [w, x₀]
    have h11 : w x₁ x₁ = 1 := by simp [w, x₁]
    have h01 : w x₀ x₁ = 0 := by simp [w, x₀, x₁, Real.cos_neg, Real.cos_pi_div_two]
    have h10 : w x₁ x₀ = 0 := by simp [w, x₀, x₁, Real.cos_pi_div_two]
    have hdet : w x₀ x₀ * w x₁ x₁ = w x₀ x₁ * w x₁ x₀ := by
      rw [h x₀ x₀, h x₁ x₁, h x₀ x₁, h x₁ x₀]; ring
    rw [h00, h11, h01, h10] at hdet
    norm_num at hdet
  have hbox0 : ∀ x y : Fin 4 → ℝ, covariantDalembertian g (fun z => w z y) x = 0 := by
    intro x y
    let E : ℝ → ℝ := fun t => Real.exp (-(t + y 0))
    let C : ℝ → ℝ := fun s => Real.cos (s - y 1)
    have hE : ContDiff ℝ ∞ E := Real.contDiff_exp.comp (contDiff_id.add contDiff_const).neg
    have hC : ContDiff ℝ ∞ C := Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)
    have hdE : ∀ t, deriv E t = -E t := fun t => by
      have h1 : HasDerivAt (fun u => -(u + y 0)) (-1) t := ((hasDerivAt_id t).add_const (y 0)).neg
      dsimp only [E]
      rw [h1.exp.deriv]
      ring
    have hddE : ∀ t, deriv (deriv E) t = E t := fun t => by
      have hfun : deriv E = fun u => -E u := funext hdE
      rw [hfun]
      have h1 : HasDerivAt (fun u => -(u + y 0)) (-1) t := ((hasDerivAt_id t).add_const (y 0)).neg
      dsimp only [E]
      rw [h1.exp.fun_neg.deriv]
      ring
    have hdC : ∀ s, deriv C s = -Real.sin (s - y 1) := fun s => by
      have h1 : HasDerivAt (fun u => u - y 1) 1 s := (hasDerivAt_id s).sub_const (y 1)
      have h2 := (Real.hasDerivAt_cos (s - y 1)).comp s h1
      change deriv (Real.cos ∘ fun u => u - y 1) s = _
      rw [h2.deriv]
      ring
    have hddC : ∀ s, deriv (deriv C) s = -C s := fun s => by
      have hfun : deriv C = fun u => -Real.sin (u - y 1) := funext hdC
      rw [hfun]
      have h1 : HasDerivAt (fun u => u - y 1) 1 s := (hasDerivAt_id s).sub_const (y 1)
      have h2 := ((Real.hasDerivAt_sin (s - y 1)).comp s h1).fun_neg
      change deriv (fun u => -(Real.sin ∘ fun t => t - y 1) u) s = _
      rw [h2.deriv]
      dsimp only [C]
      ring
    change covariantDalembertian (expFLRW 1) (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) x = 0
    rw [covariantDalembertian_expFLRW1_prod01 hE hC x, hdE, hddE, hddC]
    ring
  have hkg0 : ∀ x y : Fin 4 → ℝ, kleinGordonX g 0 w x y = 0 := fun x y => by
    simp [kleinGordonX, hbox0 x y]
  have hmain0 := pointSplit_stressEnergy_divergence_and_conservation
    (m := 0) hg isOpen_univ (fun _ _ => mem_univ _) hw_smooth
  have hdiv0 : ∀ x : Fin 4 → ℝ, ∀ e : Fin 4,
      divergence g (pointSplitStressEnergy g 0 w) e x = 0 := fun x e =>
    (hmain0.2.2.2 x (mem_univ x) (Filter.Eventually.of_forall fun p => hw_sym p.1 p.2)).2
      (Filter.Eventually.of_forall fun y => hkg0 x y) e
  have hT00 : ∀ x : Fin 4 → ℝ,
      pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) ∧
      pointSplitStressEnergy g 0 w x 0 0 ≠ 0 := curved_4d_witness_T00
  have hmain1 := pointSplit_stressEnergy_divergence_and_conservation
    (m := 1) hg isOpen_univ (fun _ _ => mem_univ _) hw_smooth
  have hm1 : ∀ x : Fin 4 → ℝ,
      kleinGordonX g 1 w x x = -Real.exp (-(2 * x 0)) ∧
      kleinGordonX g 1 w x x ≠ 0 ∧
      divergence g (pointSplitStressEnergy g 1 w) 0 x = Real.exp (-(2 * x 0)) ∧
      divergence g (pointSplitStressEnergy g 1 w) 0 x ≠ 0 := by
    intro x
    have hkg1 : ∀ u v : Fin 4 → ℝ, kleinGordonX g 1 w u v = -w u v := fun u v => by
      simp [kleinGordonX, hbox0 u v]
    have hkg1xx : kleinGordonX g 1 w x x = -Real.exp (-(2 * x 0)) := by
      rw [hkg1 x x]
      simp [w, two_mul]
    have hdiv1 : divergence g (pointSplitStressEnergy g 1 w) 0 x = Real.exp (-(2 * x 0)) := by
      rw [(hmain1.2.2.2 x (mem_univ x)
        (Filter.Eventually.of_forall fun p => hw_sym p.1 p.2)).1 0]
      have hfun : (fun z => kleinGordonX g 1 w x z) =
          fun z => (-Real.exp (-(x 0 + z 0))) * Real.cos (x 1 - z 1) := by
        ext z; rw [hkg1 x z]; simp [w]
      let E : ℝ → ℝ := fun t => -Real.exp (-(x 0 + t))
      let C : ℝ → ℝ := fun s => Real.cos (x 1 - s)
      have hE : ContDiff ℝ ∞ E :=
        (Real.contDiff_exp.comp (contDiff_const.add contDiff_id).neg).neg
      have hC : ContDiff ℝ ∞ C := Real.contDiff_cos.comp (contDiff_const.sub contDiff_id)
      have hdE : deriv E (x 0) = Real.exp (-(x 0 + x 0)) := by
        have h1 : HasDerivAt (fun t => -(x 0 + t)) (-1) (x 0) :=
          ((hasDerivAt_id (x 0)).const_add (x 0)).neg
        dsimp only [E]
        rw [h1.exp.fun_neg.deriv]
        ring
      unfold partialY
      rw [hfun]
      change pd 0 (fun z : Fin 4 → ℝ => E (z 0) * C (z 1)) x = _
      rw [pd_prod01 hE hC 0 x, hdE]
      simp [C, two_mul]
    exact ⟨hkg1xx, by rw [hkg1xx]; exact neg_ne_zero.2 (Real.exp_pos _).ne',
      hdiv1, by rw [hdiv1]; exact (Real.exp_pos _).ne'⟩
  exact ⟨hg, hR, hw_smooth, hw_sym, hnonprod, hkg0, hT00, hdiv0, hm1⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem flat_4d_asymmetric_control_witness :
    let g₀ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 0
    let wₐ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun x y => x 0 * y 0 ^ 2
    IsMetricOn g₀ univ ∧
    ContDiffOn ℝ ∞ (Function.uncurry wₐ) univ ∧
    (∀ x y : Fin 4 → ℝ, kleinGordonX g₀ 0 wₐ x y = 0) ∧
    (∀ x : Fin 4 → ℝ,
      divergence g₀ (pointSplitStressEnergy g₀ 0 wₐ) 0 x = -1 ∧
      divergence g₀ (pointSplitStressEnergy g₀ 0 wₐ) 0 x ≠ 0) := by
  intro g₀ wₐ
  have hg₀ : IsMetricOn g₀ univ := expFLRW_isMetricOn 0
  have hwₐ_smooth : ContDiffOn ℝ ∞ (Function.uncurry wₐ) univ := by
    have hp1 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 0) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have hp2 : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 0) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
    exact (hp1.mul (hp2.pow 2)).contDiffOn
  have hkgX : ∀ x y : Fin 4 → ℝ, kleinGordonX g₀ 0 wₐ x y = 0 := by
    intro x y
    let ψ : ℝ → ℝ := fun t => t * y 0 ^ 2
    have hψ : ContDiff ℝ ∞ ψ := contDiff_id.mul contDiff_const
    have hdψ : ∀ t, deriv ψ t = y 0 ^ 2 := fun t => by
      have h1 : HasDerivAt ψ (1 * y 0 ^ 2) t := (hasDerivAt_id t).mul_const (y 0 ^ 2)
      simpa using h1.deriv
    have hddψ : deriv (deriv ψ) (x 0) = 0 := by
      rw [funext hdψ, deriv_const]
    unfold kleinGordonX
    change covariantDalembertian (expFLRW 0) (fun z : Fin 4 → ℝ => ψ (z 0)) x - 0 ^ 2 * _ = 0
    rw [covariantDalembertian_expFLRW_time 0 hψ x, hddψ]
    norm_num
  have hkgY : ∀ u v : Fin 4 → ℝ, kleinGordonY g₀ 0 wₐ u v = -2 * u 0 := by
    intro u v
    let ψ : ℝ → ℝ := fun t => u 0 * t ^ 2
    have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul (contDiff_id.pow 2)
    have hdψ : ∀ t, deriv ψ t = 2 * u 0 * t := fun t => by
      have h1 : HasDerivAt ψ (u 0 * (2 * t ^ (2 - 1))) t :=
        ((hasDerivAt_pow 2 t).const_mul (u 0))
      rw [h1.deriv]; ring
    have hddψ : deriv (deriv ψ) (v 0) = 2 * u 0 := by
      rw [funext hdψ]
      have h1 : HasDerivAt (fun t => 2 * u 0 * t) (2 * u 0 * 1) (v 0) :=
        (hasDerivAt_id (v 0)).const_mul (2 * u 0)
      rw [h1.deriv]
      ring
    unfold kleinGordonY
    change covariantDalembertian (expFLRW 0) (fun z : Fin 4 → ℝ => ψ (z 0)) v - 0 ^ 2 * _ = _
    rw [covariantDalembertian_expFLRW_time 0 hψ v, hddψ]
    norm_num
  have hmain := pointSplit_stressEnergy_divergence_and_conservation
    (m := 0) hg₀ isOpen_univ (fun _ _ => mem_univ _) hwₐ_smooth
  refine ⟨hg₀, hwₐ_smooth, hkgX, fun x => ?_⟩
  have hdiv : divergence g₀ (pointSplitStressEnergy g₀ 0 wₐ) 0 x = -1 := by
    rw [hmain.2.2.1 x (mem_univ x) 0]
    have h1 : partialY 0 (kleinGordonX g₀ 0 wₐ) x x = 0 := by
      have hfun : (fun z => kleinGordonX g₀ 0 wₐ x z) = fun _ => 0 := funext (hkgX x)
      unfold partialY
      rw [hfun, pd_const]
    have h2 : partialX 0 (kleinGordonY g₀ 0 wₐ) x x = -2 := by
      have hfun : (fun z => kleinGordonY g₀ 0 wₐ z x) = fun z => (-2 : ℝ) * z 0 :=
        funext fun z => hkgY z x
      let ψ : ℝ → ℝ := fun t => -2 * t
      have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul contDiff_id
      have hdψ : deriv ψ (x 0) = -2 := by
        have h1 : HasDerivAt ψ (-2 * 1) (x 0) := (hasDerivAt_id (x 0)).const_mul (-2)
        simpa using h1.deriv
      unfold partialX
      rw [hfun]
      simpa [ψ, hdψ] using pd_coord_comp4 hψ 0 0 x
    rw [h1, h2]
    norm_num
  exact ⟨hdiv, by rw [hdiv]; norm_num⟩

theorem pointSplit_stressEnergy_product_reduction_and_witnesses :
    (∀ (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ),
      pointSplitStressEnergy g m (fun u v => φ u * φ v) x =
        scalarStressEnergy g φ (fun s => 1 / 2 * m ^ 2 * s ^ 2) x) ∧
    (∀ (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ) (φ : (ι → ℝ) → ℝ) (x y : ι → ℝ),
      kleinGordonX g m (fun u v => φ u * φ v) x y =
        (covariantDalembertian g φ x - m ^ 2 * φ x) * φ y) ∧
    (let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
     let w : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ :=
       fun x y => Real.exp (-(x 0 + y 0)) * Real.cos (x 1 - y 1)
     IsMetricOn g univ ∧
     (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
     ContDiffOn ℝ ∞ (Function.uncurry w) univ ∧
     (∀ x y : Fin 4 → ℝ, w x y = w y x) ∧
     (¬ ∃ φ ψ : (Fin 4 → ℝ) → ℝ, ∀ x y : Fin 4 → ℝ, w x y = φ x * ψ y) ∧
     (∀ x y : Fin 4 → ℝ, kleinGordonX g 0 w x y = 0) ∧
     (∀ x : Fin 4 → ℝ,
       pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) ∧
       pointSplitStressEnergy g 0 w x 0 0 ≠ 0) ∧
     (∀ x : Fin 4 → ℝ, ∀ e : Fin 4,
       divergence g (pointSplitStressEnergy g 0 w) e x = 0) ∧
     (∀ x : Fin 4 → ℝ,
       kleinGordonX g 1 w x x = -Real.exp (-(2 * x 0)) ∧
       kleinGordonX g 1 w x x ≠ 0 ∧
       divergence g (pointSplitStressEnergy g 1 w) 0 x = Real.exp (-(2 * x 0)) ∧
       divergence g (pointSplitStressEnergy g 1 w) 0 x ≠ 0)) ∧
    (let g₀ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 0
     let wₐ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun x y => x 0 * y 0 ^ 2
     IsMetricOn g₀ univ ∧
     ContDiffOn ℝ ∞ (Function.uncurry wₐ) univ ∧
     (∀ x y : Fin 4 → ℝ, kleinGordonX g₀ 0 wₐ x y = 0) ∧
     (∀ x : Fin 4 → ℝ,
       divergence g₀ (pointSplitStressEnergy g₀ 0 wₐ) 0 x = -1 ∧
       divergence g₀ (pointSplitStressEnergy g₀ 0 wₐ) 0 x ≠ 0)) := by
  refine ⟨?_, ?_, curved_4d_nonproduct_witness, flat_4d_asymmetric_control_witness⟩
  · intro g m φ x
    have hxy : ∀ a b, partialX a (partialY b (fun u v => φ u * φ v)) x x = pd a φ x * pd b φ x := by
      intro a b
      have hpy : partialY b (fun u v => φ u * φ v) = fun u v => φ u * pd b φ v := by
        ext u v
        exact pd_const_mul_uncond (φ u) φ v b
      rw [hpy]
      exact pd_mul_const_uncond φ (pd b φ x) x a
    ext a b
    simp only [pointSplitStressEnergy, scalarStressEnergy, scalarKinetic, Matrix.of_apply, hxy]
    ring
  · intro g m φ x y
    have hpd1 : ∀ c, pd c (fun z => φ z * φ y) = fun z => pd c φ z * φ y := fun c => by
      ext z
      exact pd_mul_const_uncond φ (φ y) z c
    have hpd2 : ∀ a b, pd a (pd b (fun z => φ z * φ y)) x = pd a (pd b φ) x * φ y := fun a b => by
      rw [hpd1 b]
      exact pd_mul_const_uncond (pd b φ) (φ y) x a
    unfold kleinGordonX covariantDalembertian
    simp only [hpd2]
    simp only [hpd1]
    have hbox : (∑ a, ∑ b, (g x)⁻¹ a b *
        (pd a (pd b φ) x * φ y - ∑ c, christoffel g c a b x * (pd c φ x * φ y))) =
        (∑ a, ∑ b, (g x)⁻¹ a b *
          (pd a (pd b φ) x - ∑ c, christoffel g c a b x * pd c φ x)) * φ y := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hc : ∑ c, christoffel g c a b x * (pd c φ x * φ y) =
          (∑ c, christoffel g c a b x * pd c φ x) * φ y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hc]
      ring
    rw [hbox]
    ring

assert_no_sorry pointSplit_stressEnergy_divergence_and_conservation
assert_no_sorry pointSplit_stressEnergy_product_reduction_and_witnesses
assert_pure_kernel pointSplit_stressEnergy_divergence_and_conservation
assert_pure_kernel pointSplit_stressEnergy_product_reduction_and_witnesses
assert_statement_coupled pointSplit_stressEnergy_divergence_and_conservation
  [IsMetricOn, Smooth, pointSplitStressEnergy, divergence, partialX, partialY,
   kleinGordonX, kleinGordonY]
assert_statement_coupled pointSplit_stressEnergy_product_reduction_and_witnesses
  [pointSplitStressEnergy, scalarStressEnergy, kleinGordonX, covariantDalembertian,
   expFLRW, IsMetricOn, scalarCurvature, divergence]

end PhysProof.PointSplitStressEnergyConservation
