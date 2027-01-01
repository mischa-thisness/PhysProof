# How a Softened Core Tames Uncomputable Gravity

**Status (1 January 2027):** Public research draft of the PhysProof project (CC BY 4.0). Not submitted to any journal or preprint archive, not peer reviewed, and not independently audited outside the project.

**Attribution & Authorship Split:**
- The idealized Newtonian $N$-body theorems (`PP-0551`–`PP-0555`) and positive-curvature finite-orbit theorem (`PP-0556`) are **OpenAI's December 31, 2026 Lean 4 formalizations** (`openai/math` commit `a2bbc6fd79`), ported to Lean `v4.37.0` and restated verbatim in `PhysProof` with full credit to OpenAI.
- The four companion cross-pillar theorems — universal prefix halting uncomputability (`PP-0576`), Plummer/core-softened $N$-body global completeness and unit survival (`PP-0577`), uniform $r_{\min} \to 0^+$ trajectory convergence on surviving orbits with the sharp $N \le 5$ vs. $N \ge 6$ cutoff cliff (`PP-0578`), and the discrete Bonnet–Myers to Regge Gauss–Bonnet bridge (`PP-0575`) — are **PhysProof's own Lean 4 theorems** built on top of OpenAI's release.
- **Scope Disclaimer:** Throughout the Newtonian theorems, Newton's inverse-square gravitational pull is **assumed** as the force law, not derived from information. Nothing in this paper modifies or advances any link on PhysProof's Information $\to$ Einstein Equation map (`#lab/chain`). No theorem here contains a horizon, a black hole or Einstein's equations. The cutoff theorem (`PP-0577`) is about a force that is softened at a strictly positive length $r_{\min} > 0$.

---

## Abstract

Idealized point-mass Newtonian gravity in two or three spatial dimensions exhibits an unexpectedly sharp complexity cliff as the number of positive point masses crosses from $N = 4$ to $N = 5$ and $N = 6$. OpenAI's December 31, 2026 Lean 4 formalization proves that for almost all initial configurations, $2 \le N \le 4$ point masses survive globally with finite asymptotic mean velocities, $N = 5$ survives globally almost everywhere yet admits positive-volume superhyperbolic escape ($\mathrm{diam}(q(t))/t \to \infty$), and $N \ge 6$ admits positive-volume non-collision finite-time blow-up, splits the classical ($\hbar \to 0^+$) and large-detector ($r \to \infty$) quantum limits, drives uniform bipartite entanglement divergence as $\hbar \to 0^+$, and realizes the halting probability $\Omega_U$ of a universal prefix machine as the unit-time survival probability under standard Gaussian initial data (`PP-0551`–`PP-0555`, including the 3-body Moser return stamp).

Building directly on these verified theorems inside the same Lean `v4.37.0` kernel (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, grade `E0`), we prove four structural companion results:

1. **Uncomputability of Universal Halting Probability (`PP-0576`):** No computable rational sequence with a computable error modulus can approximate the halting probability $\Omega_U \in (0, 1)$ of any binary single-valued prefix-free prefix-universal R.E. machine (proved via a halting-problem reduction over left-c.e. partial sums).
2. **Smooth Plummer Softening Gives Global Completeness (`PP-0577`) & Sharp $r_{\min} \to 0^+$ Transition (`PP-0578`):** If $G > 0$, $m_i > 0$, and $r_{\min} > 0$, replacing the singular $1/r$ pair potential by the smooth Plummer-regularized potential $V_{r_{\min}}(q) = -\sum_{i<j} G m_i m_j / \sqrt{\|q_i - q_j\|^2 + r_{\min}^2}$ renders the $N$-body vector field globally Lipschitz on all of phase space for every $N \ge 2$ and $d \ge 1$, guaranteeing for every initial state a unique global differentiable trajectory on $(-\infty, +\infty)$ conserving softened total energy and linear momentum, linear velocity growth, and unit-time survival probability identically equal to $1$ under every probability measure (`PP-0577`; computable `1` via `isComputableReal_of_rat` in `PP-0576` and combined in `PP-0578`). Moreover, for $G = 1$ and positive masses $m_i > 0$, on **each** collision-free surviving $[0, 1]$ Newtonian orbit, the Plummer-softened trajectories converge **uniformly** on $[0, 1]$ to the exact singular Newtonian trajectory as $r_{\min} \to 0^+$ (proved via an internal $O(r_{\min}^2)$ Grönwall error bound), yet for $N \ge 2$, $G = 1$, equal masses $1/N$, and i.i.d. standard Gaussian launches on $[0, 1]$ in $d \in \{2, 3\}$, $\lim_{r_{\min} \to 0^+} p_{\mathrm{soft}}(r_{\min}) = 1$ matches singular $1/r^2$ survival $p_{\mathrm{sing}}$ continuously for $2 \le N \le 5$ and jumps discontinuously ($1 > p_{\mathrm{sing}}$, flipping from computable to uncomputable) **if and only if** $N \ge 6$ (`PP-0578`). The softened side is $1$ for every start and every $r_{\min}$, so the whole jump comes from the unsoftened survival probability, which OpenAI's theorem puts below $1$ from six bodies on.
3. **Positive Discrete Curvature Forces Positive Regge Deficit (`PP-0575` & Browser Closure):** Starting from an arbitrary (not assumed finite) dart complex satisfying globally OpenAI's `(10, 5)` discrete positive-curvature rules (`PP-0556`, exported as a 3,670-declaration closure independently verified by `nanoda_lib`, `con-ron`, and `con-leche`) plus orbit-local `no_loops` and `simple_edges`, we prove that every connected orbit closes into a finite `ReggeSurface.ClosedTriangulation` satisfying $5 |V_{10}| \le |V_5|$, strictly positive Euler characteristic $\chi \ge 1$, and total Regge angle deficit $\sum_v \delta_v = 2\pi\chi \ge 2\pi$ for every valid Euclidean `EdgeLengths` metric.

Together, these theorems show that softening the force at any positive length removes both the finite-time blow-up of $N \ge 6$ point masses and the uncomputability of their survival probability. They don't show that this is the only way to remove them, and they say nothing about horizons in general relativity.

---

## 1. The Classical Cliff: $N = 4 \to 5 \to 6$

In idealized Newtonian mechanics ($G = 1$, positive point masses $m_i > 0$, spatial dimension $d \in \{2, 3\}$), the pair potential $-m_i m_j / \|q_i - q_j\|$ is unbounded below as two point particles approach arbitrarily closely. Because the gravitational binding energy of a tight binary can become arbitrarily negative without collision, a messenger particle shuttling between tight binaries can extract arbitrarily large kinetic energy.

OpenAI's December 31 formalization (`OAI.MathematicalPhysics.NewtonianGravity`, restated in `PhysProof` as `PP-0554`) establishes the sharp transition across body counts:

| Body count $N$ | Unit-time / global survival (a.e. starts) | Mean velocity $q(\pm t)/t$ | Finite-time diameter blow-up | Source & Credit |
| :--- | :--- | :--- | :--- | :--- |
| $2 \le N \le 4$ | Global collision-free motion a.e. | Converges to finite limit a.e. | Zero-measure set | OpenAI (`PP-0554`, restated) |
| $N = 5$ | Global collision-free motion a.e. | Positive-volume superhyperbolic growth ($\mathrm{diam}/t \to \infty$) | Zero-measure set | OpenAI (`PP-0554`, restated) |
| $N \ge 6$ | Strictly $< 1$ on mutually a.c. densities | Unbounded in finite time | Positive-volume set escapes in any $(a, b)$ ($0 \le a < b$) | OpenAI (`PP-0554`, `PP-0552`, restated) |
| All $N \ge 2$ with smooth Plummer $r_{\min} > 0$ | **Every** initial state global on $\mathbb{R}$ (`survival = 1`) | At most linear speed growth | **Empty set (impossible)** | PhysProof (`PP-0577`, own) |

Even for $N = 3$ in $d \in \{2, 3\}$ with negative energy ($h < 0$) and monotone positive masses, OpenAI's Moser-regularized return theorem (`PP-0555`) proves that a single iterate $R^n$ of an analytic symplectic return map can $C^k$-approximate finitely many prescribed symplectic embeddings on pairwise disjoint compact convex patches with disjoint images — showing how rich symbolic dynamics already sit inside three-body phase space before the $N = 5$ and $N = 6$ escape thresholds unlock unbounded energy extraction.

---

## 2. Gravity as a Universal Halting Machine and Uncomputability

For $G = 1$ and $N \ge 6$ equal-mass ($m_i = 1/N$) point bodies in $d \in \{2, 3\}$ launched from independent standard Gaussian positions and velocities on $[0, 1]$, OpenAI's `gaussianHaltingProbability` (`PP-0553`) proves that for each chosen position or velocity coordinate decoded at $t = 1$ via the fixed double-logarithmic 2-adic valuation map
$$
\mathrm{decode}(x) = v_2\!\left(\left\lfloor \log_2 \left\lfloor \log_2 \lfloor |x| \rfloor \right\rfloor \right\rfloor\right),
$$
there exists a universal prefix-free recursively enumerable machine $U$ whose halting probability equals the unit-time collision-free survival probability:
$$
\mu_{\mathrm{real}}\{z \mid \exists f,\ \mathrm{IsNewtonianMotion}(1/N, z, [0,1], f)\} = \Omega_U := \sum_{p \in \{0,1\}^*,\ U(p)\downarrow} 2^{-|p|}.
$$

### Theorem 1 (Universal Halting Probability Uncomputability, `PP-0576`)
Let $U$ be any binary single-valued prefix-free prefix-universal R.E. machine (`PrefixFreeREMachine.IsUniversal`). Then:
1. $0 < \Omega_U < 1$ (strictly positive by simulating a single-program machine, strictly less than $1$ because universality reserves a non-halting prefix $c$ simulating the empty machine, reserving weight $2^{-|c|}$ disjoint from all halting programs by prefix-freeness).
2. $\Omega_U$ is **not a computable real number**: there exist no computable functions $\mathrm{num} : \mathbb{N} \to \mathbb{Z}$, $\mathrm{den} : \mathbb{N} \to \mathbb{N}$, and modulus $M : \mathbb{N} \to \mathbb{N}$ satisfying $\mathrm{den}(M(k)) > 0$ and $|\mathrm{num}(M(k))/\mathrm{den}(M(k)) - \Omega_U| \le 2^{-k}$ for all $k \in \mathbb{N}$.

**Proof idea (formalized in `UniversalHaltingUncomputability.lean`):** Because $U$'s halting graph is recursively enumerable, its distinct halting programs can be enumerated computably in stages $H_0 \subseteq H_1 \subseteq \dots$, producing monotone rational partial sums $s_t = \sum_{p \in H_t} 2^{-|p|} \nearrow \Omega_U$. If $\Omega_U$ had a computable rational approximation with modulus $M$, then for any candidate program $p_0$ of length $L = |p_0|$, the computable rational upper bound $u = \mathrm{num}(M(L+2))/\mathrm{den}(M(L+2)) + 2^{-(L+2)}$ satisfies $\Omega_U \le u < \Omega_U + 2^{-L}$. Waiting via `Nat.find` (`Computable.find`) for the first stage $t$ with $u - s_t < 2^{-L}$ decides $U.\mathrm{halts}(p_0)$ exactly: if $p_0$ halted after stage $t$, adding $2^{-L}$ would force $s_t + 2^{-L} \le \Omega_U \le u$, a contradiction. Thus $U.\mathrm{halts}$ would be computable, and simulating the unary-delimited halting machine $V(1^n 0) = 0 \iff (\mathrm{eval}\ c_n\ 0).\mathrm{Dom}$ via `U.IsUniversal` contradicts Mathlib's `ComputablePred.halting_problem`. A finite non-universal control machine (`{[false], [true, false]}`) has computable halting probability $3/4$, confirming universality is load-bearing.

### Theorem 2 (Uniform $r_{\min} \to 0^+$ Convergence & Sharp Cutoff Cliff, `PP-0578`)
In `NewtonianSurvivalUncomputabilityBridge.lean`, bridging `PP-0577` directly to OpenAI's exact `IsNewtonianMotion` ($G = 1$) proves two coupled results:
1. **Uniform Trajectory Convergence (`softened_converges_uniformly_to_newtonian_on_surviving`):** For every $N, d$, positive masses $m_i > 0$, and every initial state $z_0$ admitting a collision-free Newtonian solution $f$ on $[0, 1]$, the unique global Plummer-softened trajectories $f_{r_{\min}}$ converge uniformly on $[0, 1]$ to $f$ as $r_{\min} \to 0^+$ (proved via an internal $O(r_{\min}^2)$ tube-Lipschitz Grönwall estimate on the compact minimum-separation floor $\delta = \min_{t \in [0,1],\,i \ne j} \|q_i(t) - q_j(t)\| > 0$).
2. **Sharp $2 \le N \le 5$ vs. $N \ge 6$ Survival-Limit Discontinuity (`newtonian_cutoff_cliff_sharp_threshold`):** For $N \ge 2$, $G = 1$, equal masses $1/N$, and i.i.d. standard Gaussian positions and velocities on $[0, 1]$ in $d \in \{2, 3\}$, softened survival satisfies $p_{\mathrm{soft}}(r_{\min}) = 1$ (computable) for every $r_{\min} > 0$ and $\lim_{r_{\min} \to 0^+} p_{\mathrm{soft}}(r_{\min}) = 1$. For $2 \le N \le 5$, singular $1/r^2$ survival satisfies $p_{\mathrm{sing}} = 1$ (computable, continuous limit); for $N \ge 6$, $0 < p_{\mathrm{sing}} < 1$ and $\neg \mathrm{IsComputableReal}(p_{\mathrm{sing}})$ (combining OpenAI's `PP-0553` with `PP-0576`), so the $r_{\min} \to 0^+$ limit jumps discontinuously away from $p_{\mathrm{sing}}$ by $1 - p_{\mathrm{sing}} > 0$ and loses Turing computability.

---

## 3. The Non-Commuting Semiclassical Square & Entanglement Divergence

The classical $N = 6$ blow-up also shows in non-relativistic Schrödinger quantum mechanics (`PP-0551`, `PP-0552`, OpenAI, restated):

- **Order-of-Limits Split (`PP-0552`):** For any $N \ge 2$ positive masses in $d \in \{2, 3\}$ at any fixed positive time $t > 0$, taking the classical limit $\hbar \to 0^+$ at fixed detector radius $r$ and then letting $r \to \infty$ recovers classical survival probability $p_{\mathrm{surv}}$; taking $r \to \infty$ first at fixed $\hbar > 0$ always yields $1$ by unitarity of the Schrödinger evolution. Under mutually absolutely continuous initial densities ($\mathrm{vol} \ll \mu \ll \mathrm{vol}$), the two limits disagree **if and only if $N \ge 6$**.
- **Uniform Bipartite Entanglement Divergence (`PP-0551`):** For $N = 6$ equal-mass ($1/6$) bodies in 3D, a zero-entanglement pure product launch with scaled standard-Gaussian Husimi limit develops reduced von Neumann entanglement entropy that diverges uniformly on every compact time interval avoiding $0$ across **every** nontrivial bipartition as $\hbar \to 0^+$.

---

## 4. How a Softened Core Restores Completeness (and Discrete Curvature Closes)

Why can six Newtonian point masses perform uncomputable finite-time escape? Because $V(r) = -G m_i m_j / r$ places no lower bound on pair separation $r$, allowing arbitrary gravitational binding energy to be mined in finite time.

### Theorem 3 (Global Completeness with a Softened Core, `PP-0577`)
In `SoftenedNewtonianCompleteness.lean`, let $N \ge 2$, $d \ge 1$, $G > 0$, $m_i > 0$, and $r_{\min} > 0$, and replace $1/\|q_i - q_j\|$ by $1/\sqrt{\|q_i - q_j\|^2 + r_{\min}^2}$. Then:
1. The phase-space vector field is globally Lipschitz on $(\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$ (`∃ K : ℝ≥0, LipschitzWith K ...`, proved with an internal $O(r_{\min}^{-3})$ constant and per-body acceleration ceiling $\sum_j G m_j / r_{\min}^2$).
2. By Picard–Lindelöf and Gronwall uniqueness, **every** initial state $(q_0, v_0)$ admits a unique global differentiable trajectory $f : \mathbb{R} \to \mathrm{Phase}$ defined for all $t \in \mathbb{R}$, conserving softened total energy and total linear momentum, with velocity drift bounded linearly in $|t|$ by $(\sum_j G m_j / r_{\min}^2)|t|$.
3. For **every** probability measure $\mu$ on initial phase space (including i.i.d. standard Gaussian at $N \ge 6$), the unit-time survival probability is identically $1$ (which is a computable real by `isComputableReal_of_rat 1 1` in `PP-0576`, combined with the Gaussian setup in `PP-0578`).

**Physical Interpretation (Outside the Lean Kernel):** In general relativity one expects two masses that come closer than about their Schwarzschild radius to form a black hole, so that point masses can't release energy at ever shorter distances. That is a comparison, not a result: `PP-0577` doesn't formalize Einstein's field equations, and softening isn't derived from them. What is proved, for $G > 0$ and $m_i > 0$: with Plummer softening at any $r_{\min} > 0$ no start blows up, and the survival probability is $1$, which is computable.

### Theorem 4 (Discrete Positive Curvature $\to$ Positive Regge Deficit, `PP-0575` & Browser Proof)
In a parallel pregeometric vein, OpenAI's December 31 `OAI.Geometry.DiscreteCurvature.finite_orbit` (`PP-0556`) proves a combinatorial Bonnet–Myers theorem: if dart maps $(r, s)$ satisfy $r^{10} = \mathrm{id}$, $s^2 = \mathrm{id}$, $(r \circ s)^3 = \mathrm{id}$, and every edge has an endpoint with $r^5 = \mathrm{id}$, then every connected orbit is finite. Because its kernel dependency cone is remarkably compact (3,670 declarations, 2.04 MiB compressed), we exported `positive_curvature_triangulation_finite_orbit` as an independent browser-verifiable closure (`#verify/discrete_curvature_orbit`) accepted by `nanoda_lib 0.4.33`, `con-ron`, and `con-leche`.

Our companion bridge `DiscreteCurvatureReggeBridge.lean` (`PP-0575`) connects `PP-0556` directly to `PhysProof`'s 2D Regge calculus (`ReggeGaussBonnet.lean`) without assuming finiteness of the ambient dart set: assuming the four dart axioms globally on $D$ ($r^{10} = \mathrm{id}$, $s^2 = \mathrm{id}$, $(r \circ s)^3 = \mathrm{id}$, and $r^5 x = x \vee r^5(sx) = sx$ for all $x : D$) together with orbit-local `no_loops` and `simple_edges` on $\mathrm{dartOrbit}(r, s, x_0)$, it uses `PP-0556` to prove orbit finiteness, quotients the connected orbit into a finite `ReggeSurface.ClosedTriangulation`, proves $5|V_{10}| \le |V_5|$ via the link-parity double count $2 \cdot \#(N(w) \cap V_{10}) \le 5$ at every degree-5 vertex, and deduces $\chi \ge 1$ and total Regge angle deficit $\sum_v \delta_v = 2\pi\chi \ge 2\pi$ for every valid Euclidean `EdgeLengths` assignment. Two worked examples: the icosahedron (60 darts, every vertex of degree 5), and two caps of ten triangles joined by a band of twenty (120 darts, two vertices of degree 10 and twenty of degree 5, `cappedAntiprism_regge_witness`). Both have $\chi = 2$ and $\sum \delta_v = 4\pi$. Two complexes outside the hypotheses show that they matter: the 7-vertex flat torus ($\chi = 0$) and the infinite degree-6 lattice.

---

## 5. Strict Scope Table: Proved vs. Interpreted vs. Open

| Claim | Status | Grade & Axioms | Module / Proof |
| :--- | :--- | :--- | :--- |
| Idealized 2D/3D Newtonian $4 \to 5 \to 6$ escape thresholds, $(r, \hbar)$ split, 6-body entanglement divergence, Gaussian halting realization, 3-body Moser stamp | **Proved in Lean** (OpenAI, restated) | `E0` · 3 std axioms | `PP-0551`–`PP-0555` |
| Positive-curvature `(10, 5)` dart triangulation orbit finiteness | **Proved in Lean + 3-kernel browser closure** (OpenAI, restated) | `E0` · 3 std axioms | `PP-0556` (`#verify/discrete_curvature_orbit`) |
| Binary single-valued prefix-free prefix-universal R.E. halting probability $\Omega_U \in (0, 1)$ is uncomputable | **Proved in Lean** (PhysProof, own) | `E0` · 3 std axioms | `UniversalHaltingUncomputability.lean` (`PP-0576`) |
| Uniform $r_{\min} \to 0^+$ convergence on each surviving $[0,1]$ orbit ($G=1, m_i>0$) & sharp $2 \le N \le 5$ vs. $N \ge 6$ cutoff jump + uncomputability ($G=1, m_i=1/N, d \in \{2,3\}$, i.i.d. stdGaussian on $[0,1]$) | **Proved in Lean** (PhysProof, own, on OpenAI `PP-0553`/`PP-0554`) | `E0` · 3 std axioms | `NewtonianSurvivalUncomputabilityBridge.lean` (`PP-0578`) |
| Smooth Plummer cutoff ($G>0, m_i>0, r_{\min}>0$) yields unique global differentiable trajectories, softened energy/momentum conservation, and `survival = 1` for all $N \ge 2$ | **Proved in Lean** (PhysProof, own) | `E0` · 3 std axioms | `SoftenedNewtonianCompleteness.lean` (`PP-0577`) |
| Global 2D `(10, 5)` dart laws + orbit-local `no_loops`/`simple_edges` close with $\chi \ge 1$ and, for valid Euclidean `EdgeLengths`, total Regge deficit $\ge 2\pi$ | **Proved in Lean** (PhysProof, own) | `E0` · 3 std axioms | `DiscreteCurvatureReggeBridge.lean` (`PP-0575`) |
| In general relativity, horizons keep six bodies from computing the uncomputable | **Open** | Not formalized | A comparison only |
| Orbits on `#lab/cliff` | **Calculated in WebAssembly** | Not a proof | `lab_cliff.wasm` (`#lab/cliff`) |
| $(r, \hbar)$ grid and symplectic stamp on `#lab/cliff` | **Drawn to show the shape** | Not a proof, invented values | `lab_cliff.wasm` (`#lab/cliff`) |

---

## References

1. OpenAI Math, *December 31, 2026 Lean 4 Formalizations: Newtonian Gravity ($N$-Body Escape Thresholds, Semiclassical Limits, Halting Probability, Three-Body Symplectic Approximation), Discrete Curvature, and KraftBook*, `https://github.com/openai/math/blob/main/history.md#december-31-2026`, commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185` (2026).
2. Z. Xia, *The existence of noncollision singularities in Newtonian systems*, Annals of Mathematics **135** (1992), 411–468.
3. G. J. Chaitin, *A theory of program size formally identical to information theory*, Journal of the ACM **22** (1975), 329–340.
4. T. Regge, *General relativity without coordinates*, Il Nuovo Cimento **19** (1961), 558–571.
