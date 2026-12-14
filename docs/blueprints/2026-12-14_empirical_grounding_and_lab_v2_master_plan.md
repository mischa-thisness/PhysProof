# PhysProof Empirical Grounding, GPU Data Discovery & `#lab` v2 Master Plan

**Workspace:** `PhysProof` ↔ `physproof-forge` ↔ `physproof-live` (`https://physproof.thisness.us/`)  
**Date:** 2026-12-13 · **Status:** Phase 0 Master Blueprint — Executed via Deep Research [`DR-20261214-CE6C`](../research/DR-20261214-CE6C_colab_gpu_empirical_bridges_and_lab_v2.md), Ratified by Executive Council [`CNL-20261214-15F6`](../council/CNL-20261214-15F6_empirical_grounding_colab_gpu_and_lab_v2.md) (Colab-GPU-First + `#index` `+0 B` Isolation), and Operationalized in [`2026-12-14_empirical_grounding_swarm_launch_prompt.md`](2026-12-14_empirical_grounding_swarm_launch_prompt.md)

> [!IMPORTANT]
> **Core Thesis:** Mathematical physics without empirical falsifiability risks becoming self-referential formalism. PhysProof already contains one of the largest kernel-checked experimental validation suites in formal mathematics (**177 validation modules, 262 `TestablePrediction` consistency theorems, 95 rival-band refutations + 62 band enclosures (`157` combined), 1 `E4` raw event-stream certificate, and 2 multi-experiment `TheoryCerts`**), yet on `https://physproof.thisness.us/` empirical grounding is tucked inside `#lab` v1 around a single Bell dataset while the top HUD leads exclusively with software-proof metrics (`LOC`, `SORRY`, `BLAST`). This blueprint makes **physical data and cross-domain measure bridges** a first-class epistemic anchor of PhysProof—powered by **Colab GPU compute (`L4`, `A100`, `H100`, High-RAM CPU)** + optional overnight local CUDA compute and a strict anti-theater kernel firewall.

---

## 1. Verified Live Baseline & Strategic Gaps

Live inspection across local repositories and `https://physproof.thisness.us/` (`meta.json`, `lab.json`, `engine.bin`) establishes our exact starting point:

| Layer / Surface | Verified Current State (Live) | High-Leverage Gap / Opportunity |
| :--- | :--- | :--- |
| **`PhysProof` Validation Corpus** ([Omnibus.lean](../../PhysProof/Validation/Omnibus.lean)) | **177** modules in `PhysProof/Validation/`; **262** `validationRegistry` scalar consistency proofs + **157** `refutationRegistry` / `bandRegistry` proofs; WP25 Muon $g-2$ fix already landed in [MuonGMinus2Test.lean](../../PhysProof/Validation/ParticlePhysics/MuonGMinus2Test.lean). | [Measurement.lean](../../PhysProof/Validation/Measurement.lean) is strictly 1D `(value : ℚ, uncertainty : ℚ)` with zero covariance matrices and zero explicit **Cross-Domain Constant Bridge** graph linking independent experiments that overdetermine the same physical invariant. |
| **Pure-Kernel `E4` Raw-Data Spine** ([E4DischargeCore.lean](../../PhysProof/Validation/RawData/E4DischargeCore.lean), [RawDataDischarge.lean](../../PhysProof/Validation/RawData/RawDataDischarge.lean)) | Generic 6-domain `DataDomain` (`BellOptics`, `Cosmology`, `Collider`, `Neutrino`, `GravitationalWave`, `TabletopPrecision`), 3-state `CausalStatus` firewall, and SHA-256 `PreRegistrationCommitment` are **already kernel-verified**! | `rawValidationRegistry` ([Omnibus.lean](../../PhysProof/Validation/Omnibus.lean#L1304-L1308)) still has `length = 1` (Hensen 2015 Bell); `PPLG v3` reserves `etier = 5` (`E3.5` posterior/catalog tier) with **0** datasets populated so far. |
| **Off-Kernel Synthesis & Likelihoods** ([uv_sweep_verdict_card.md](https://github.com/mischa-thisness/physproof-forge/blob/main/docs/uv_sweep_verdict_card.md)) | `physproof-forge` Wave 2 runs `BasisGen`, `flavio`/`smelli` (306 observables), `pyhf`, `nautilus`/`dynesty`, 4-diagnostic Occam scoring, and Class A `TheoryCerts` ([Contract.lean](../../PhysProof/Targets/TheoryCerts/Contract.lean)). | Not yet pointed at **multi-gigabyte raw experimental archives** (GWOSC O4 strain/posteriors, NIST 2.03 GB photon logs, CERN Open Data CC0 event streams, DESI + ACT DR6 + JWST joint posteriors). |
| **Live Observatory (`physproof.thisness.us`)** ([index.html](https://github.com/mischa-thisness/physproof-live/blob/main/public/index.html), [lab.js](https://github.com/mischa-thisness/physproof-live/blob/main/public/lab.js)) | `#lab` (`ppl-lab-v1`) ships Hensen 2015 in-RAM `.zip` verifier (`ui.wasm` + `nanoda_lib` `<150 ms`) + 3 single-card calculators (`Landauer`, `MAC61`, `Shadow/Spectral`). | Top HUD has **0 empirical cells**; the other **261 validated experiments & 157 refutations** are invisible in `#lab`; `#engine` returns `HTTP 404` pending the 4-step rollout in [engine_observatory_activation_plan.md](https://github.com/mischa-thisness/physproof-forge/blob/main/docs/research/engine_observatory_activation_plan.md). |
| **Cloud + Local Compute** | **Cloud:** Google Colab GPU & High-RAM CPU pool (`L4 24GB`, `A100 80GB`, `H100 80GB`, `CPU High-RAM`). **Local:** 24 GB CUDA workstation GPU (`0 CU`, optional overnight-only). | Dedicated GPU capacity for real experimental signal processing, JAX nested sampling, cross-dataset mutual-information sweeps, and Merkle-pinned `E4`/`E3.5` reduction certificates. |

---

## 2. Four-Pillar Architecture: From Static Consistency Checks to a Live Empirical Discovery Observatory

```mermaid
flowchart LR
    D["Big Open Physical Archives\nGWOSC O4 · CERN CC0 · NIST 2GB Bell\nDESI + ACT DR6 · JWST CC0 · PDG 2026"]
    G["GPU Reduction & Bridge Engine\nColab L4/A100/H100 + High-RAM CPU\nHDF5/ROOT Stream -> Sufficient Stats + JAX Posteriors"]
    K["Lean 4.36 Epistemic Kernel (PhysProof)\nClass A/B: E4 Dyadic Martingales, Ellipsoids,\nOverdetermination Bridges & Killer-Exp Disjointness"]
    L["Live Observatory (physproof.thisness.us)\nTop-HUD Empirical Cell + #lab v2 3-Deck Suite\n+ Attested #engine PPLE v1 + Browser nanoda_lib"]

    D -->|"SPDX Gate + SHA-256 Pin"| G
    G -->|"Merkle-Pinned Counts & Rational Bounds"| K
    G -->|"Signed Class C PPLE / Lab Shards"| L
    K -->|"lean4export .ndjson.gz (<=25 MiB)"| L
```

### Pillar 1 — Full-Corpus "Measure Bridges" & Overdetermination Network (Unlocking Our Existing 262 + 157 Proofs)
Instead of treating our 262 `TestablePrediction` theorems as an isolated flat list, we connect them via the **shared physical constants and invariants they overdetermine**. Where independent branches of mathematical physics meet on the same constant, real physics discoveries—and real experimental anomalies—appear:

1. **Bridge B1 — The Fine-Structure Constant ($\alpha$) 4-Way Metrology Bridge:**
   - Couples **5-loop QED Electron $g-2$** (`ElectronGMinus2Test`, Fan et al. 2023) ↔ **Rb vs. Cs Atom-Interferometry Recoil ($h/m$)** (Morel 2020 Rb vs. Parker 2018 Cs — a real $\sim 5.5\sigma$ experimental tension!) ↔ **Integer/Fractional Quantum Hall & Graphene $R_K = h/e^2$** (`CasimirQHETest`, `GrapheneQHETest`) ↔ **Rydberg / Hydrogen $1S\text{–}2S$ / Muonium Spectroscopy** (`Hydrogen2026Test`).
2. **Bridge B2 — The CKM First-Row Unitarity & Neutron-Lifetime ($\tau_n$ / $V_{ud}$) Bridge:**
   - Couples [CKMVudFromNeutronLifetime.lean](../../PhysProof/Validation/ParticlePhysics/CKMVudFromNeutronLifetime.lean) & [NeutronLifetimeMasterFormula.lean](../../PhysProof/Validation/ParticlePhysics/NeutronLifetimeMasterFormula.lean) across **UCN Bottle ($\tau_n \approx 877.8\text{ s}$) vs. Proton-Trap Beam ($\tau_n \approx 888.0\text{ s}$)** (`>4\sigma` discrepancy!) ↔ **Neutron $\beta$-asymmetry $\lambda = g_A/g_V$** ↔ **Superallowed $0^+ \to 0^+$ nuclear decays** ↔ **Kaon/Pion $|V_{us}/V_{ud}|$ & Cabibbo Angle Anomaly**.
3. **Bridge B3 — The Kerr Black-Hole Horizon, Ringdown & Shadow Bridge:**
   - Couples **LIGO/Virgo/KAGRA `GW150914` + `GW250114` two-mode `(220 + 221)` Kerr QNM spectroscopy & Hawking Area Law** (`GW250114RingdownTest`, `HawkingRadiatedEnergy`) ↔ **Event Horizon Telescope M87\* & Sgr A\* Kerr shadow bounds** (`BlackHoleShadowTest`) ↔ **Bekenstein–Hawking / gravitational-wave speed bounds**.
4. **Bridge B4 — The Early- vs. Late-Universe Expansion & Growth Bridge ($H_0, S_8, r_d, w_0 w_a$):**
   - Upgrades `Omnibus.lean`'s split 1D `HubblePlanckTest` / `HubbleShoesTest` into a **correlated multi-dimensional rational ellipsoid / Mahalanobis tension certificate** (`MeasurementEllipsoid.lean`), formally certifying multi-parameter `(H_0, \Omega_m, r_d)` tension and **Tier-2 BOED Disjointness (`ξ*`)** ("what precision must an upcoming measurement hit to falsify at least one model?").
5. **Automated Empirical Freshness & Drift Scanner (`physproof-forge`):**
   - Scheduled read-only check against **PDG 2026 SQLite/REST API**, **GWOSC API v2**, and published **CODATA** tables that flags any `PhysProof/Validation/*` datum whose experimental uncertainty has tightened or shifted (like the already-caught `ParticleZooTest` PDG 2026 $\tau_n$ tightening and WP25 Muon $g-2$ shift).

---

### Pillar 2 — Big-Dataset GPU Discovery & `E4` / `E3.5` Campaigns (Colab GPU + Optional Overnight Local CUDA)
We partition compute cleanly: **Colab L4 (`2.33 CU/hr`)** handles discrete/FP32 reductions; **Colab A100/H100 (`11.77–14.50 CU/hr`)** handles dense `float64` JAX Bayesian sampling; **Colab High-RAM CPU (`0.26 CU/hr`)** handles WAN I/O staging and compiles Lean 4.36 certificates via `physproof-colab` (with local 24 GB CUDA workstation GPU reserved strictly for optional overnight `01:00–07:00` runs).

| Campaign | Open Dataset (Size & SPDX) | GPU Math-Physics Pipeline (Colab GPU / CUDA) | Kernel Artifact (`PhysProof` Class A/B) & Discovery Goal |
| :--- | :--- | :--- | :--- |
| **C1. Photonic Bell `E4` Scale-Up** | **NIST Shalm et al. 2015** (`2.03 GB` raw HDF5 time-tagged photon clicks · US Gov `17 U.S.C. § 105` public domain) | Streaming HDF5 parser + GPU Prediction-Based Ratio (PBR) / Ville supermartingale scan across hundreds of millions of sync pulses; emits Merkle-hashed chunk sufficient statistics. | **`rawValidationRegistry` #2 (`E4`)**: Pure-kernel `DyadicLBInt` supermartingale certificate verified in browser via `nanoda_lib`; tests time-drift & setting-memory correlations across raw clicks. |
| **C2. Catalog-Wide Black-Hole Area & No-Hair `E3.5`/`E4`** | **GWOSC O1–O4 (`GWTC-4.0`)** (`~200+` BBH mergers: strain HDF5 + Zenodo PE posteriors `CC-BY-4.0` runtime-cached, glitches `CC0-1.0`) | JAX/CUDA inspiral-vs-ringdown consistency & QNM overtone extraction (`GW250114` + top-SNR O4 events) + catalog-wide hierarchical **Hawking Area Theorem** ($\Delta A > 0$) e-process across independent events. | Populates **`PPLG v3` `etier = 5` (`E3.5`)** + `E4DischargeCore` (`GravitationalWave`): kernel-certified rational area-law bounds, Kerr `(M_f, \chi_f)` no-hair consistency ellipses, and catalog e-value product. |
| **C3. Collider Dimuon / Higgs & $Z'$ Bump-Hunt `E4`** | **CERN Open Data** (`CC0-1.0` CMS/ATLAS NanoAOD multi-million-event dimuon & diphoton streams) + **HEPData `pyhf`** | Vectorized invariant-mass reconstruction ($J/\psi, \Upsilon, Z, H$) + Euler-characteristic look-elsewhere excursion bounds testing anomaly-free $U(1)'$ & leptoquark resonances. | **`E4DischargeCore` (`Collider`)** + Wave 2 `TheoryCerts`: links Diophantine gauge-anomaly cancellation in Lean directly to real LHC invariant-mass exclusion envelopes. |
| **C4. Joint Cosmology & JWST Geometry Sweep** | **ACT DR6 CMB** (`candl` MIT, JAX-native) + **DESI DR1/DR2 BAO** (`desilike`, `CC-BY-4.0` runtime) + **MAST JWST JADES/TRGB** | `BlackJAX` GPU Nested Slice Sampling (`log Z`, Bayesian dimensionality `d_G`, `±1` decade prior-reversal sweeps) + **IPM-BOED (`Wasserstein`/`MMD`)** optimal future-experiment design. | **`MeasurementEllipsoid` + `KillerExperimentCert`**: zero-trust Lean 4.36 disjointness proofs certifying exact observable thresholds separating $\Lambda\text{CDM}$, $w_0 w_a$, and early-universe modifications. |
| **C5. Quantum Hardware Channel & Metrology Lab** | Open multi-qubit shot/tomography archives (IBM Quantum / trapped-ion / neutral-atom open Zenodo `CC-BY-4.0` shot logs) | Tensor-network / classical-shadow reduction + comparison against our new clean-room CC0-1.0 `PhysProof.QuantumInfo` bounds (Holevo, diamond norm, Lieb–Robinson correlation decay, Heisenberg SQL). | Bridges `PhysProof.QuantumInfo` & `HeisenbergMetrologyTest` to real noisy-intermediate-scale QPU shot statistics (`E3.5`/`E4` finite-shot concentration bounds). |

> [!WARNING]
> **Non-Negotiable Epistemic & License Firewalls:**
> 1. **Two-Repo SPDX Firewall (`NOTICE.md`):** `CC0-1.0` `PhysProof` stores *only* Lean proofs, uncopyrightable physical summary facts + DOIs, and `CC0` / US-Gov-PD reductions. `CC-BY-4.0` datasets (DESI, GWTC-4.0 PE, Zenodo tabletop) are fetched at runtime into SHA-256-pinned caches inside MIT `physproof-forge` with auto-generated `ATTRIBUTION.json` (never committed to `PhysProof`), and client browsers fetch third-party archives directly in RAM (`0 B` re-hosted on R2).
> 2. **Anti-Theater & Anti-P-Hacking Rule (`CausalStatus`):** GPU exploratory correlation sweeps over existing public catalogs are *always* stamped `RetrospectiveCanonical` (fixed published protocol) or `PostHocSandboxInvalid` (exploratory / post-hoc fit) with mandatory global look-elsewhere (`-L_bits` Kraft / trials) penalties. Only hash-committed predictions locked *before* an unseen data release (e.g., upcoming DESI DR2, LIGO O4c/O5, LHC Run 3 batch, JUNO) earn `ProspectivePreCommitted` status (`E4DischargeCore.prospective_without_prereg_rejected`).

---

### Pillar 3 — Elevating Experimental Grounding Across `physproof.thisness.us` & `#lab` v2

We keep `physproof-live`'s signature **`+0 B` / `<20 ms` cold-boot invariant** on `/` while elevating empirical reality across four surfaces:

#### 3.1 Top-Level Site Elevation (First-5-Seconds Visibility)
1. **New Top-HUD Cell — `EMPIRICAL GROUNDING`:** Add a dedicated HUD telemetry cell alongside `KERNEL PURITY` in [index.html](https://github.com/mischa-thisness/physproof-live/blob/main/public/index.html#L67-L119) displaying live counts from `PPLG v3` / `meta.json` (`262 VALIDATED · 157 REFUTED · E4/E3.5 LIVE`) with a proportional tier bar (`E4` cyan / `E3.5` emerald / `E3` green / `Refuted` amber). Clicking it filters `#index` to empirically grounded modules or jumps straight into `#lab`.
2. **`#index` & `#graph` Empirical Lenses:** Expose 1-click query operators (`is:empirical`, `etier:e4`, `etier:e35`, `etier:e3`, `bridge:alpha`, `bridge:ckm`, `bridge:bh`, `bridge:cosmo`) in `+FILTERS`, and add a **"Measure Bridges"** overlay in `#graph` highlighting where distant mathematical subtrees (e.g., QED, Condensed Matter, Atomic Physics) converge on the same physical measurement node.
3. **Turn `#engine` Live (Immediate 4-Step Win):** Execute the already-diagnosed 4-step fix in [engine_observatory_activation_plan.md](https://github.com/mischa-thisness/physproof-forge/blob/main/docs/research/engine_observatory_activation_plan.md) (`engine-attest.yml` header-driven R2 key + `ENGINE_ATTEST_PUBKEY` pin in `wrangler.jsonc` + attested `engine.bin` & `engine-nodes-1.bin`) so `#engine` lights up alongside `#lab`.

#### 3.2 `#lab` v2 (`ppl-lab-v2`): The 3-Deck Empirical Observatory
Lazy-loaded only when `#lab` (`7` / `E`) is opened, backed by compact `/lab-atlas.bin` (or `/lab.json` v2 manifest + per-experiment lazy JSON/binary shards) rendered through `#![no_std]` `ui.wasm` + Web Workers `kernel.wasm` (`nanoda_lib 0.4.33`):

- **Deck 1 — Empirical Atlas & Cross-Domain Measure Bridges (All 262 Predictions + 157 Refutations):**
  - Searchable, domain-filterable **Residual Pull & Consistency Plot** (`(x_obs - x_theory) / σ_obs`) across all 7 physics domains, with 1-click links to the beautified Lean 4 theorem, DOI citation, and rival theories refuted by that datum.
  - Interactive **4-Bridge Overdetermination Map** ($\alpha$, $V_{ud}/\tau_n$, Kerr Horizon/Ringdown/Shadow, $H_0/S_8$): click a physical constant to inspect every independent formal theorem and experimental band constraining it, highlighting both sub-ppm agreement and active $>3\sigma$ frontier anomalies.
- **Deck 2 — Raw-Data & Posterior Verification Suites (`E4` & `E3.5` Labs):**
  - Multi-experiment laboratory switcher upgrading the existing 4-tab bar in [lab.js](https://github.com/mischa-thisness/physproof-live/blob/main/public/lab.js#L396-L404):
    1. *Bell Nonlocality (`E4`)*: Hensen 2015 Delft NV (live in-RAM `.zip` drop) + Shalm 2015 NIST 2.03 GB GPU-reduced Merkle certificate.
    2. *Black-Hole Ringdown & Area Law (`E3.5`/`E4`)*: `GW150914`, `GW250114` `(220+221)` QNM spectroscopy & `GWTC-4.0` catalog Hawking Area e-process + client-side GWOSC JSON/HDF5 summary verifier.
    3. *Collider Resonance & Anomaly Lab (`E4`)*: CERN Open Data CC0 dimuon invariant-mass spectrum + Class A gauge-anomaly & `Z'` exclusion verifier.
    4. *Thermodynamics, Metrology & Silicon (`Dual B3+E3/E4`)*: Unified Landauer optical-trap calorimeter + Heisenberg SQL metrology + `PhysProof-SoC` MAC61 / Symplectic Shadow labs.
- **Deck 3 — GPU Discovery Campaigns & Pre-Registered "Killer Experiment" (`ξ*`) Ledger:**
  - Displays attested Colab GPU run cards (dataset SHA-256, SPDX license, events crunched, compute telemetry, 4-diagnostic Occam panel, and explicit green **Class A Kernel-Verified** vs. amber **Class C Empirical** badges) plus a public **Pre-Registration Vault** listing SHA-256-locked predictions awaiting upcoming experimental releases.

---

## 3. Recommended Execution Roadmap (`/deep-research` → `/council` → Build)

> [!TIP]
> Running **Deep Research** *before* the **Executive Council** pass ensures every counselor debates verified late-2026 dataset URLs, exact byte sizes, SPDX licenses, Colab GPU throughput benchmarks, and real physics tension opportunities rather than guesses.

| Phase | Action & Workflow | Concrete Deliverables |
| :---: | :--- | :--- |
| **Phase 1** | **Tier 2/3 `/deep-research` Pass**<br>*(4 Parallel Primary-Source Scouts + Disconfirmation Skeptic)* | **Dossier [`DR-20261214-CE6C`](../research/DR-20261214-CE6C_colab_gpu_empirical_bridges_and_lab_v2.md):**<br>1. *Scout 1 (Big Open Datasets & SPDX):* Exact URLs, schemas, sizes, and CC0/US-Gov/CC-BY status for NIST Shalm 2.03 GB HDF5, GWOSC O4/GWTC-4.0, CERN Open Data CC0 NanoAOD/dimuon, ACT DR6/DESI/MAST JWST, and open QPU shot archives.<br>2. *Scout 2 (Cross-Domain Measure Bridges & Real Physics Anomalies):* Exact equations & 2025–2026 experimental status for the $\alpha$ Rb/Cs/$a_e$ tension, $\tau_n$/$V_{ud}$ Cabibbo anomaly, GWTC-4.0 Kerr QNM/Hawking area tests, and $H_0/S_8/w_0w_a$ tensions.<br>3. *Scout 3 (Colab GPU Pipeline & Kernel Boundary):* Optimal JAX/CUDA/Arrow/HDF5 reduction architecture + Merkle/sufficient-statistic bridge into `Init`-only `MicroKernel` / `MeasurementEllipsoid` (`< 450 KB` gz `nanoda_lib` Wasm closure).<br>4. *Scout 4 (`physproof-live` `#lab` v2 UX & Binary Schema):* Zero-cold-boot `ppl-lab-v2` binary/JSON shard spec extracting all 262 + 95 + 62 `Omnibus.lean` records + bridge metadata. |
| **Phase 2** | **Tier 2 `/council` Pass**<br>*(5 Core Seats + Scientific Auditor + Capital/ROI Allocator)* | **Council Verdict [`CNL-20261214-15F6`](../council/CNL-20261214-15F6_empirical_grounding_colab_gpu_and_lab_v2.md):**<br>Locks the 4-Wave DAG (`W0 -> W1 -> W2 -> W3`), Two-Lane Colab GPU budget envelope (`<= 40 CU` program cap + in-VM TTL self-kill watchdog), `MeasurementEllipsoid` vs. scalar `Omnibus` design, `ppl-lab-v2` 3-shard wire format, and `#index` `+0 B` cold-boot isolation. |
| **Phase 3** | **Quick Wins & Schema Foundation**<br>(`physproof-live` + `PhysProof`) | 1. Ship the 4-step `#engine` activation (`engine.bin` live on R2) + `#lab/quest` live expedition subpage.<br>2. Build deterministic `Omnibus.lean` → `lab-omnibus.json` extractor (all 262 predictions + 95 refutations + 62 bands + 4 Cross-Domain Measure Bridges).<br>3. Quarantine 4 internal circularities (`PriorRegime`) & harden `MicroKernel.lean` (`fastPow2`). |
| **Phase 4** | **Colab GPU Big-Data Campaigns (`W2–W3`)** | Execute all 5 GPU campaigns (**C1** NIST Photonic Bell `E4`, **C5** 6x QPU Shot Archives `E3.5`, **C3a/b** CERN CC0 Dimuon `E4` + LQ `E3.5`, **C4** JAX Cosmology `E3.5`, **C2** `GW250114`/`GWTC-4.0` Kerr Area `E4`/`E3.5`), emit Lean 4.36 certificates, verify on Colab High-RAM + `nanoda_lib` Wasm. |
| **Phase 5** | **`#lab` v2 (`ppl-lab-v2`) Live Launch & Audit** | Ship the 5-Lens `#lab` v2 Observatory + `#lab/quest` on `https://physproof.thisness.us/#lab`, run blind 3-mode `/lean-audit` + UI/Wasm budget checks (`+0 B` cold boot, `0` SPDX/PII leaks), and publish pre-registered `ProspectivePreCommitted` commitments. |

---

## 4. Resolved Alignment Decisions (Ratified in `CNL-20261214-15F6`)

1. **Scope — All 5 Campaigns & All 4 Measure Bridges:** All 5 GPU campaigns (**C1–C5**) and all 4 Cross-Domain Measure Bridges (**B1–B4**) are ratified across a decoupled 4-Wave DAG (`W0 -> W1 -> W2 -> W3`).
2. **Compute — 100% Colab-GPU-First (`0%` Daytime Workstation Load):** Human-directed experimental dataset campaigns run on dedicated Colab CPU High-RAM (`0.26 CU/hr`), L4 (`2.33 CU/hr`), and FP64 A100/H100 (`11.77–14.50 CU/hr`) runtimes under `<= 15 CU/run`, `<= 25 CU/day`, and `<= 40 CU` program circuit-breakers + in-VM TTL self-kill watchdogs (local workstation GPU strictly optional overnight `01:00–07:00`).
3. **Website UX — Consolidate Inside `#lab` v2 & `#lab/quest` (`#index` Untouched):** Keep `#index` (`/`) at `+0 B` cold boot with its 6-cell compiler HUD untouched, and consolidate all empirical grounding inside `#lab` v2 (`ppl-lab-v2`) plus the live `#lab/quest` expedition subpage.
