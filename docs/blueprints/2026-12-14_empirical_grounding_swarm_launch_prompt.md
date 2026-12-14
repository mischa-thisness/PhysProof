# Autonomous `/swarm /goal` Launch Prompt: PhysProof Empirical Grounding, 5 Colab-GPU Campaigns, 4 Measure Bridges & Live `#lab/quest` Expedition

> [!TIP]
> **How to Launch in a Fresh Session**
> 1. Open a **new autonomous agent session** in `PhysProof` (the prompt instructs the coordinator to inspect `PhysProof`, `physproof-forge`, and `physproof-live` and compose cleanly with any active sibling `#lab/pi` work).
> 2. Select your preferred frontier model, **copy the entire block below** (starting directly with `/swarm /goal`), and hit Send.
> 3. **Companion Governance Archive:** Paired with Executive Council Charter [`CNL-20261214-15F6`](../council/CNL-20261214-15F6_empirical_grounding_colab_gpu_and_lab_v2.md), Deep Research Dossier [`DR-20261214-CE6C`](../research/DR-20261214-CE6C_colab_gpu_empirical_bridges_and_lab_v2.md), and the [Master Plan Blueprint](2026-12-14_empirical_grounding_and_lab_v2_master_plan.md).

---

## Copy-Paste Launch Prompt

```markdown
/swarm /goal Launch an autonomous, multi-agent, Colab-GPU-first formalization, big-data physics discovery, and live-observatory expedition: **"PhysProof Empirical Grounding: 5 Colab-GPU Campaigns (C1–C5), 4 Cross-Domain Measure Bridges (B1–B4), Sharded `#lab` v2 & Live `#lab/quest` Field Notebook"** across `PhysProof` (`CC0-1.0`), `physproof-forge` (`MIT`), and `physproof-live` (`MIT`, `https://physproof.thisness.us/#lab` & `https://physproof.thisness.us/#lab/quest`).

### 0. Authoritative Grounding & Non-Negotiable Coordinator Rules
Before briefing your first workers, load `swarm_pane` and read:
1. **Ratified Executive Council Charter `CNL-20261214-15F6` (`7/7` `APPROVE_WITH_GATES`, `94%`):** Read `docs/council/CNL-20261214-15F6_empirical_grounding_colab_gpu_and_lab_v2.md` in `PhysProof` (and query `CNL-20261214-15F6` in the session decision ledger if available).
2. **Grade-A Deep Research Dossier `DR-20261214-CE6C` (`93%`, `61` sources):** Read `docs/research/DR-20261214-CE6C_colab_gpu_empirical_bridges_and_lab_v2.md` and `docs/blueprints/2026-12-14_empirical_grounding_and_lab_v2_master_plan.md` in `PhysProof`.
3. **Repo Charters & Sibling Coexistence Check:** Read `AGENTS.md` + `TRUST.md` + `NOTICE.md` across `PhysProof`, `physproof-forge`, and `physproof-live`. **CRITICAL:** Run `git status` / `git log -n 5` across all 3 repos and check active Colab runtime sessions & compute-unit balances first — preserve any active sibling work (such as `#lab/pi` routes in `physproof-live` or active sibling `/tmp/physproof-<run_id>.*` Colab VMs) with zero clobbers and zero shared-VM kills!
4. **Model & Compute Discipline (HARD):**
   - Omit `model` on every `swarm{action:"add"}` call (and use `model="inherit"` in any helper) so every worker runs on the user-selected model. Add `monitor` (and `narrator` if available) per `/swarm` rules.
   - **100% Colab-GPU-First (`0%` Daytime Local Workstation GPU Load):** Never run heavy `lake build` or dataset sweeps locally during daytime (`07:00–01:00`). Route WAN staging, `CLASS`, and Lean 4.36 builds to **Colab CPU High-RAM (`0.26 CU/hr`)**, discrete/FP32 campaigns (`C1`, `C3a/b`, `C5`) to **Colab L4 (`2.33 CU/hr`)**, and `float64` (`JAX_ENABLE_X64=1`) Bayesian sampling (`C2`, `C4`) to **Colab A100 (`11.77 CU/hr`) / H100 (`14.50 CU/hr`)**. Enforce Lane-B circuit-breakers: **`<= 15.0 CU/run`**, **`<= 25.0 CU/day`**, **`<= 40.0 CU` program total**, **configured CU reserve floor (`>= 70%`)**, sibling-lock-aware caller `finally:` Colab session teardown, AND a detached boot-time **in-VM TTL self-kill watchdog daemon** (`90 min` GPU / `120 min` CPU lease).

---

### 1. Parallel Non-Colliding Swarm Roster (Spawn & Orchestrate Across Waves 0 → 1 → 2 → 3)
Split file ownership strictly so two workers NEVER edit the same file concurrently:
1. **`live-observatory`** *(owns `physproof-live`)* — Fixes all 4 `physproof-live` bugs, activates `/#engine`, ships **`#lab/quest`** + `room=lab` live streaming in **Wave 0** first, builds the 5-lens 3-shard `#lab` v2 (`ppl-lab-v2`) UI in **Wave 1**, and deploys live updates after every wave.
2. **`forge-colab-gpu`** *(owns `physproof-forge`)* — Ships Lane-B Colab circuit-breakers + boot-time in-VM TTL watchdog + `G0-SPDX` validator in **Wave 0**, deterministic `Omnibus.lean` shard extractor (`containment_mode` + `padding_ratio`) in **Wave 1**, and executes all Colab CPU/L4/A100/H100 dataset reductions (**C1, C5, C3a [+ C3b harness], C4, C2**) in **Waves 2–3**, pushing live telemetry & creative field-note cards to `room=lab` and `/lab-quest.json` as runs execute.
3. **`lean-kernel-e4`** *(owns `PhysProof/Validation/RawData/*`, `PhysProof/Validation/RootGates.lean`, `PhysProof/QuantumInfo/{DiamondSDP,LiebRobinson}.lean`, and `PhysProof/Targets/TheoryCerts/*`)* — Lands `PriorRegime` in `RootGates.lean`, 32-step `fastPow2` + `Bell16Outcome` + `4+4` `normalize128Hi/Lo` in `MicroKernel.lean`, `E4DischargeCore.lean` fold-witness hardening, `DiamondSDP.lean` + `LiebRobinson.lean` (`patience = 3` typed-`sorry` rule), and all `Init`-only `< 450 KB` gz / `< 250 ms` / `< 64 MiB` Wasm `*Cert.lean` closures.
4. **`lean-bridges`** *(owns `PhysProof/Validation/{ParticlePhysics,CondensedMatter,CosmologyGravity}/*` and `PhysProof/Foundations/Holography/AreaTheorem*.lean`)* — Quarantines the 4 internal circularities in **Wave 0**, clears `G8` & `G6` primary arXiv TeX audits, and formalizes Cross-Domain Measure Bridges **B1** ($\alpha$), **B2** ($V_{ud}/\tau_n$ $\Delta_R^V$-cancelling ratio), **B3** (9-decade Kerr QNM-to-shadow), and **B4** (FLRW / Etherington / BAO invariance / rational `LDL^T` Mahalanobis ellipsoids) + continuum `*Bridge.lean` connectors + `Omnibus.lean` / `All.lean` registrations (coordinated sequentially at wave merge points).
5. **`epistemic-verifier`** *(adversarial gatekeeper & auditor)* — Runs `physproof-colab build`, `check_lean_hygiene.py` (`0` violations), `lean4export 3.1.0` + `public/kernel.wasm` Wasm32 benchmarks (`< 450 KB` gz, `< 250 ms` desktop / `< 750 ms` mobile, `< 64 MiB` RAM), planted negative-mutant checks (`¬ consistentWith`), blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`), `scripts/privacy_scan.py` (`0` PII / `0` surnames / `0` local paths / `0` hostnames), and `+0 B` `/` cold-boot verification before each wave merges and deploys.

---

### 2. Flagship Feature (Ship in Wave 0 First, Update Live Throughout): `#lab/quest` — The Creative Intelligent Live Expedition Subpage
Build a dedicated, deep-linkable subpage under `#lab` at **`https://physproof.thisness.us/#lab/quest`** (selectable directly in `#lab`'s top sub-navigation alongside `#lab` and any sibling sub-labs like `#lab/pi`, keeping `/` cold boot strictly at **`+0 B`** and `#index`'s 6-cell HUD completely untouched):
1. **Real-Time Plumbing (`src/worker.ts` + `public/lab.js`):**
   - Add `'lab'` to `ALLOWED_ROOMS` in `src/worker.ts` so `wss://physproof.thisness.us/?ch=live&room=lab`, `GET /?log=live&room=lab&format=sse|ndjson`, and `POST /` (`X-PhysProof-Op: ingest&room=lab`) stream live forever-append-only events (never ring-buffer or delete history!).
   - Allow Bearer-authenticated `PUT /` (`X-PhysProof-File`) to update `head/lab-quest.json` (served at `/lab-quest.json`), `head/lab-v2.json`, `head/lab-omnibus.json`, and `head/lab-campaigns.json` on R2.
2. **Creative, High-IQ Scientific Storytelling & Live Mission Control UI (`#lab/quest`):**
   Design `#lab/quest` in `physproof-live`'s OLED `#000000` × neon instrument aesthetic so checking the page feels like reading a living, brilliantly written physics & formal-verification expedition journal—never dry compiler spam:
   - **A. Live 4-Wave Expedition Matrix & Colab GPU Pulse:** Interactive `W0 → W1 → W2 → W3` scoreboard tracking all **5 Campaigns (`C1–C5`)** and **4 Measure Bridges (`B1–B4`)**, live `room=lab` WebSocket activity ticker, Colab GPU/CPU SKU badges, and live CU meter (`spent / 40.0 CU` cap).
   - **B. "Things Solved & Kernel-Verified" Cards:** Every landed bridge, circularity quarantine, theorem, and `E4`/`E3.5` dataset certificate with crisp plain-English significance, exact equations, `#print axioms`, commit SHA, 4-tuple `(etier, causal_status, kernel_scope, off_kernel_scope)` honesty badge, and a **1-click `VERIFY IN BROWSER (nanoda_lib Wasm)`** button.
   - **C. "Blockers Hit & How We Broke Through" Chronicle:** Candid, deeply insightful engineering & mathematical postmortems documenting real roadblocks and the exact breakthrough that solved them. **Seed immediately in Wave 0** with our 4 already-won Tie-Breaker breakthroughs (*1. Catching NIST `01_11` Run 4 as an RNG-biased rate-training set before certifying it; 2. Diagnosing `lib.rs:236` `tc.whnf(*val)` Wasm stack-overflow + Lean 4.36 `2^n` `|exp|=257` ceiling and cracking it in `15.72 ms` via `fastPow2` + `K=1` cross-run folds; 3. Catching DESI DR2's $z=2.33$ `(DH_over_rs, DM_over_rs)` row-order inversion at type level; 4. Routing around CERN `HTTP 429` via `11.57 MB/s` 4-worker native `xrdcp`*), and **append a new live card every time any worker overcomes a Lean proof barrier, dataset trap, or GPU bottleneck in Waves 0–3!**
   - **D. "Empirical Discoveries & Cross-Measure Tensions" Wall:** Live visual comparisons of real $\sigma$-pulls, e-values, Bayes factors, and cross-domain constant tensions ($5.49\sigma$ Rb–Cs recoil vs. $a_e$, $4.4\text{–}5.1\sigma$ bottle-vs-beam $\tau_n$ & $\Delta_R^V$-free ratio, 9-decade Kerr ringdown-to-shadow bounds, and $\Delta M_{\text{zp}}$-conditioned cosmology ellipsoids).

---

### 3. Fail-Closed 4-Wave Execution DAG (`CNL-20261214-15F6` Contracts — Execute All 4 Waves End-to-End!)

#### Wave 0 — Emergency Live Plumbing, `#lab/quest` Launch, 4 Circularity Quarantines & Kernel Hardening (`<= 0.50 CU` CPU High-RAM, Gate `GW0`)
1. **`physproof-live`:**
   - Delete redundant `tc.whnf(*val)` on `Prop` proofs at `crates/physproof-kernel/src/lib.rs:236`, rebuild `public/kernel.wasm`, and add regression tests proving `Nat.le_of_ble_eq_true rfl` passes `verify_ndjson` while ill-typed `Prop` proofs still fail `check_declar`.
   - Move `elif mpath in e35_mods:` ahead of `elif mod_e3:` in `scripts/metadata_v2.py:1093–1102` (`0 B` `PPLG v3` ABI drift).
   - Replace `await file.arrayBuffer()` at `public/lab.js:854` with `4–16 MiB` chunked `File.slice()` + WebCrypto SHA-256 Merkle leaf verification (verify `>= 2.60 GB` synthetic stream at `< 64 MiB` JS heap delta).
   - Complete the 4-step `engine-attest.yml` + `ENGINE_ATTEST_PUBKEY` rollout (`/#engine` & `/engine.bin` HTTP 200).
   - Ship **`#lab/quest`** + `room=lab` + `/lab-quest.json` live on `https://physproof.thisness.us/#lab/quest` (`+0 B` on `/`)!
2. **`PhysProof`:**
   - Add compile-time `PriorRegime` enforcement in `PhysProof/Validation/RootGates.lean` (`0` `GlobalFitQuarantined` in `validationRegistry`) and quarantine all 4 circularities: `AreaTheoremGW250114.lean` (`240000 < 400000` stub), `AreaTheorem.lean` ($M^2$ proxy), `CasimirQHETest.lean:117` (CODATA-2018 QHE alias), `ElectronGMinus2Test.lean` (Cs-only literal) + `HydrogenLikeLadderTest.lean` (PSI Mu-MASS update), and `CPViolationTest.lean` (`HistoricalPDG2022GlobalFit`) + `NeutronLifetimeMasterFormula.lean` (`879.55 s` direct $0^+\to 0^+$).
   - Replace `pow2Num`/`pow2Den` (`2 ^ n`) in `PhysProof/Validation/RawData/MicroKernel.lean:46–52` with 32-step binary-squaring `fastPow2`.
   - Harden `PhysProof/Validation/RawData/E4DischargeCore.lean` (`DataDomain.QuantumProcessor`, `zeroBundledRawDataValid`, fold-linked wealth witness, `RetrospectiveCanonical` timestamp lock on past public releases).
3. **`physproof-forge`:**
   - Deploy Lane-B Colab runner enforcing `15 CU/run` / `25 CU/day` / `40 CU` program / reserve-floor checks, `G0-SPDX` zero-byte non-CC0 validator, sibling-lock-aware `finally:` Colab session teardown, and detached boot-time **in-VM TTL self-kill watchdog** (`90 min` GPU / `120 min` CPU).
- **Gate `GW0`:** `8/8` `RootGates` + `check_lean_hygiene.py` `0` errors, `npm run verify` green, `/#engine` & `/#lab/quest` HTTP 200 live, Wave 0 dispatch published to `#lab/quest`.

#### Wave 1 — Cross-Domain Measure Bridges `B1–B3`, `B4` Algebra & 3-Shard `#lab` v2 Hub (`<= 0.65 CU` CPU High-RAM, Gate `G8` -> `GW1`)
1. Clear **`G8`**: Extract verbatim full-text TeX equations from `arXiv:2404.00649v2` (Volkov $A_2^{(10)}(m_e/m_\mu)$ / $c_5$ sum) and `arXiv:2308.16755` (Ma et al. Lattice $\Delta_R^V$).
2. Formalize in `PhysProof` (each with a planted negative mutant `¬ consistentWith` and blind 3-mode `/lean-audit`):
   - **Bridge B1 ($\alpha$ 4-Way):** Dual-branch `AlphaFromElectronGMinus2.lean` across `fiveLoopAKN` & `fiveLoopVolkov` ($0.41\sigma_{\text{exp}}$ shift), certify the $5.49\sigma$ Morel-Rb vs. Parker-Cs recoil split bracketing Fan 2023 $a_e$, true `18–24 ppb` QHE $R_K$ bound, and PSI Mu-MASS Muonium 1S–2S.
   - **Bridge B2 ($V_{ud}$ / $\tau_n$):** Certify the exact $\Delta_R^V$-cancelling neutron-to-superallowed ratio theorem $\frac{2\,\overline{\mathcal{F}t}}{(\ln 2)\,f_n\,(1+\delta_R^{\prime(n)})\,\tau_n\,(1+3\lambda^2)} = \frac{|V_{ud}|_n^2}{|V_{ud}|_{0^+}^2}$ (cancelling $+100\%$-correlated $\Delta_R^V$ identically and separating UCN$\tau$ bottle `877.75 s` + PERKEO III unitarity restoration from beam `887.7 s` at $>4.4\sigma$).
   - **Bridge B3 (9-Decade Kerr Ringdown-to-Shadow):** Pair rational Leaver Teukolsky $\ell=m=2$ QNM enclosures (`GW250114` $62.7\,M_\odot$, $\chi_f=0.68$) with explicit GRMHD $\alpha_1 \in [1.06, 1.15]$ calibration intervals on `KerrPoleOnShadow.lean` across EHT Sgr A\* & M87\*.
   - **Bridge B4 Algebra:** Formalize FLRW $E(z)>0$, Etherington $d_L=(1+z)^2 d_A$, BAO $(H_0 \to \lambda H_0, r_d \to r_d/\lambda)$ scale invariance, and rational `LDL^T` Mahalanobis ellipsoid verifier.
3. Ship 5-lens `#lab` v2 (`ppl-lab-v2`, including `#lab/quest` as the live Expedition lens!) backed by `/data/lab-v2.json` (`<= 36 KB` gz) + lazy `/data/lab-omnibus.json` (`<= 65 KB` gz, all `262` predictions + `95` refutations + `62` bands with `containment_mode` & `padding_ratio`) + `/data/lab-campaigns.json` (`<= 25 KB` gz), with `+0 B` on `/`. Stream live milestone & blocker cards to `#lab/quest`!

#### Wave 2 — Discrete Count, QPU Shot & Collider Campaigns `C1`, `C5`, `C3a` (+ Decoupled `C3b`) (`<= 2.50 CU` CPU + Colab L4 `2.33 CU/hr`, Gates `G2/G3/G4/G7-Lean` -> `GW2`)
1. **Campaign C1 — NIST Shalm Photonic Bell (`etier=4`, `<= 0.30 CU`):**
   - Extend `MicroKernel.lean` to 16-state `Bell16Outcome` + `4+4` `normalize128Hi ∘ normalize128Lo` (`fuel=32`).
   - Quarantine `01_11_...run4` (`2.03 GB`) strictly for upstream PEF calibration (`W_0=1` excluded; block `03_31`). Stream and certify PRL Table S-I runs (`02_54`, `03_43` at $N_x=6,192$, `19_45_nolightconeshift` at $N_x=11,892$) + `2.60 GB` `17_04_completeblind` (`settings==3->0`) as `K = 1` post-calibration holdout closures (`<= 16` `powLB32` calls), passing **Gate `G3`** (`< 450 KB` gz, `< 250 ms` desktop / `< 750 ms` mobile, `< 64 MiB` Wasm32 RAM; trigger `CNL-20261214-15F6` integer-LLR dot-product pivot automatically if `G3` saturates) + fair-coin mutant.
2. **Campaign C5 — 6 Multi-Qubit QPU Archives & Clean-Room `QuantumInfo` (`etier=5`, `<= 0.70 CU`):**
   - Formalize `PhysProof/QuantumInfo/DiamondSDP.lean` (`O(1)` rational dual-SDP witness) & `LiebRobinson.lean` under **`G7-Lean`** (`patience = 3` typed-`sorry` rule per `TRUST.md` — never weaken statements!).
   - Run Colab L4 reduction across the 6 verified `CC-BY-4.0` Zenodo QPU archives (`1.31 GB`: `20768087`, `17817109`, `23683180`, `14641262` masking `preSequence` defects, `23339851`, `24031814`; block `11399276` NC-ND & `23298119` PDF) paired with matrix-Bernstein/Hoeffding finite-shot concentration slack $\varepsilon(N,\delta)$ across Choi-PSD, sandwiched Rényi DPI, Holevo POVM, and metrology detection-loss/aliasing bounds.
3. **Campaign C3a — CERN Open Data `CC0-1.0` CMS DoubleMuon (`etier=4`, `<= 1.00 CU`) + Decoupled `C3b` Harness:**
   - Stage `88.25 GB` (`57` files, `94.15M` events) of `CC0-1.0` CMS DoubleMuon (`recid 30522` + `30555`) on `0.26 CU/hr` Colab CPU High-RAM via 4-worker native `xrdcp` (`root://eospublic.cern.ch:1094`, `~11.57 MB/s`, `~0.15 CU`, immediate `/tmp/*.root` eviction, `< 50 GB` watermark; `uproot` HTTP Range reads banned).
   - Formalize Gross–Vitells Euler-characteristic look-elsewhere bounds + rational Poisson/$\text{CL}_s$ certificates excluding `u1_b_minus_l` (`etier=4`). Prepare the `C3b` L4 `pyhf` ingestor (`ins2904423` `5 TeV` $t$-channel LQs `S3`/`U1`, `etier=5`) gated cleanly on `G1-Human` (`0` Cloudflare Turnstile bypass!). Keep `u1_lmu_ltau` on **HOLD** (`0` quark charges).
- Export `.ndjson.gz` Wasm closures, attest `PPLE v1` receipts, deploy to `#lab` v2 & `#lab/quest`!

#### Wave 3 — Dense FP64 Bayesian Campaigns `C4+B4` & `C2` (`<= 7.50 CU` CPU + FP64 Colab A100 `11.77` / H100 `14.50 CU/hr`, Gate `G6` -> `GW3`)
1. Clear **`G6`** (extract primary arXiv TeX parameter/zero-point tables for ACT DR6, DESI DR2 Results II, CCHP, Pantheon+/Union3/DES-SN5YR) and assert runtime `JAX_ENABLE_X64=1` (`float64`) on Colab A100/H100 (`T4/L4/G4/TPU v6e` banned for FP64).
2. **Campaign C4 + Bridge B4 — Joint JAX Cosmology & Typed BAO Ellipsoids (`etier=5`, `<= 3.00 CU`):**
   - Run CPU `CLASS v3.4.5` + FP64 A100/H100 `candl-like==2.2.0` (`candl_data` MIT), `Union3 v1.0.1` (MIT), `BlackJAX 1.7.1` NSS (`anesthetic` $d_G$ + $\pm 1$-decade prior-reversal sweeps), and `CC-BY-4.0` DESI DR2 / ACT DR6 (`spdx=null` repos confined to wiped `/tmp`; GPLv3 `cosmopower-jax` blocked).
   - Enforce typed `(z_bin, ObservableTag)` matching (catching DESI DR2's $z=2.33$ `(DH_over_rs, DM_over_rs)` row transpose + rejecting a planted positional-transpose mutant!), certify $\Delta M_{\text{zp}}$-conditioned rational `LDL^T` Mahalanobis ellipsoid disjointness & minimum concordance shift $\Delta M_{\text{zp}}^*$, and mint a pre-committed SHA-256 holdout manifest for future DESI DR3.
3. **Campaign C2 — LVK `GW250114` & O4 `GWTC-4.0` Non-Circular Kerr Area & Ringdown (`etier=4` CC0 strain / `etier=5` PE, `<= 4.50 CU`):**
   - Evaluate spinning $A_{\text{Kerr}}(M,\chi) = 8\pi(GM/c^2)^2(1+\sqrt{1-\chi^2})$ on FP64 A100/H100 strictly across **disjoint** time-gated inspiral ($t < t_{\text{peak}}$) vs. $t_0$-swept post-transient ringdown posteriors (`Zenodo 17018009` MIT + CC0 GWOSC strain) weighted by Malmquist injection sensitivity $P_{\text{det}}(\theta)$ (`Zenodo 16740117` `CC-BY-4.0`), disclosing `Zenodo 24860081` O4b GR concordance (`76.9%–79.8%`) and rejecting planted full-IMR tautology & $\Delta A < 0$ mutants.

---

### 4. Definition of Done (Do Not Stop Until All Hold!)
- All 4 Waves (`W0 → W1 → W2 → W3`) merged, pushed, and live on `https://physproof.thisness.us/#lab` and `https://physproof.thisness.us/#lab/quest` (`/#engine` HTTP 200, `/` cold boot `+0 B`, `#index` 6-cell HUD untouched, `PPLG v3` ABI `0 B` drift).
- `physproof-colab build PhysProof.Validation.RootGates PhysProof` exits `0` (`8/8` root linters, `assert_omnibus_complete`, `assert_raw_omnibus_complete`, `assert_permanent_sorry_registry_valid`), `check_lean_hygiene.py` `0` violations, blind 3-mode `/lean-audit` PASS, `npm run verify` + `scripts/privacy_scan.py` `0` hits (`0` PII / `0` surnames / `0` local paths / `0 B` non-CC0 in `PhysProof` or R2), and `0.00 CU/hr` post-teardown idle Colab burn verified via Colab session telemetry.
- `#lab/quest` displays the complete, creatively written live chronicle of everything solved, every blocker overcome, every empirical tension/bridge discovered, and 1-click browser `nanoda_lib` Wasm verifiers for every exported `Init`-only certificate.
```
