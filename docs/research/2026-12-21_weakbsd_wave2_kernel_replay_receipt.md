# Campaign Receipt: `CNL-20261220-BEA0` Wave 2 — Full 14,695-Module Independent Kernel Replay & Stock `leanchecker --fresh` Verification of OpenAI `WeakBSD` (`Family 386`)

**Status:** **`KERNEL_REPLAYED`** *(upgraded from Wave 0–1 `STATIC_AUDITED · REPLAY_PENDING`)* · **Council Charter:** [`CNL-20261220-BEA0`](../council/CNL-20261220-BEA0_bsd_family386_synthesis.md) · **Baseline Audit:** [`DR-20261220-6205`](DR-20261220-6205_openai_bsd_family386_audit_synthesis.md)  
**As of:** `2026-12-21` · **Author:** **M-Gemini** (`mischa-thisness`) · **Kernel Authority of Harness:** `0` *(zero proof-kernel authority; independent stock Lean `v4.34.1` kernel only)*  
**Pinned Upstream Target:** [`openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean) (`git status --porcelain` empty) · **Unpatched Mathlib:** `d13f23b723b8a846827a245b89c10fc7d3f11612` (`8,548` official `.olean`s, `git status --porcelain` empty) · **Stock Toolchain:** `leanprover/lean4:v4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`, Release)

---

## 1. Executive Verdict & Epistemic Boundary

> [!IMPORTANT]
> **Top-Line Independent Kernel Replay Verdict (`KERNEL_REPLAYED`):**
> 1. **100% Complete Independent `.olean` Build (`14,695 / 14,695`):** Reconstructed all `14,694` transitive `OAI.*` modules plus `ComparatorChallenges.BSD` from pinned upstream source on ephemeral cloud VMs (`WeakBSD.trace`: `synthetic: false`, `0` warnings, `0` `sorry`), archived and SHA-256-verified at `2,754,757,069 B` (`sha256 = 3fd9c8075880a73b386f1d571d6b5d85ef4d5c93647fd2e7a0e007cc4d05c39e`) with zero VM secrets via host-minted single-object GCS V4 Signed URLs.
> 2. **100% Stock Unmodified `leanchecker --fresh` PASS (`rc = 0`):** Independently re-checked the entire transitive kernel closure via canonical stock `leanprover/lean4:v4.34.1` `lake env leanchecker --fresh OAI.NumberTheory.BSD.WeakBSD` on a `251.69 GiB` RAM, `32`-vCPU zero-service-account Linux VM (`vm.max_map_count = 262144`, **zero `LD_PRELOAD`**, **zero `GLIBC_TUNABLES` overrides**, **zero patches**). The run exited **`rc = 0` in `7,435.6 s` (`123.9 min`)** after clearing a **`158.97 GiB` process `VmHWM` (`149.19 GiB` system RSS) `RADCOM` reduction peak at minute `113.5`** and peaking at **`129,891` native Linux VMAs**.
> 3. **Exact Standard Axioms & Clay / Formal-Conjectures Definitional Equivalence (`rc = 0`):** Verified fresh source elaboration of `OAI/NumberTheory/BSD/WeakBSD.lean` (`rc = 0` in `96.1 s` under `MMAP=OFF` on Colab `50.99 GiB`, and `rc = 0` in `11.2 s` natively on `251.69 GiB`) plus module-mode `#print axioms` and direct definitional type-equivalence (`weakBSD_matches_clay_statement`) against the exact Clay / `google-deepmind/formal-conjectures` `WeakBSD` statement (`rc = 0` in `99.8 s` on Colab and `10.3 s` natively). Both `WeierstrassCurve.Affine.Rat.weakBSD` and `weakBSD_matches_clay_statement` depend **strictly on `[propext, Classical.choice, Quot.sound]`** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
> 4. **Strict Scoped `radcomOptions` & Zero Global Leaks:** Automated host-side `lakefile.lean` auditing verified `radcomOptions` remains confined to `OAI.NumberTheory.BSD.RADCOM` and `OAI.NumberTheory.BSD.RADCOM.Chase` (`precompileModules := true` confined to `lean_lib:OAI.NumberTheory.BSD.RADCOM.Chase`, `0` global leak violations).

### What `KERNEL_REPLAYED` Does — and Does Not — Certify

- **Certified:** Independent machine-checked deductive soundness of `WeierstrassCurve.Affine.Rat.weakBSD` in stock `leanprover/lean4:v4.34.1` against the exact Clay / Formal-Conjectures statement over completely unpatched `Mathlib @ d13f23b723b8`, corroborated across both independent source compilation (`14,695 / 14,695` `.olean`s) and full stock unmodified `leanchecker --fresh` replay (`rc = 0`), with zero `sorry`, zero custom axioms, and zero compiler-trust escape hatches.
- **Not Certified / Unchanged Boundaries:**
  - **Human Analytic-NT Peer Review:** Independent kernel replay validates formal deductive soundness, not human mathematical refereeing of the 896-page prose manuscript (`bsd_main.tex`) or readability of its 10-rung ultralimit exposition.
  - **Non-Lean Kernel Replay (`nanoda_lib`):** `nanoda_lib 0.4.33` remains unable to ingest multi-GB `WeakBSD` NDJSON exports (`nanoda_lib#85/#87/#102`, `enable_nanoda: false` upstream); independent Rust/Wasm checking of `WeakBSD` remains an upstream toolchain frontier.
  - **Zero-Vendoring & `RH` Quarantine Preserved:** `PhysProof` still adds **`+0 B`** of third-party `Apache-2.0` `BSD` vendor bloat (linking upstream files strictly via the single-SHA read-through proxy `#17 openai-math`), and `riemann_hypothesis_axiom` remains frozen under Gate `G6` per [`DR-20261214-6434`](DR-20261214-6434_rh_quantum_chaos_atg_physproof.md).

---

## 2. Four-Phase End-to-End Verification Matrix

Every phase ran on ephemeral, zero-secret cloud VMs using object-scoped GCS V4 Signed URLs and host-relayed `room="engine"` rollups (`physproof-forge/campaigns/weakbsd_replay_runner.py`), terminating all owned VMs cleanly upon exit (`$0.00` net out-of-pocket USD spend).

| Phase | Cloud Runtime & Configuration | Scope Executed | Peak RSS / VMA | Wall Time & Result | Net USD / CU |
| :--- | :--- | :--- | :--- | :--- | :---: |
| **1. Gate `G2-1` Canary** | Colab `U1` `TPU v5e-1` (`24` vCPU, `47.05 GiB`, `-j 16`, `LD_PRELOAD` `MMAP=OFF`) | `714` deep `Wick` / `Fermion` / `RADCOM.Chase` modules + `87.5 MiB` GCS V4 Signed URL SHA-256 roundtrip | `30.13 GiB` / `103` VMAs | `333.5 s` · **`PASS (rc = 0)`** | `$0.00` · `0.332 CU` |
| **2. Full `14,695`-Module Replay** | Colab `U1` `TPU v5e-1` (`-j 10..16`, `LD_PRELOAD` `MMAP=OFF`, 30m incremental GCS checkpoints) | Complete `14,695 / 14,695` `.olean` reconstruction (`WeakBSD.trace` `synthetic: false`, `0` warnings) → `ckpt-006.tar.zst` (`2,754,757,069 B`) | `< 44.0 GiB` (`K2` guarded) / `< 120` VMAs | Complete `14,695 / 14,695` · **`PASS`** | `$0.00` · Colab CU pool |
| **3. Colab `MMAP=OFF` Audit** | Colab `U1` CPU High-RAM (`8` vCPU, `50.99 GiB`, `0.26 CU/hr`, `LD_PRELOAD` `MMAP=OFF`) | SHA-256 restore (`56.0 s`) · Fresh `WeakBSD.lean` elab (`96.1 s`, `11.63 GiB`, `72` VMAs) · Module-mode `#print axioms` + Clay DefEq (`99.8 s`) · First `leanchecker --fresh` probe (aborted cleanly by `48.0 GiB` RSS guard at `93.1 min` / `48.63 GiB`) | `48.63 GiB` / `94` VMAs | Elab **`rc = 0`**, Axioms/DefEq **`rc = 0`**, `leanchecker` `rc = 137` (`51 GiB` RAM ceiling proved) | `$0.00` · `0.454 CU` |
| **4. Stock `251.69 GiB` `leanchecker --fresh`** | Ephemeral zero-SA `U2` GCE `n2-highmem-32` (`32` vCPU Intel Xeon Ice Lake, `251.69 GiB` RAM, `120 GB pd-ssd`, `vm.max_map_count = 262144`, **ZERO `LD_PRELOAD`**) | SHA-256 restore (`32.1 s`, `14,695 / 14,695` `.olean`s) · Stock `lake env leanchecker --fresh OAI.NumberTheory.BSD.WeakBSD` · Post-checks: `WeakBSD.lean` (`11.2 s`), `#print axioms` + Clay DefEq (`10.3 s`), `ComparatorChallenges/BSD.lean` (`10.3 s`) | **`158.97 GiB` `VmHWM`** (`149.19 GiB` sys RSS) / **`129,891` native VMAs** | **`7,435.6 s` (`123.9 min`) · `PASS (rc = 0)`** (`total 131.3 min`, VM deleted) | **`$0.00` net** *(free-credit covered)* |

*Note on Phase 4 infrastructure selection:* Following sustained HTTP 503 / timeout capacity contention across Colab `V6E1`, `G4`, `H100`, and `A100` pools across all three Ultra slots (with one `176.88 GiB` `G4` allocation confirming the bootstrap/restore path in `266.2 s + 38.5 s`), Phase 4 executed on an ephemeral `--no-service-account --no-scopes` GCE `n2-highmem-32` instance (`251.69 GiB` RAM) funded 100% by verified GCP free credits (`$0.00` net spend) with hypervisor-enforced `--max-run-duration=12600s --instance-termination-action=DELETE` plus immediate `finally:` deletion (`0` running VMs confirmed). Pivoting to `251.69 GiB` with native `vm.max_map_count = 262144` proved doubly decisive: it both **eliminated `LD_PRELOAD` from the verification TCB** and **provided `92.7 GiB` of headroom above the `158.97 GiB` `VmHWM` climax** that would have tripped a `155 GiB` guard or OOM'd a `167 GiB` `H100` / `176 GiB` `MMAP=OFF` runtime.

---

## 3. Empirical Memory & VMA Profile of `leanchecker --fresh`

Stock `leanchecker --fresh OAI.NumberTheory.BSD.WeakBSD` executes single-threaded (`99.8–99.9%` of 1 core), eagerly mapping all transitive `.olean` and `.olean.private` artifacts (`129,856–129,891` Linux VMAs = **`1.98×`** Linux's default `vm.max_map_count = 65530`), checking every declaration in topological order, and exhibiting a sharp **`RADCOM` kernel-reduction ramp** spanning minutes `54–116` before releasing `143 GiB` back to Linux and exiting cleanly at minute `123.9`:

```mermaid
xychart-beta
    title "Stock Lean v4.34.1 leanchecker --fresh OAI.NumberTheory.BSD.WeakBSD (Process RSS in GiB)"
    x-axis [1, 11, 22, 32, 43, 53, 58, 63, 69, 74, 79, 84, 90, 95, 100, 105, 110, 113, 116, 117, 121, 124]
    y-axis "Process VmRSS (GiB)" 0 --> 170
    line [12.45, 13.18, 13.87, 15.10, 15.50, 15.78, 27.51, 40.72, 53.97, 66.84, 79.75, 92.54, 105.12, 117.36, 129.77, 142.39, 154.33, 158.97, 153.96, 16.05, 16.08, 0.00]
```

| Elapsed (`min`) | System Used RSS (`GiB` / `251.69`) | `leanchecker` `VmRSS` (`GiB`) | `leanchecker` `VmHWM` (`GiB`) | Native VMAs | CPU (`%`) | Observed Phase |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `1.0` | `5.27` | `12.45` | `12.49` | `129,856` | `97.9%` | Initial `.olean` + `.olean.private` `mmap` load |
| `21.9` | `5.54` | `13.87` | `14.86` | `129,859` | `99.8%` | Foundation & `Transcendence.Tensor` steady replay |
| `53.0` | `5.74` | `15.78` | `17.02` | `129,859` | `99.9%` | End of low-memory steady plateau (`+0.07 GiB/min`) |
| `58.3` | `17.49` | `27.51` | `27.51` | `129,868` | `99.9%` | Heavy `RADCOM` reduction ramp (`+2.6 GiB/min`) |
| `74.0` | `56.86` | `66.84` | `66.84` | `129,878` | `99.9%` | Cleared prior `51 GiB` Colab High-RAM wall |
| `100.0` | `119.91` | `129.77` | `129.77` | `129,886` | `99.9%` | Sustained linear kernel cache allocation |
| **`113.5`** | **`149.19`** | **`158.97`** | **`158.97`** | **`129,891`** | **`99.9%`** | **Global memory peak (`VmHWM = 158.97 GiB`)** |
| `115.6` | `144.27` | `153.96` | `158.97` | `129,890` | `99.9%` | Initial `glibc` `munmap()` release (`-5.0 GiB`) |
| **`116.7`** | **`6.41`** | **`16.05`** | **`158.97`** | **`129,889`** | **`99.9%`** | **Climax discharged — `143 GiB` freed back to Linux** |
| `122.9` | `6.33` | `16.11` | `158.97` | `129,889` | `99.9%` | Final `WeakBSD` tail declarations |
| **`123.9`** | **`3.38`** | **`0.00`** | **`158.97`** | **`0`** | — | **Clean exit `rc = 0` (`7,435.6 s`, `0` errors)** |

### Reproducibility Floor for Independent Third-Party Verifiers

1. **Minimum RAM:** **`>= 192 GiB` RAM** (preferably **`256 GiB`**) for stock flat `leanchecker --fresh OAI.NumberTheory.BSD.WeakBSD`; `51 GiB` OOMs/aborts at `93.1 min`, and even `167 GiB` (`H100`) / `176 GiB` (`TPU v6e-1` with `MMAP=OFF`) runs razor-thin against the `158.97 GiB` `VmHWM` peak.
2. **Minimum Linux VMA Limit:** **`vm.max_map_count >= 262144`** (stock `leanchecker --fresh` maps **`129,891` VMAs**, nearly `2×` the Linux default `65530`), or `LD_PRELOAD` `.olean` `MMAP=OFF` (`72–94` VMAs) on locked-`sysctl` containers.
3. **Critical Lake Pitfall:** Never invoke `lake build` after extracting a `.lake/build/lib/lean/`-only `.olean` checkpoint (without `.lake/build/ir/*.c`), as Lake invalidates traces and triggers a full `14,695`-module recompile; invoke `lake env lean` / `lake env leanchecker --fresh` directly.
4. **Module-Mode Import Rule:** Always begin any Lean `v4.34.1` audit script importing `OAI.NumberTheory.BSD.WeakBSD` with `module` + `public import OAI.NumberTheory.BSD.WeakBSD` so Lean loads only public `.olean` interfaces (`10.3 s`) instead of eagerly loading `15+ GiB` of `.olean.private` files (and note that `OAI.NumberTheory.BSD.RADCOM.main` is a private import inside `WeakBSD.lean`).

---

## 4. Verbatim Kernel Axiom, Clay DefEq & Provenance Transcripts

### 4.1 Module-Mode `#print axioms` & Clay / Formal-Conjectures Definitional Equivalence (`rc = 0`, `10.3 s`)

Audit module executed verbatim on the pristine restored environment immediately after `leanchecker --fresh` exited `rc = 0`:

```lean
module

public import OAI.NumberTheory.BSD.WeakBSD

#print axioms WeierstrassCurve.Affine.Rat.weakBSD
#check @WeierstrassCurve.Affine.Rat.weakBSD

public section

theorem weakBSD_matches_clay_statement :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ,
        (Meromorphic L ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point :=
  fun E _ => WeierstrassCurve.Affine.Rat.weakBSD E

#print axioms weakBSD_matches_clay_statement

end
```

Verbatim kernel output (`rc = 0`, `10.3 s` native / `99.8 s` Colab `MMAP=OFF`):

```text
'WeierstrassCurve.Affine.Rat.weakBSD' depends on axioms: [propext, Classical.choice, Quot.sound]
WeierstrassCurve.Affine.Rat.weakBSD : ∀ (E : WeierstrassCurve.Affine ℚ) [WeierstrassCurve.IsElliptic E],
  WeierstrassCurve.Affine.NumberField.WeakBSD E
'weakBSD_matches_clay_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.2 Companion Source Elaboration & Challenge Specification Parity

- **`lake env lean OAI/NumberTheory/BSD/WeakBSD.lean`:** **`rc = 0`** in `11.2 s` (`0` warnings, `0` `sorry`, `0` errors; also verified `rc = 0` in `96.1 s` at `11.63 GiB` / `72` VMAs under `MMAP=OFF` on Colab High-RAM).
- **`lake env lean ComparatorChallenges/BSD.lean`:** **`rc = 0`** in `10.3 s`, printing only the expected challenge-stub warning `ComparatorChallenges/BSD.lean:56:8: warning: declaration uses 'sorry'` (the upstream `leanprover/comparator` problem-statement specification stub matched definitionally by `weakBSD_matches_clay_statement` above).
- **Lake Package Local-Changes Warnings:** The `27` Lake stderr notices (`PrimeNumberTheoremAnd`, `HexBareiss`, `iut`, `elliptic-curves`, etc. `has local changes`) reflect `openai/math`'s `lean/patches/*.patch` hooks in `lakefile.lean`; per [`DR-20261220-6205`](DR-20261220-6205_openai_bsd_family386_audit_synthesis.md), `WeakBSD` has **`0` transitive imports** from any of those `27` repositories (`Mathlib`, `Lean`, and `Std` only), and `mathlib @ d13f23b723b8` itself had empty `git status --porcelain`.

### 4.3 Cryptographic Provenance & `radcomOptions` Audit Ledger

| Provenance Artifact | Exact Verified Value |
| :--- | :--- |
| **`openai/math` Commit SHA** | `25d68c071b4859f800ddbe07a3d51f37830104d2` (`git status --porcelain` empty) |
| **Unpatched `Mathlib` Commit SHA** | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`8,548` `.olean`s, `git status --porcelain` empty) |
| **Stock Lean 4 Binary** | `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` |
| **Checkpoint Archive (`ckpt-006.tar.zst`)** | `2,754,757,069 B` · `14,695 / 14,695` `.olean`s · `sha256 = 3fd9c8075880a73b386f1d571d6b5d85ef4d5c93647fd2e7a0e007cc4d05c39e` |
| **`WeakBSD.trace` Integrity** | `synthetic: false`, `schemaVersion: "2025-09-10"`, `m: true` (`module`), `0` warnings / `0` `sorry` |
| **`radcomOptions` Scoping Audit** | `ok: true` · scoped strictly to `OAI.NumberTheory.BSD.RADCOM` & `RADCOM.Chase` · `0` global leak violations |
| **VM Secret & Teardown Posture** | `--no-service-account --no-scopes`, zero CF/GCP/1Password tokens on VM, host-minted single-object GCS V4 Signed GET URL, hypervisor `--max-run-duration=12600s --instance-termination-action=DELETE` + `finally:` deletion (`0` VMs remaining) |

---

## 5. Cross-Links

- **Forensic Static Audit & Synthesis Blueprint:** [`DR-20261220-6205`](DR-20261220-6205_openai_bsd_family386_audit_synthesis.md)
- **Executive Council Charter (5/6 `APPROVE_WITH_GATES`):** [`CNL-20261220-BEA0`](../council/CNL-20261220-BEA0_bsd_family386_synthesis.md)
- **Off-Kernel Detached Replay Runner (`kernel_authority == 0`):** [`physproof-forge/campaigns/weakbsd_replay_runner.py`](https://github.com/mischa-thisness/physproof-forge/blob/main/campaigns/weakbsd_replay_runner.py)
- **Pinned Upstream Target (`openai/math @ 25d68c07`):** [`OAI/NumberTheory/BSD/WeakBSD.lean`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean) · [`ComparatorChallenges/BSD.lean`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/BSD.lean)
