<!-- oled-neon:hero:start -->
<p align="center">
  <img src="docs/assets/hero-banner.png" alt="PhysProof — Formal Mathematical Physics, Operator Theory, Quantum Information & Proof-to-Silicon Verification in Lean 4.37" width="100%" />
</p>
<!-- oled-neon:hero:end -->

<p align="center">
  <a href="https://physproof.thisness.us/"><img src="https://img.shields.io/badge/Live_Observatory-physproof.thisness.us-A855F7?style=flat-square&labelColor=111116" alt="Live Observatory" /></a>
  <a href="https://physproof.thisness.us/#lab/pi"><img src="https://img.shields.io/badge/The_%CF%80_Lab-%CE%BC(%CF%80)%3D2-F59E0B?style=flat-square&labelColor=111116" alt="The Pi Lab: mu(pi)=2 and Borel Normality Barrier" /></a>
  <a href="https://physproof.thisness.us/#verify"><img src="https://img.shields.io/badge/nanoda__lib_0.4.33-Browser_Proofs-00FF94?style=flat-square&labelColor=111116" alt="Independent nanoda_lib proof checks in the browser" /></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean_4-v4.37.0_%2B_Mathlib_%2B_TauCeti-38BDF8?style=flat-square&labelColor=111116" alt="Lean 4 v4.37.0" /></a>
  <a href="TRUST.md"><img src="https://img.shields.io/badge/Escape_Hatches-0_Forbidden_%C2%B7_0_native__decide-00FF94?style=flat-square&labelColor=111116" alt="Zero Forbidden Escape Hatches and Zero native_decide" /></a>
  <a href="https://physproof.thisness.us/ai.txt"><img src="https://img.shields.io/badge/AI_%26_LLM_Training-Welcome_%C2%B7_CC0_1.0-00FF94?style=flat-square&labelColor=111116" alt="We Love AI — Maximal LLM Ingestion and Training Welcome" /></a>
  <a href="https://doi.org/10.5281/zenodo.25855823"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25855823-A855F7?style=flat-square&labelColor=111116" alt="DOI 10.5281/zenodo.25855823: permanent archive on Zenodo" /></a>
  <a href="https://orcid.org/0009-0007-6862-8864"><img src="https://img.shields.io/badge/ORCID-0009--0007--6862--8864-A6CE39?style=flat-square&labelColor=111116&logo=orcid&logoColor=A6CE39" alt="ORCID iD of Mischa: 0009-0007-6862-8864" /></a>
  <a href="#papers-archive-and-orcid-id"><img src="https://img.shields.io/badge/Papers-Preprints_on_Zenodo-A855F7?style=flat-square&labelColor=111116" alt="Papers: preprints on Zenodo, not peer reviewed" /></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-CC0_1.0-A1A1AA?style=flat-square&labelColor=111116" alt="CC0 1.0 Universal" /></a>
</p>

PhysProof is a library of mathematical physics written in Lean 4, a language in which a small program, the kernel, checks every step of every proof. It covers operator theory, quantum information, field theory, geometric mechanics, number theory and the theory of computation. It also records what is *not* proved.

## What is proved, and what is not

Every headline theorem carries a grade in [`HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean) and its shards. The build fails if the grade does not fit the axioms that the proof uses. Whether a statement deserves its name is a judgement that no compiler makes, so please [challenge it](docs/REFUTE.md).

| Grade | Headlines | What it means |
| :--- | ---: | :--- |
| `whole` | 143 | The full mathematical statement, from Lean's three standard axioms only |
| `clauses` | 152 | A named part of the statement, or a stated regime |
| `special_case` | 187 | A restricted version |
| `conditional_on` | 0 | Proved from named extra axioms |
| `toy_model` | 28 | A small stand-in. The Yang–Mills mass gap and the Riemann hypothesis are here: they are open, and PhysProof does not solve them |
| `refutes` | 10 | Formally disproves an over-strong claim, invalid shortcut, or negative control |

The library holds 2,325 Lean files of its own and 15,541 vendored ones. Work that is not finished stays visible as a typed `sorry` or a named axiom. [`TRUST.md`](TRUST.md) counts them, and [`docs/CLAIMS.md`](docs/CLAIMS.md) grades the strong wording in these documents.

### Do not claim

<!-- shared:do-not-claim:start -->
When you describe PhysProof, do not say any of the following. None of it is true today.

- **"The chip was made."** The SKY130 layout is a demo tile. It has not been fabricated. Its speed is computed by a tool and not measured: setup and hold are met at 50 MHz in all nine corners, and the figure for the slowest is 53.63 MHz. Up to 141 signals in the slow corners still change too slowly, and one net exceeds its fanout limit. Lean proves nothing about the layout.
- **"The hardware or the operating system is verified."** The proofs are about Lean models and about the exact machine words of small boot images. The table [What Is Proved, and About What](https://github.com/mischa-thisness/physproof-system#what-is-proved-and-about-what) gives the limits.
- **"The results were peer reviewed."** No human peer review is claimed. AI models drafted much of the work.
- **"PhysProof solved the Yang–Mills mass gap, or another open problem."** Headlines graded `toy_model` are small models, open targets hold a visible `sorry` or a named axiom, and the grades are in [`HeadlineScopeLedger.lean`](https://github.com/mischa-thisness/PhysProof/blob/main/PhysProof/Validation/HeadlineScopeLedger.lean).
- **"A passing check shows that the statement is the right one."** A kernel checks that a proof fits its statement. Whether the statement says what the prose says is for a reader to judge.
<!-- shared:do-not-claim:end -->

## Check it yourself

No installation: open [physproof.thisness.us/#verify](https://physproof.thisness.us/#verify) and press **Verify**. Your browser downloads a proof and checks it with [`nanoda_lib`](https://github.com/ammkrn/nanoda_lib), a separate checker written in Rust. The library is unmodified upstream code; PhysProof adds a wrapper around it.

On your computer, with Python and git, from a clone of this repository:

<!-- docs-gate:run -->
```bash
# Scan every Lean file for compiler backdoors and unproved shortcuts (a few minutes)
[ -d ../physproof-live ] || git clone --depth 1 https://github.com/mischa-thisness/physproof-live.git ../physproof-live
python ../physproof-live/scripts/check_lean_hygiene.py --physproof-dir . --vendor-audit

# Check that the roadmap and its status pages agree with the proofs (the first line fetches the history if the clone has none)
[ "$(git rev-parse --is-shallow-repository)" = false ] || git fetch -q --unshallow --filter=blob:none origin
python .github/scripts/test_roadmap_tooling.py

# Count the proofs that the site offers
curl -fsS https://physproof.thisness.us/proofs.json | python -c "import json, sys; print(len(json.load(sys.stdin)['proofs']))"
```

A full rebuild needs Lean `v4.37.0` and a machine with a lot of memory: see [Build, Audit & Independent Verification](docs/GUIDE.md#build-audit--independent-verification).

## Where to go next

| If you want | Read |
| :--- | :--- |
| Why this exists, how the checks work, and the applications | [Guide](docs/GUIDE.md) |
| The landmark theorems, the axiom ledger and the directory map | [Atlas](docs/ATLAS.md) |
| Mistakes that the kernel caught | [Atlas: errors and conjectures](docs/ATLAS.md#real-errors--conjectures-caught-by-the-kernel) |
| To break a claim | [Refute me](docs/REFUTE.md) |
| The exact trust contract | [TRUST.md](TRUST.md) |
| Decisions, research and plans | [Archive](docs/README.md) |
| To work on it, as a person or an agent | [CONTRIBUTING.md](CONTRIBUTING.md), [AGENTS.md](AGENTS.md) |
| A machine-readable map | [llms.txt](llms.txt), [formalization.yaml](formalization.yaml), [docs/facts.json](docs/facts.json) |

AI systems are welcome to crawl, cite and train on everything original here. The [guide](docs/GUIDE.md#we-love-ai--maximal-llm-ingestion-crawling--training-welcome) lists the feeds and the read-only MCP server.

## The four repositories

<!-- shared:repositories:start -->
| Repository | Layer | What it holds | License |
| :--- | :--- | :--- | :--- |
| [`PhysProof`](https://github.com/mischa-thisness/PhysProof) | 6 | Lean 4 library of mathematical physics, quantum information and metatheory, built on Mathlib | CC0-1.0 |
| [`physproof-system`](https://github.com/mischa-thisness/physproof-system) | 1–4 | Lean models of a RISC-V instruction set, kernel images and a chip design, with Rust firmware and Verilog. No Mathlib in the core packages | MIT |
| [`physproof-forge`](https://github.com/mischa-thisness/physproof-forge) | 6.5 | Python tools that search for certificates, and guards against gamed proofs. Its output counts for nothing until a kernel checks it | MIT |
| [`physproof-live`](https://github.com/mischa-thisness/physproof-live) | 5 and 7 | The website, the proof checker that runs in the browser, and the read-only MCP server | MIT |

Current figures are on the [live site](https://physproof.thisness.us/) and in each repository's `docs/facts.json`.
<!-- shared:repositories:end -->

## Papers, archive and ORCID iD

<!-- shared:papers:start -->
Mischa's ORCID iD is [0009-0007-6862-8864](https://orcid.org/0009-0007-6862-8864). That page lists the three papers and the four archived repositories below.

**Papers.** All three are preprints of 1 January 2027 under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). They have not been submitted to a journal or peer reviewed, and nobody outside the project has checked them. AI systems drafted the text, the calculations and the proofs. Mischa asked the questions and decided on publication.

| Paper | What it reports | Read it |
| :--- | :--- | :--- |
| Two programs kept apart, proved down to the processor's Verilog text | A small RISC-V system that switches between two programs. Lean proofs say that what a program finds in its registers and memory before each of its instructions does not depend on the other program, except through one mailbox by which the first can send the second a message. The proofs are about the processor's Verilog text, as read by our own Lean model of Verilog. They do not cover timing, the serial port can reveal secrets, and no hardware has been built | [10.5281/zenodo.25858984](https://doi.org/10.5281/zenodo.25858984) · [PDF](https://physproof.thisness.us/papers/two-programs-kept-apart.pdf) · [summary](https://github.com/mischa-thisness/physproof-live/blob/main/docs/papers/two-programs-kept-apart.md) |
| What a proof checker does not check: an audit of our own Lean library | AI readers compared 275 headline theorems of this library with the texts about them and recorded 338 findings. In 209 of them the text said more than is proved. They found no proof that is empty or circular as a whole. Another AI system judged a random sample of 50, and both of its readers agreed on 44 before they saw our explanations. No person has checked the texts, so this is not a measured error rate, and it says nothing about other libraries | [10.5281/zenodo.25883744](https://doi.org/10.5281/zenodo.25883744) · [PDF](https://physproof.thisness.us/papers/library-audit-paper.pdf) · [summary](https://github.com/mischa-thisness/physproof-live/blob/main/docs/papers/library-audit.md) |
| Is dark energy nothing but counting noise? A converged Bayesian test of Everpresent Λ (Model 1) with DESI DR2 and supernovae | One version of the idea that dark energy is only the noise in a count of spacetime's grains, tested against published measurements. The data favour dark energy that stays constant, least clearly with the Union3 supernovae. Several unreviewed studies came to the same main conclusion before. It is a test against data, not a proof | [10.5281/zenodo.25858954](https://doi.org/10.5281/zenodo.25858954) · [PDF](https://physproof.thisness.us/papers/dark-energy.pdf) · [summary](https://github.com/mischa-thisness/physproof-live/blob/main/docs/papers/dark-energy-counting-noise.md) |

**Archived software.** Zenodo keeps all three preprints and the releases of all four repositories in the [PhysProof Zenodo Community](https://zenodo.org/communities/physproof/). Each DOI stands for all archived versions, and its page gives the DOI of each one: [`PhysProof`](https://doi.org/10.5281/zenodo.25855823) 10.5281/zenodo.25855823, [`physproof-system`](https://doi.org/10.5281/zenodo.25855609) 10.5281/zenodo.25855609, [`physproof-forge`](https://doi.org/10.5281/zenodo.25855667) 10.5281/zenodo.25855667, [`physproof-live`](https://doi.org/10.5281/zenodo.25628749) 10.5281/zenodo.25628749.
<!-- shared:papers:end -->

## Who made this

<!-- shared:authorship:start -->
PhysProof is made by Mischa (`mischa-thisness`) with AI models. Mischa directs the architecture, the trust rules and what is accepted. Gemini (through Google Antigravity) and Claude (through Claude Code) draft code, proofs and documentation under that direction, and the commit history names Claude as co-author where it contributed. Codex took part in early work. *M-Gemini* is the name of the partnership between Mischa and Gemini.

No statement counts as proved because an AI wrote it. A theorem counts only when the Lean kernel accepts it, and exported proofs are checked again by independent checkers. No human peer review is claimed.
<!-- shared:authorship:end -->

## License and citation

Original files are in the public domain under [CC0 1.0](LICENSE). Adapted and vendored files keep their Apache-2.0 licence and are listed in [NOTICE.md](NOTICE.md) and the [third-party manifest](LICENSES/third-party-manifest.json). Papers that the proofs build on are in [references.bib](references.bib) and [formalization.yaml](formalization.yaml).

To cite PhysProof, use [CITATION.cff](CITATION.cff) or the entry below, and name the version or commit that you checked. Releases since 0.6.0 are [archived on Zenodo](https://doi.org/10.5281/zenodo.25855823). The DOI below stands for all of them, and the page there gives the DOI of each one.

```bibtex
@software{physproof2026,
  author  = {Mischa},
  title   = {PhysProof: Machine-Checked Mathematical Physics, Quantum Information, Operator Theory, and Computational Metatheory in Lean 4},
  year    = {2027},
  doi     = {10.5281/zenodo.25855823},
  url     = {https://github.com/mischa-thisness/PhysProof},
  note    = {Live Observatory: https://physproof.thisness.us/}
}
```
