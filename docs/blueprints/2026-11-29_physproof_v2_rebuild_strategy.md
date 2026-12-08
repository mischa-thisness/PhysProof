# PhysProof v2 — Locked Blueprint (`PhysProof-early` Intermediary Rebirth)

> [!NOTE]
> **Archived Historical Blueprint (Superseded 2026-12-04):** Preserved for provenance. This Astro/Cloudflare Pages v2 monograph blueprint (`physproof-site`) was subsequently superseded by the bare-metal Rust Wasm observatory [`physproof-live`](https://github.com/mischa-thisness/physproof-live).

**Status**: Blueprint Locked via `/grill-me` (awaiting your go-ahead to begin Phase 1 scaffolding; live `physproof.thisness.us` remains untouched until cutover)  
**Target Domain**: `https://physproof.thisness.us` (preserving existing legacy subdomain `301` redirect to `/argon`)  
**New Repository**: `mischa-thisness/physproof-site`

> [!IMPORTANT]
> **Hard Boundaries**
> - **DO NOT TOUCH** [`https://github.com/mischa-thisness/PhysProof`](../../README.md) (public pure Mathlib-style Lean library).
> - **Source Corpus**: Strictly read-only extraction from archived private [`PhysProof-early`](https://github.com/mischa-thisness/PhysProof-early) (1,062 sessions, 1,367 Lean modules, 30 legacy papers).
> - **Scope**: Intermediary exhibition rebirth of `PhysProof-early` — distinct from the future next-generation PhysProof project coming later.
> - **No Takedown Yet**: Existing `physproof-dash` stays live until you review the private staging preview and explicitly approve cutover.

---

## 1. Locked Design Decisions

| Decision Area | Locked Choice |
| :--- | :--- |
| **Core Framing** | **Curated Research Monograph & Exhibition** — presents `PhysProof-early` as a completed, cohesive 1,062-session research arc |
| **Visual Language** | **Swiss Architectural Monograph** — stark alabaster ground (`#FAFAF8`), razor-thin 1px hairline grids (`#E4E2DC`), deep charcoal ink (`#141517`), editorial serif display + tabular grotesk UI + monospace coordinates, vermilion (`#C83E2B`) & cobalt (`#1D4ED8`) evidence accents, generous whitespace, plus a matching precision dark-mode toggle |
| **Papers (`/papers`)** | **Curated Flagship Series (6–10 newly distilled MDX papers)** with KaTeX, margin sidenotes, and live Lean verification badges + a quiet **`/papers/archive`** index preserving the remaining legacy `PhysProof-early` papers |
| **Journal (`/journal`)** | **Curated Era Chapters** — authored narrative monograph of major eras & honest postmortems (replacing raw session dumps), plus a searchable chronicle index |
| **Live (`/live`)** | **Static-JSON 1,062-Session Playback Scrubber** — hit Play or scrub sessions `1 -> 1,062` to watch module growth, genuine proofs, honest-count dips/recoveries, and sorry walls evolve in real time (zero DB, zero auth surface) |
| **Explorer (`/explore`)** | **Unified Explorer Hub** — brand-new fast searchable Module & Theorem Browser with local dependency graph + integrated **2D Atlas** (`/atlas`) and **3D Argon** (`/argon`) modes inside the Swiss Monograph chrome; legacy side-apps (`/labs`, `/chsh`, `/darwinism`, `/openai-math`) remain archived in `PhysProof-early` |
| **Lean Source & Audits** | **Built-in Static Lean Reader** — syntax-highlighted `.lean` source chunks + Honest Ledger verdicts served as static CDN assets in a Swiss Monograph side-drawer (no broken private GitHub links), plus a clean link to clone public `github.com/mischa-thisness/PhysProof` |
| **Stack & Hosting** | **Astro 5 + Tailwind CSS v4 + MDX + KaTeX + Shiki + React islands** -> **Cloudflare Pages Free (`$0/mo`)**, zero KV, zero Durable Objects, zero D1 |
| **Staging & Cutover** | Private staging at a private Cloudflare Pages staging URL gated behind Cloudflare Access -> atomic cutover to `physproof.thisness.us` + retirement of `physproof-dash` & Workers Paid (paid tier -> free tier `$0/mo`) only upon your approval |

---

## 2. System & Information Architecture

```mermaid
flowchart LR
    subgraph ReadOnly["Read-Only Inputs (Never Modified)"]
        Early["PhysProof-early\n1,367 .lean · 30 Papers · JOURNAL\n.audit-db · .sorry-db · .growth-history.json"]
        KVSnap["One-Time KV Export\nAtlas binary shards + annotations backup"]
    end

    subgraph Repo["Private Repo: mischa-thisness/physproof-site"]
        Ext["scripts/extract-early.py\nDeterministic static data pipeline"]
        Data["public/data/\nledger.json · timeline-1062.json\nmodules-index.json · lean-chunks/*.json\natlas/* · argon/*"]
        App["Astro 5 + Tailwind v4 + MDX\n/ (Exhibition Home)\n/papers (+ /papers/archive)\n/journal (Era Chapters)\n/live (1,062-Session Scrubber)\n/explore (+ /atlas & /argon)"]
        Ext --> Data --> App
    end

    Early --> Ext
    KVSnap --> Ext

    App --> Stage["Cloudflare Pages Staging\n<private-staging-url>\n(CF Access gated)"]
    Stage -->|"When approved"| Prod["Production Cutover\nhttps://physproof.thisness.us\n($0/mo Free Tier)"]
```

### Site Navigation & Surface Map
1. **Top Bar (Ultra-Clean Swiss Monograph Header)**:
   - Wordmark (`PHYSPROOF` · *Archive 001–1062*) · `Papers` · `Journal` · `Live` · `Explore` · *(Search `⌘K` + Dark/Light toggle)*
2. **Home (`/`)**:
   - Swiss architectural hero: monograph title, crisp 2-sentence thesis, clear badge noting this is the curated exhibition of the completed 1,062-session `PhysProof-early` arc (with direct link to the standalone public Lean library on GitHub).
   - **The Honest Ledger strip**: hairline grid scorecard showing exact verified counts (`570` genuine · `58` axiom-discharged · `22` specified · `8` open sorrys · `32` permanent-by-design admissions · `91` axioms · `1,367` Lean modules).
   - **Flagship Papers Shelf**: editorial grid of the 6–10 distilled monograph papers.
   - **Featured Era Chapters & Playback Teaser**: direct entry into `/journal` and `/live`.
3. **Papers (`/papers` & `/papers/archive`)**:
   - Flagship series (suggested initial 8-paper slate, editable before writing):
     1. *The Participatory Proof (AWARENESS A1–A4)*
     2. *Constructive Yang-Mills & the Mass Gap Frontier*
     3. *Proof Indigestion & the Honest-Count Framework*
     4. *The Extractable Fraction & Vericoding*
     5. *The Polynomial Haystack (P vs NP & Physical Search)*
     6. *The Executable Alphabet (Language of Thought)*
     7. *Validation as Proof & the Empirical Constellation*
     8. *It from Bit: Wheeler's Thesis in Lean 4*
   - Quiet `/papers/archive` table listing all remaining `PhysProof-early` papers cleanly without cluttering the flagship shelf.
4. **Journal (`/journal`)**:
   - Curated **Era Chapters** synthesizing the 1,062-session story (Genesis 1–100 · Overreach & Correction 101–200 · Changing the Roadmap 201–300 · Unbounded Operators 301–400 · Birth of Honest Count 401–500 · Learning to Wait at Walls 501–600 · Self-Audit & Lucidity 601–700 · Building In-House 701–800 · Consolidation & Multi-Agent Synthesis 801–1062) plus curated excerpts from `Claude.Nature.md` and `GPT-6-Astra.Nature.md`.
5. **Live (`/live` — The Living Replay)**:
   - Interactive React island driven by static `public/data/timeline-1062.json`: Play/Pause/Speed (`1×`–`20×`), scrub bar across sessions `1..1062`, live hairline charts (total modules, genuine vs. axiom-discharged vs. sorrys, trust-weighted score), milestone callouts, and synchronized session log feed.
6. **Explore (`/explore`, `/atlas`, `/argon`)**:
   - Mode bar at top: `Index & Graph` (`/explore`) · `2D Atlas` (`/atlas`) · `3D Argon` (`/argon`).
   - `/explore`: Instant client-side search & filter over all 1,367 modules by domain, epistemic verdict, axiom count, or sorry status; clickable local dependency neighborhood graph; **Static Lean Source Side-Drawer** with Shiki/highlighted Lean 4 code, honest-audit breakdown, and link to public `PhysProof` repo.
   - `/atlas` & `/argon`: Re-mounted inside the unified Swiss Monograph top bar, reading static CDN data from `public/data/atlas/` and `public/data/argon/` (no KV dependency).

---

## 3. Execution Plan (Build -> Stage -> Review -> Cutover)

### Phase 1 — Repo, Extractor & Design System Scaffold
1. Create private GitHub repo `mischa-thisness/physproof-site` and initialize the staging repository.
2. Scaffold **Astro 5 + Tailwind CSS v4 + MDX + KaTeX + React** with the complete **Swiss Architectural Monograph** token system (`light` + `dark`, hairline grids, editorial serif + grotesk + mono typography, sidenotes, Honest Ledger components).
3. Write `scripts/extract-early.py` (strictly read-only against `PhysProof-early`) to generate:
   - `ledger.json`, `timeline-1062.json`, `modules-index.json`, sharded `lean-chunks/*.json`, and `papers-archive-index.json`.
   - One-time export of live `PHYSPROOF` KV Atlas binary + dynamic backup (`annotations`, `current-state`) so v2 has zero KV dependency and v1 data is safely archived.

### Phase 2 — Build All 5 Exhibition Surfaces
1. **Home (`/`)** + **Honest Ledger** + command search (`⌘K`).
2. **Explore (`/explore`)** + **Static Lean Reader Drawer** + **2D Atlas (`/atlas`)** & **3D Argon (`/argon`)** re-mounted under Swiss Monograph chrome.
3. **Live (`/live`)** 1,062-Session Playback Scrubber React island.
4. **Journal (`/journal`)** Era Chapters + searchable chronicle.
5. **Papers (`/papers` & `/papers/archive`)** — draft/distill the Flagship Series in MDX + KaTeX + verified Lean badges + populate the quiet legacy archive index.

### Phase 3 — Private Staging & Visual Review
1. Deploy `physproof-site` to Cloudflare Pages (a private Cloudflare Pages staging URL).
2. Protect the staging Pages preview URL and preview subdomains behind Cloudflare Access.
3. Verify desktop & mobile layouts, dark/light contrast, KaTeX rendering, Lean drawer, `/live` playback, `/atlas`, and `/argon` live in browser before touching production.

### Phase 4 — Atomic Production Cutover *(Only After Your Explicit Go-Ahead)*
1. Detach `physproof.thisness.us` from `physproof-dash` and attach it to Cloudflare Pages project `physproof-site`.
2. Update the legacy subdomain redirect target if desired (already points to `https://physproof.thisness.us/argon`, which continues to work in v2!).
3. Delete legacy Worker `physproof-dash`, delete KV `PHYSPROOF`, revoke legacy PhysProof API tokens, and retire the paid Worker tier so static hosting runs on the free tier (`$0/mo`).
