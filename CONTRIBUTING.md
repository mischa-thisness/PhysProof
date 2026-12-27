# Contributing

The most useful contribution is to break a claim: see [Refute me](docs/REFUTE.md).

For a change to proofs or documents:

1. **State what you prove.** An honest `sorry` is better than a weaker statement under a strong name. The rules are in [AGENTS.md](AGENTS.md), section 1, and they hold for people and for AI agents.
2. **Keep the gates green.** `python ../physproof-live/scripts/check_lean_hygiene.py --physproof-dir . --vendor-audit` runs without Lean. A Lean change also needs a build of the modules it touches.
3. **Keep the documents true.** After a change to a figure or a shared text, run `python ../physproof-live/scripts/docs_gate.py write`, and then `check`. Figures come from [docs/facts.json](docs/facts.json), strong words need a row in [docs/CLAIMS.md](docs/CLAIMS.md), and texts between `shared:` marks are edited in `physproof-live/docs/shared/`.
4. **Say where code comes from.** Adapted files keep their licence and get an entry in [NOTICE.md](NOTICE.md).
5. **Name the authors.** If an AI model wrote part of the change, say so in the commit, for example with a `Co-Authored-By` line.

Changes to the README, the trust files, the workflows and the validation modules are protected: the gate stops them until the pull request has the `tcb-override` label. The maintainer sets it. Claude and Gemini may set it too, within the standing permission in [AGENTS.md](AGENTS.md), section 1.

Original files are dedicated to the public domain under [CC0 1.0](LICENSE). By contributing, you agree to that for your work.
