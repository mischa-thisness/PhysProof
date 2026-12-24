# Refute me

A claim that nobody tries to break is worth little. If something in PhysProof is wrong, or says more than its proof gives, please show it.

## What counts

| Kind | Example |
| :--- | :--- |
| **The statement is not what the prose says** | A headline named after a theorem from a paper leaves out one of its conditions |
| **The proof is empty** | The assumptions contradict each other, or one of them is already the conclusion |
| **A grade is too high** | A headline is graded `whole`, but proves a special case |
| **A citation is wrong** | The paper does not contain the result, or the authors are not its authors |
| **A documented command fails** | A command from a README does not do what the text says |
| **A figure is wrong** | A count or a measurement does not match the repository |

## How

1. Open a [refutation issue](https://github.com/mischa-thisness/PhysProof/issues/new?template=refutation.yml). Name the exact claim, the commit, and what shows that it fails. A few lines of Lean are the best evidence, but a clear argument is enough.
2. If you found a way to make a checker accept a false proof, use the private route in [SECURITY.md](../SECURITY.md) instead.
3. An accepted refutation goes into the table below with your name or handle, if you want that, and the claim is corrected or withdrawn.

## Accepted refutations from readers

None yet.

| Date | Claim | What was wrong | Found by | Fix |
| :--- | :--- | :--- | :--- | :--- |

## Refutations from inside the project

The project has refuted its own claims too. The [atlas](ATLAS.md#real-errors--conjectures-caught-by-the-kernel) lists assumptions that looked right and that the kernel showed to be false.
