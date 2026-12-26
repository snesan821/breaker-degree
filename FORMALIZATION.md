# What Lean verifies

**Status on 26 December 2026.** All six modules compiled and passed separate kernel replay. The statements in Theorems 1 and 2 of the [paper](paper.pdf) are proved in Lean, including both orders of play. The failure of test (A) at $D=n=78$ is a further arithmetic theorem.

## Rebuild from a clean directory

From the repository root, with Bash 4 or later, Git, curl and Elan available, run

```sh
REPLAY=1 ./lean/build.sh
```

The [toolchain](lean/lean-toolchain) selects [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1). The [Lake configuration](lean/lakefile.toml) pins [Mathlib 4.34.1](https://github.com/leanprover-community/mathlib4/releases/tag/v4.34.1) at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The [manifest](lean/lake-manifest.json) fixes the transitive dependencies. These three pins are the same as in version 1.

The command fetches dependencies, gets the Mathlib cache for the imported modules, compiles all project files sequentially and replays each module with `leanchecker`. The `.olean` files go into `lean/.build`. Leave off `REPLAY=1` for compilation only. To work offline with a matching prebuilt dependency tree, set `PACKAGES` to the absolute path of its `.lake/packages` directory.

For version 2 the clean test started with no compiled project files and used a prebuilt dependency tree through `PACKAGES`. The command also ran from a fresh copy with the network download, toolchain already installed.

## Game and quantifiers

`X` is a finite set of points, `I` a finite type of indices and `A i` a subset of `X`. Separate indices can carry equal sets. The degree hypothesis counts indices. The size hypothesis is a lower bound. The strategy sees the latest Maker move and the previous Maker moves in reverse order. It must reply legally whenever a free point remains, and it must prevent completion even on the move that exhausts the board. These definitions are the same as in version 1.

`EitherStart X A` asserts this Maker-first guarantee together with the corresponding guarantee on the residual board after **every** possible opening point for Breaker. It removes only winning sets containing that point. For the exponential range, `Hood.breaker_exp_sqrt` chooses $N$ after $c$ and before $n,D,X,I,A$. The threshold is independent of both the board and the degree.

## Map from statements to code

| Assertion | Checked declaration or definition |
| --- | --- |
| Safe weights, start and choice | [Polynomial.lean](lean/Polynomial.lean), `Net.Safe`, `Net.initial`, `Net.lower`, `Net.support_select` |
| Balances, probabilities, charge | [Shares.lean](lean/Shares.lean), `raise`, `prob`, `paid`, `bill` |
| The claim that the charge rises by at most $t_A$ | `pay_step` and `Watch.bill_le` in [Shares.lean](lean/Shares.lean) |
| Mean weights, clique of changes, reply, last move | [Strategy.lean](lean/Strategy.lean), `mean_le`, `located`, `Ready.move`, `Ready.finish` |
| History-based game and either starting order | [Breaker.lean](lean/Breaker.lean), `BreakerWins`, `EitherStart` |
| Theorem 2 with test (A) | `Hood.Test` and `Hood.wins` in [Breaker.lean](lean/Breaker.lean) |
| The same with a free parameter $r$ | `Hood.Good` in [Shares.lean](lean/Shares.lean) and `Hood.wins_at` in [Breaker.lean](lean/Breaker.lean) |
| Theorem 1, including the quantifier order and every integer from 79 | `Hood.breaker_exp_sqrt` and `Hood.breaker_degree_n` in [Bounds.lean](lean/Bounds.lean) |
| Failure of the test at 78, for every $r$ | `Hood.test_fails_78` and `Hood.criterion_fails_78` in [Endpoint.lean](lean/Endpoint.lean) |

The compiler printed only `propext`, `Classical.choice` and `Quot.sound` for the four main declarations, the endpoint and two negative controls. The controls prove that Breaker loses against a singleton and against the two pairs sharing one point on a three-point board.

The proof is noncomputable. Source attributions, novelty, the published Maker constructions, the table in the paper and the remark that $e$ can replace $4$ are outside Lean.

## Why the test stops at 79

**Only the test fails at 78.** There the left side of (A) is 261.3223 and the right side 260.7092. At 79 they are 262.8103 and 264.3785. The formal proof at 78 uses $T(77)\le16.151$, $\log78\ge4.3564$ and $h(77)\ge4.87$.

## Additional checks

The [verification script](verify.py) needs only Python 3.10 or later. Run it without Python optimization so that assertions are active.

- It checks the printed constants at 79, tests (A) at $D=n$ from 78 to 399 with 50 digits and prints the largest admissible degrees in the table of the paper. It also recomputes the first version's row, the scan up to 400 and the remark on 77.
- It checks every labelled graph on four vertices with weights from $0$ to $5/4$ in steps of $1/4$. All 39,493 cases with a clique, safe weights off the clique and positive full polynomial passed.
- It plays 2,000 random games on small random boards and checks the claim about the charge at all 22,536 steps, in floating point.

These tests exercise printed constants and finite examples. The universal statements use the Lean proofs.
