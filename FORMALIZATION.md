# What Lean verifies

**Status on 26 December 2026.** All seven modules compiled and passed separate kernel replay. The statements in Theorems 1 and 2 of the [paper](paper.pdf) are proved in Lean, including both orders of play. The failure of (1) at 318 is a further arithmetic theorem.

## Rebuild from a clean directory

From the repository root, with Bash 4 or later, Git, curl and Elan available, run

```sh
REPLAY=1 ./lean/build.sh
```

The [toolchain](lean/lean-toolchain) selects [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1). The [Lake configuration](lean/lakefile.toml) pins [Mathlib 4.34.1](https://github.com/leanprover-community/mathlib4/releases/tag/v4.34.1) at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Both releases are dated 24 September 2026. The [manifest](lean/lake-manifest.json) fixes the transitive dependencies.

The command fetches dependencies, gets the Mathlib cache for the imported modules, compiles all project files sequentially and replays each module with `leanchecker`. The `.olean` files go into `lean/.build`. Leave off `REPLAY=1` for compilation only. To work offline with a matching prebuilt dependency tree, set `PACKAGES` to the absolute path of its `.lake/packages` directory.

The clean test began with the sources and configuration alone, using an installed toolchain. The nine locked Git revisions came from a local mirror. The standard public Mathlib cache supplied 2,230 files. The command exited successfully after 171.82 s with peak resident memory 2,851,836 KiB. Fetching the Git sources over the public network and installing Elan were outside this test.

## Game and quantifiers

`X` is a finite set of points, `I` a finite type of indices and `A i` a subset of `X`. Separate indices can carry equal sets. The degree hypothesis counts indices. The size hypothesis is a lower bound. The strategy sees the latest Maker move and the previous Maker moves in reverse order. It must reply legally whenever a free point remains, and it must prevent completion even on the move that exhausts the board.

`EitherStart X A` asserts this Maker-first guarantee together with the corresponding guarantee on the residual board after **every** possible opening point for Breaker. It removes only winning sets containing that point. For the exponential range, `Hood.breaker_exp_sqrt` chooses $N$ after $c$ and before $n,D,X,I,A$. The threshold is independent of both the board and the degree. The statement gives no numerical formula for $N(c)$.

## Map from statements to code

| Assertion | Checked declaration or definition |
| --- | --- |
| Clique selection and the initial weights | [PolynomialChoice.lean](lean/PolynomialChoice.lean), `Net.choose` and `Net.initial_ratio` |
| Average risk, clique of marks, fallback when the point is taken | [Tickets.lean](lean/Tickets.lean), `mean`, `Watch.together`, `Watch.realize` |
| Rounded shares, reserve count, tangent form of Jensen's inequality | [Reserves.lean](lean/Reserves.lean), `Watch.plan`, `Funded.step`, `Growth.step` |
| Last attack, before any reply | [Strategy.lean](lean/Strategy.lean), `Watch.Ready.no_last`, `Watch.start` |
| History-based game and either starting order | [Breaker.lean](lean/Breaker.lean), `BreakerWins`, `EitherStart` |
| Theorem 2, (1) and (2) | `Hood.wins` and `Hood.finite_bound` in [Breaker.lean](lean/Breaker.lean) |
| Theorem 1, including the quantifier order and every integer from 319 | `Hood.breaker_exp_sqrt` and `Hood.breaker_degree_n` in [Bounds.lean](lean/Bounds.lean) |
| Failure of the criterion for every admissible choice at 318 | `Hood.criterion_fails_318` in [Endpoint.lean](lean/Endpoint.lean) |

The compiler printed only `propext`, `Classical.choice` and `Quot.sound` for the five main declarations, the underlying strategy and two negative controls. The controls prove that Breaker loses against a singleton and against the two pairs sharing one point on a three-point board. Each replay checks the project's new declarations against its imports. No axiom beyond the three listed was used by the printed results.

The game covers finite indexed families of subsets of a finite board, including repeated sets and empty boards. The latest move is an explicit argument, so the strategy needs no arbitrary default inhabitant of the point type. The auxiliary game checks the exhausted position. The bridge proves legality and checks both sides of each Maker move in the public game. The proof is noncomputable. Complexity estimates, source attributions, novelty and the published Maker constructions are outside Lean.

## Why the test stops at 319

**Only the test fails at 318.** Here is the calculation behind the one-line remark on page 5 and `Hood.criterion_fails_318`. Allow any positive real $K,s$. At $D=n=318$ put $r=318s/B$ and $z=(B\lambda+318s)/K$. Then $\lambda\ge1+3\log101125>35.57$ and $z\ge35.57+r$. The trapezoid upper bound for the integral of $1/x$ gives

$$
 \log(1+1/z)\le\frac{2z+1}{2z(z+1)}\le\frac1{z+0.49}\quad(z\ge35).
$$

So the left side of (1) is at most $t=318/(36.06+r)$. The right side is at least $\log(1+11629/r)$ since $318\cdot36.57>11629$.

For $t\le2$, $r(e^t-1)\le rte^t<318e^2<11629$. For $t>2$ use $g(t)=(318/t-36.06)e^t>r(e^t-1)$. Its derivative has the sign of $318t-36.06t^2-318$. This downward-opening quadratic is positive at $2$ and $7.668$ and negative at $7.669$. Thus $g$ on $[2,\infty)$ is at most $(318/7.668-36.06)2141<11629$. This excludes (1).

For exact numerical checks let $P(x)=\sum_{i=0}^5 x^i/i!$. Sum the series for $e$ through degree nine and use the geometric tail bound $11/(10\cdot10!)$ to obtain $e<2.718282$. Rational arithmetic gives $2.718282^{35}/P(0.43)<101125^3$ and $2.718282^8/P(0.331)<2141$, the required upper bounds on $e^{34.57}$ and $e^{7.669}$. The game at 318 is a separate question.

## Additional checks

The [verification script](verify.py) takes only the rendered paper as data. Run `python3 verify.py paper.pdf` with Python 3.10 or later and Poppler's `pdftotext`. Run it without Python optimization so that assertions are active.

- It extracts the cutoff constants, verifies the exponential lower bounds by rational arithmetic and checks the three coefficients. The constant term leaves $3431/50000$.
- It checks every labelled graph on four vertices with weights from $0$ to $5/4$ in steps of $1/4$. All 39,493 cases with a clique, safe weights off the clique and positive full polynomial passed. Dropping outside safety produced 7,172 counterexamples to the unrestricted implication.
- For the four edges of a path, one repeated edge and two isolated points, the reserve and owner inequalities held on all 5,040 move orders, including 14,400 watched attacks.

These tests exercise printed constants and finite examples. The universal statements use the Lean proofs.
