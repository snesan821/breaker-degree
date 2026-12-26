**Breaker wins on every finite board with winning sets of size at least $n$ and maximum point degree at most $\exp(c\sqrt n)$, for each fixed $c<2/\sqrt 3$ and all sufficiently large $n$. Degree at most $n$ suffices for every $n\ge79$. Either player can start.**

[Five-page paper](paper.pdf) · [Proof](PROOF.md) · [Sources and priority search](AUDIT.md) · [Lean scope and checks](FORMALIZATION.md) · [Verification script](verify.py)

# A degree bound for Breaker in Maker–Breaker games

Sri Nesan · Version 2 · 26 December 2026

Two players take turns claiming one free point. Maker wins the moment she owns a whole winning set. Breaker tries to prevent this. The degree of a point counts the winning sets that contain it. The theorem puts no limit on the total number of points or sets.

The Hales–Jewett pairing argument works up to degree $n/2$. At degree $n$ the theorem answers [Ferber, Hefetz, Krivelevich and Stojaković, Problem 2.14, p. 15 (2012)](https://www.math.tau.ac.il/~krivelev/games-Budapest_notes.pdf#page=15). Beck's Open Problem 9.1(d) asks for $a^n$ with a fixed $a>1$. This remains open.

## What changed in version 2

Version 1 proved the same two statements for $c<1/\sqrt3$ and for $n\ge319$. Version 2 has a new proof. Its finite test has no free parameters, and labels and tickets are gone. **The old argument is no longer needed**, since both of its conclusions are special cases of the new ones. It stays available in the history of this repository.

## The idea

When Maker takes a point, the winning sets through it share one unit of probability in proportion to their balances. Each set spreads its share over the points it still has free, and its balance grows by the amount it puts on each of them. A set that Maker attacks again and again therefore gains more and more. A single charge per set records what the attacks on it have cost. If Maker completed a set, this charge would reach a limit that Breaker's choice of reply never lets it reach.

Chen, Chen and Yang developed the polynomial method that lets one reply control many risks at once. Cinna Davis and OpenAI Codex adapted it to the Cioba–Savvas graph shutout problem. Here the new ingredient is the rule for the probabilities. The [audit](AUDIT.md) describes the overlap and gives page references.

## Lean status

Both theorems in the paper passed Lean compilation and kernel replay, including the entire range $c<2/\sqrt 3$. Inequality (A) of the paper, the test behind the cutoff 79, fails at $D=n=78$. The winner at that degree is a separate question.

With Bash 4 or later, Git, curl and Elan installed, run the following from the repository root. This fetches the pinned dependencies and checks all six modules.

```sh
REPLAY=1 ./lean/build.sh
```

Run `python3 verify.py` for separate numerical and finite checks of specific steps. To typeset the [source](paper.tex) with Tectonic or pdfLaTeX, run `./build-paper.sh`.

## Who did what

OpenAI's GPT-6.3 Astra found and wrote the proof. Anthropic's Claude Opus 5.6 checked it, drafted version 2 of the paper, and merged and rebuilt the Lean files. Sri Nesan ran the project and takes responsibility for it. No mathematician has refereed the paper yet. Corrections and pointers to earlier work are welcome as issues.

[MIT for code and CC BY 4.0 for the text](LICENSE)
