**Breaker wins on every finite board with winning sets of size at least $n$ and maximum point degree at most $\exp(c\sqrt n)$, for each fixed $c<1/\sqrt 3$ and all sufficiently large $n$. Degree at most $n$ suffices for every $n\ge319$. Either player can start.**

[Five-page paper](paper.pdf) · [Proof](PROOF.md) · [Sources and priority search](AUDIT.md) · [Lean scope and checks](FORMALIZATION.md) · [Verification script](verify.py)

# A degree bound for Breaker in Maker–Breaker games

Sri Nesan · 26 December 2026

Two players take turns claiming one free point. Maker wins the moment she owns a whole winning set. Breaker tries to prevent this. The degree of a point counts the winning sets that contain it. The theorem puts no limit on the total number of points or sets.

The Hales–Jewett pairing argument works up to degree $n/2$. At degree $n$ the theorem answers [Ferber, Hefetz, Krivelevich and Stojaković, Problem 2.14, p. 15 (2012)](https://www.math.tau.ac.il/~krivelev/games-Budapest_notes.pdf#page=15). Beck's Open Problem 9.1(d) asks for $a^n$ with a fixed $a>1$. This remains open.

## The idea

When Maker takes a point, all the winning sets through it compete for a response. Each set earns a share of the possible replies based on a balance that grows with every attack. A rival with a large balance has already issued many tickets at shared points. Counting those tickets gives a bound on the competition a single set can face over the whole game.

Chen, Chen and Yang developed the polynomial method that lets one reply control many risks at once. Cinna Davis and OpenAI Codex adapted it to the Cioba–Savvas graph shutout problem. Here the new ingredient is the growing shares paid from reserves at free points. The [audit](AUDIT.md) describes the overlap and gives page references.

## Lean status

Both theorems in the paper passed Lean compilation and kernel replay, including the entire range $c<1/\sqrt 3$. Inequality (1) of the paper, the test behind the cutoff 319, fails for all admissible parameters at $D=n=318$. The winner at that degree is a separate question.

With Bash 4 or later, Git, curl and Elan installed, run the following from the repository root. This fetches the pinned dependencies and checks all seven modules.

```sh
REPLAY=1 ./lean/build.sh
```

Run `python3 verify.py paper.pdf` for separate arithmetic and finite checks of specific steps using Poppler's `pdftotext`. To typeset the [source](paper.tex) with Tectonic or pdfLaTeX, run `./build-paper.sh`.

## Who did what

OpenAI's GPT-6.3 Astra found and wrote the proof. Anthropic's Claude Opus 5.6 checked it and rebuilt the Lean files separately. Sri Nesan ran the project and takes responsibility for it. No mathematician has refereed the paper yet. Corrections and pointers to earlier work are welcome as issues.

[MIT for code and CC BY 4.0 for the text](LICENSE)
