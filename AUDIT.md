# Sources, scope and priority

Checked 26 December 2026. Reference numbers follow [the paper](paper.pdf). The page numbers and dates for preprints refer to the versions linked below.

## What appears to be new

The earlier general guarantee by point degree alone of which we are aware is the Hales–Jewett pairing bound. A bound for two-colourability gives a static colouring. A winning strategy must handle every move in sequence. The theorem here gives a strategy.

In the dual hypergraph the winning sets become vertices and each board point is an edge of size at most $D$. Theorem 1.1 of Chen, Chen and Yang [2] fixes the rank and takes the minimum degree large in terms of that rank. Even substituting rank and minimum degree both equal to $n$ in their displayed lower bound would give $n/(n+1)-\sqrt{n\log n}$, which is negative for large $n$.

The independence polynomial and positivity region have their roots in Shearer's work, as explained by Scott and Sokal [10]. **Chen, Chen and Yang [2] developed the polynomial method for simultaneous control during a game.** Their version permits a single choice among alternatives supported on a clique. In the graph shutout proof [3], credited to Cinna Davis and OpenAI Codex, a coordinate can be retired permanently when Breaker touches that endpoint. Both the permanent deletion and the need to check an immediate win are relevant here.

The new step is the **rule for the probabilities**. Each winning set holds a balance that grows with every attack. The sets through the attacked point share one unit of probability in proportion to their balances, and each set divides its share by the number of its points that are still free. One charge per set then pays for all attacks on it. We found neither the rule nor the resulting degree bound in the sources below.

Version 1 of this work had the weaker bounds $1/\sqrt3$ and $319$. It used the same polynomial method, with whole numbers of labels and a count of tickets at each point. Version 2 does not depend on that count.

## Reading list

| Ref. | Source and date | What the cited pages establish |
| --- | --- | --- |
| 1 | J. Beck, [Combinatorial Games](https://doi.org/10.1017/CBO9780511735202), 2008 | Printed p. 136, Open Problem 9.1(a) concerns intersecting sets, (d) concerns a degree bound of fixed-base exponential size. Printed p. 164, Theorem 11.2 gives the pairing criterion. |
| 2 | K. Chen, X. Chen and H. Yang, [A One-Third Bound for the Maker–Breaker Degree Game](https://arxiv.org/pdf/2608.20644v1#page=4), 21 August 2026 | Theorem 1.1, p. 2 has fixed rank. Lemma 2.2, pp. 3–4 gives the clique test. Lemmas 2.3 and 2.4, p. 4 give initialization and choice. Page 6 uses that choice in play. This is the source of the dynamic polynomial method. |
| 3 | [Solved conjectures, Cioba–Savvas shutout number](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/cioba-savvas-shutout-number), [rendered proof](https://itsdavis.com/solved-conjectures/results/cioba-savvas-shutout-number/proof/), accessed 26 December 2026 | Unpaginated theorem, Facts 1 and 2 and the strategy section. A chosen mark can turn off a risk permanently. The setting is a graph. The repository README credits Cinna Davis and OpenAI Codex for adapting the polynomial method. The audit dates its priority checks 26 November 2026. First committed 26 November 2026. |
| 4 | A. Ferber, D. Hefetz, M. Krivelevich and M. Stojaković, [Selected topics in positional games](https://www.math.tau.ac.il/~krivelev/games-Budapest_notes.pdf#page=15), PDF dated 17 July 2012 | Theorem 2.2, p. 9 gives the pairing argument. Conjecture 2.10, p. 14 asks the exponential question. Problem 2.14, p. 15 asks about degree at most $n$ for all large $n$. |
| 5 | H. Gebauer, [Disproof of the Neighborhood Conjecture with Implications to SAT](https://arxiv.org/pdf/0904.2541v3#page=2), 15 May 2009 | Theorem 1.1, p. 2 disproves the strong neighbourhood statement. The degree construction in Theorem 1.2, p. 3 has a power-of-two restriction. |
| 6 | H. Gebauer, T. Szabó and G. Tardos, [The Local Lemma is asymptotically tight for SAT](https://arxiv.org/pdf/1006.0744v3#page=8), 19 April 2016 | Theorem 1.6(i), p. 7 (PDF p. 8) is the maximum-degree upper bound from Maker wins. Part (ii) is about intersections. Problem 7.1, p. 35 (PDF p. 36) asks for an exponential lower bound on $D(k)$. |
| 7 | D. Hefetz, M. Krivelevich, M. Stojaković and T. Szabó, [Positional Games, chapter 9](https://link.springer.com/chapter/10.1007/978-3-0348-0825-5_9), published 19 May 2014 | [Printed p. 118](https://web.archive.org/web/2020/https://discretemath.imp.fu-berlin.de/DMII-2016-17/notes/LocalLemma.pdf#page=5), Conjecture 9.3.2 and the following definition of $D(k)$. The question following it uses $\lfloor k/2\rfloor+1$. |
| 8 | F. Knox, [Two constructions relating to conjectures of Beck on positional games](https://arxiv.org/pdf/1212.3345v1#page=3), 13 December 2012 | Section 1.2, p. 3 attributes the pairing bound to Hales and Jewett. Page 4 gives the argument with two copies of each winning set. |
| 9 | M. Krivelevich, [Positional Games](https://arxiv.org/pdf/1404.2731v1#page=23), 10 April 2014 | Problem 8.3 on p. 23 asks to determine $D(k)$, the minimum possible maximum degree of a $k$-uniform Maker win. It distinguishes a colouring guarantee from a strategy. |
| 10 | A. D. Scott and A. D. Sokal, [The Repulsive Lattice Gas, the Independent-Set Polynomial, and the Lovász Local Lemma](https://arxiv.org/pdf/cond-mat/0309352v2#page=17), 16 September 2004 | Theorem 2.10, pp. 17–18 includes condition (b′) on every subset and the connected positivity condition (a). Page 50 explicitly credits Shearer's Theorem 1 immediately before Theorem 4.1. |

## What was searched

- General web searches used both spellings of the neighbourhood conjecture together with Beck, positional games, maximum degree, Maker–Breaker, pairing, Ferber Problem 2.14 and the notation $D(k)$. A separate pass covered the preceding seven days.
- Extended arXiv full-text searches used Beck, the neighbourhood conjecture, pairing strategies and Maker–Breaker hypergraphs. The search also followed the degree-game preprint identifier and the public graph shutout proof, README and audit.
- For version 2 the arXiv listings for Maker–Breaker and positional games were read up to 26 December 2026, together with the recent citations in OpenAlex of [5], [6] and [8], six public GitHub collections of solved conjectures and the Lean files on GitHub that mention Maker–Breaker games. Nothing new on this question appeared apart from version 1.
- Each of the ten references above was opened for version 1. The search distinguished graph degree games, bounds involving the total number of winning sets, bounds on the number of intersecting sets, and static colouring results. None of the material checked established a larger general Breaker guarantee by point degree alone.

## Gaps

The original full texts of Hales and Jewett and of Shearer are unchecked. The attributions rely on the inspected pages in [8] and [10]. Searches by original title and author reached publication records, including the [Hales–Jewett report of 31 January 1962](https://ntrs.nasa.gov/citations/19620001495).

Two further full texts were inaccessible, Beck’s *Inevitable Randomness in Discrete Mathematics* (2009) and [Surplus of Graphs and the Lovász Local Lemma](https://link.springer.com/chapter/10.1007/978-3-540-85221-6_2) (2008, pp. 47–102). The latter’s public abstract treats a discrepancy game. The historical qualification in the paper reflects these gaps. The search cannot establish priority conclusively.
