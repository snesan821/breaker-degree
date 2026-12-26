# A degree bound for Breaker

Let $X$ be a finite board with a finite indexed family of winning sets, each of size at least $n\ge1$. A point belongs to at most $D$ sets, counting repetitions. Players alternately claim one free point. Maker wins immediately on completing a set. Otherwise Breaker wins.

**Theorem.** For every real $c<1/\sqrt3$, Breaker wins if $n$ is sufficiently large in terms of $c$ and $D\le e^{c\sqrt n}$. For every $n\ge319$, Breaker wins if $D\le n$. Both assertions hold for either starting order.

## Finite test

All logarithms are natural. Let $K,s$ be positive integers and put $B=K+D$, $M=(Dn+1)^3$ and $L=1+\log M$. For any real $\lambda\ge L$, the following inequality suffices for Breaker.

$$
n\log\left(1+\frac K{B\lambda+Ds}\right)>
\log\left(1+\frac Bs\min\lbrace n,\lambda+1\rbrace\right). \qquad\text{(1)}
$$

With $s=n$ and $\Lambda=\log(4M)>L$, a simpler sufficient condition is

$$
n\log\left(1+\frac K{(K+D)\Lambda+Dn}\right)>\log(1+K+D). \qquad\text{(2)}
$$

## One choice for every subfamily

We give the polynomial argument of [Chen, Chen and Yang](AUDIT.md) in the form needed here. For a finite graph on $V$ write $N[v]$ for a closed neighbourhood. Nonnegative weights $p$ are **safe** if for every $S\subseteq V$,

```math
Q_S=\sum_{\substack{I\subseteq S\\ I\ \mathrm{independent}}}\prod_{v\in I}(-p_v)>0.
```

Splitting the sum according to membership of $v\in S$ gives

$$
Q_S=Q_{S\setminus\lbrace v\rbrace}-p_v Q_{S\setminus N[v]}. \qquad\text{(3)}
$$

**Initialization.** If every closed neighbourhood has size at most $M$, the weights $e^{-\lambda}$ are safe. Put $r=e^{-1/M}$. Starting with $Q_\varnothing=1$, induct on the size of $S$ to prove $Q_S\ge rQ_{S\setminus\lbrace v\rbrace}>0$. From $S\setminus\lbrace v\rbrace$ delete at most $M-1$ neighbours of $v$ one at a time. The induction hypothesis bounds the resulting polynomial by $r^{-(M-1)}Q_{S\setminus\lbrace v\rbrace}$. Now apply (3) and $e^{-\lambda}r^{-(M-1)}\le r/M\le1-r$, where the last inequality follows from $e^{1/M}\ge1+1/M$.

**Choice.** Start with safe weights. Consider a finite nonempty list of nonnegative updates, all changing only coordinates in a common clique. If the average of each coordinate is at most its old value, one update is safe.

Indeed, each independent set meets the clique at most once, so every $Q_S$ is affine in these coordinates jointly. In $Q_V$ their coefficients $-Q_{V\setminus N[v]}$ are fixed and negative. Thus the average new $Q_V$ is positive. Choose an update with $Q_V>0$. The segment to it has $Q_V>0$ throughout. If some subfamily polynomial vanished, consider the first zero among the finitely many polynomials. At that instant all are nonnegative. By (3), adjoining a vertex can only decrease a polynomial. Enlarging the zero subfamily to $V$ would give $Q_V\le0$, a contradiction.

## Moves and tickets

Let Maker start. Each set watches a fixed $n$ of its points. It suffices to stop Maker taking all the watched points of any set. Write $W(x)$ for the sets watching $x$. Join two sets when they watch a common point. A set reaches at most $Dn+1$ sets in one step allowing a stay, so the graph joining sets at distance at most three has closed neighbourhoods of size at most $M$. Use this last graph for the polynomial.

Initially each set $A$ has received $P_A=0$ labels. When Maker takes $x$, she attacks $U=W(x)$. If $U$ is empty, leave the counts alone and reply arbitrarily if possible. Otherwise use the old counts to form

$$
y_A=s+P_A,\qquad H=\sum_{A\in U}y_A,\qquad
w_A=1+\left\lfloor \frac{Ky_A}{H}\right\rfloor\quad(A\in U).
$$

The shares sum to at most $K+|U|\le B$. Give any surplus to one member so they sum to $B$. Issue $w_A$ new labels to $A$ and increase $P_A$ by this amount. Continue to include blocked sets.

Each label gives one ticket for each of its owner's $n$ watched points. A ticket naming a still free point $z$ marks every set in $W(z)$. A ticket naming a taken point marks just its owner. Each ticket therefore marks its owner. The union of the marks of all $Bn$ tickets is a clique in the distance-three graph. Go from one mark to its owner, then to the second owner, then to the second mark. Both owners watch $x$.

Let $C_A$ count all tickets ever marking $A$, divided by $Bn$. Its weight is $e^{C_A-\lambda}$ until a chosen ticket marks it, then zero permanently. Initially the weights are safe. If a fraction $q$ of the tickets marks $A$, its mean new weight over the choices is $p_A e^q(1-q)\le p_A$. By the choice lemma there is a ticket preserving safety. Fix an order to resolve choices. Since the singleton polynomial is $1-p_A$, every set never marked by a chosen ticket satisfies $C_A<\lambda$.

Breaker takes the named point if free. Otherwise he takes any free watched point of its owner, or any free point if those are exhausted. If the board is full there is no reply. Thus a chosen mark blocks its set whenever a watched point remains free. Incidental blocks need no weight change.

## Paying from reserves

Suppose Maker claims all watched points of $A$ in order $x_1,\ldots,x_n$. Freeze $C_A$ just **before** the final attack. No earlier chosen ticket marked $A$, since a watched point was still free and the reply would have blocked it. Hence $C_A<\lambda$.

Let $H_j$ be the sum used at $x_j$. Each earlier label of every member of $W(x_j)$ issued a ticket naming $x_j$ while that point was free. It marked $A$. For different $j$ these tickets are distinct because they name different points. At $x_j$ they number $H_j-s|W(x_j)|$. Consequently

$$
\sum_{j=1}^n H_j\le nDs+BnC_A<n(Ds+B\lambda).
$$

Separately, every label issued to $A$ made $n$ tickets marking it, so before the last attack it had at most $BC_A$ labels. Issue the final batch for accounting purposes even if the board is full. Now $P_A\le B(\lambda+1)$ and $P_A\le Bn$, since $A$ received labels only on these $n$ attacks.

The share inequality $w_A\ge Ky_A/H_j$ increases $y_A$ by a factor of at least $1+K/H_j$. The function $f(t)=\log(1+K/t)$ is decreasing and convex for $t>0$ because its derivative $-K/(t(t+K))$ is negative and increasing. Jensen's inequality and the product of the growth factors give

$$
nf(Ds+B\lambda)\le\sum_j f(H_j)\le
\log\frac{s+P_A}{s}\le\log\left(1+\frac Bs\min\lbrace n,\lambda+1\rbrace\right).
$$

This contradicts (1) without assuming any reply to the final attack. If Breaker starts, he takes any point and deletes the sets containing it. The remaining sets keep their sizes and degrees can only fall. The empty board is immediate.

## The two ranges

The midpoint bound on the integral of $1/t$ from $z$ to $z+1$ gives $\log(1+1/z)\ge1/(z+1/2)$ for $z>0$.

**Growing degree.** Increase $c$ if necessary so $0<c<1/\sqrt3$. Degree zero is trivial. Set $K=Dn$ in (2). The midpoint bound shows it is enough that

$$
\big((1+1/n)\Lambda+3/2\big)\log(1+D(n+1))<n.
$$

For $1\le D\le e^{c\sqrt n}$, both $Dn+1$ and $1+D(n+1)$ are bounded by $3ne^{c\sqrt n}$. The product is at most $(3c\sqrt n+O(\log n))(c\sqrt n+O(\log n))=(3c^2+o(1))n$. This proves the first claim. The two logarithms explain the square root. Even with arbitrary $K$, (2) requires $n/\Lambda>\log(1+D)$ by $\log(1+x)\le x$.

**Degree at most $n$.** Use the upper bound $D=n\ge319$, $K=1000n^2$, $s=5000n$ and $\lambda=L$ in (1). By the midpoint bound it suffices that $ab<n$ for

$$
a=(1+1/(1000n))L+5.5,\qquad
b=\log(1+(n+0.001)(L+1)/5).
$$

Set $t=n/319$ and $u=\log t\ge0$. Then $n^2+1\le101762t^2$. The inequalities $\log101762<11.533$ and $\log2337<7.758$ follow by substituting the respective right sides for $x$ in $e^x\ge(\sum_{i=0}^5(x/16)^i/i!)^{16}$. Thus

$$
L\le35.6+6u,\qquad a\le41.11+7u,\qquad e^b\le t(2337+383u)\le2337t(1+u).
$$

Since $\log(1+u)\le u$, we have $b\le7.758+2u$. Comparing the three coefficients gives

$$
ab\le(41.11+7u)(7.758+2u)<319(1+u+u^2/2)\le319e^u=n.
$$

This proves the theorem. At $D=n=318$ the [formal endpoint calculation](lean/Endpoint.lean) rules out (1) for all admissible parameters. It leaves the game itself undecided.
