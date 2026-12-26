# A degree bound for Breaker

Let $X$ be a finite board with a finite indexed family of winning sets, each of size at least $n\ge1$. A point belongs to at most $D$ sets, counting repetitions. Players alternately claim one free point. Maker wins immediately on completing a set. Otherwise Breaker wins.

**Theorem 1.** For every real $c<2/\sqrt3$, Breaker wins if $n$ is sufficiently large in terms of $c$ and $D\le e^{c\sqrt n}$. For every $n\ge79$, Breaker wins if $D\le n$. Both assertions hold for either starting order.

## Finite test

All logarithms are natural. Write $h(k)=1+\frac12+\dots+\frac1k$ and $T(k)=1+\frac1{\sqrt2}+\dots+\frac1{\sqrt k}$, with $h(0)=T(0)=0$.

**Theorem 2.** Let $n\ge2$, $D\ge1$ and $M=(Dn+1)^3$. Breaker wins, whoever starts, if

$$
\log(Dn)\left(\log(4M)+\frac{h(n-1)}2\right)\le T(n-1)^2. \qquad\text{(A)}
$$

## One choice for all sets

This is the argument of [Chen, Chen and Yang](AUDIT.md) in the form needed here. For a finite graph on $V$ write $N[v]$ for a closed neighbourhood. Nonnegative weights $p$ are **safe** if for every $S\subseteq V$,

```math
Q_S=\sum_{\substack{I\subseteq S\\ I\ \mathrm{independent}}}\prod_{v\in I}(-p_v)>0.
```

Splitting the sum according to membership of $v\in S$ gives

$$
Q_S=Q_{S\setminus\lbrace v\rbrace}-p_v Q_{S\setminus N[v]}. \qquad\text{(1)}
$$

Replacing some weights by zero keeps a vector safe, since $Q_S$ becomes the polynomial of a subset of $S$.

**Start.** If every closed neighbourhood has size at most $M$, all weights in $[0,1/(4M)]$ are safe. By induction on the size of $S$ we show $Q_S\ge(1-\frac1{2M})Q_{S\setminus\lbrace v\rbrace}>0$, starting from $Q_\varnothing=1$. Delete the at most $M-1$ remaining neighbours of $v$ from $S\setminus\lbrace v\rbrace$ one at a time. Since $(1-\frac1{2M})^{M-1}\ge\frac12$, the induction hypothesis gives $Q_{S\setminus N[v]}\le2Q_{S\setminus\lbrace v\rbrace}$. Now apply (1).

**Choice.** Let $p$ be safe. Suppose finitely many nonnegative vectors, taken with positive probabilities of sum one, all agree with $p$ outside one clique, and their mean is at most $p$ in every coordinate. Then one of them is safe.

An independent set meets the clique at most once, so every $Q_S$ is affine in the clique coordinates jointly. In $Q_V$ their coefficients $-Q_{V\setminus N[v]}$ are fixed and negative. Thus the mean new $Q_V$ is at least the old one, and some vector has $Q_V>0$. By affinity $Q_V>0$ on the whole segment from $p$ to that vector. If some $Q_S$ ceased to be positive, consider the first zero. There all $Q_S$ are nonnegative, so by (1) adding a vertex can only decrease them. Adding all missing vertices gives $Q_V\le0$, a contradiction.

## The rule

Let Maker start. Fix $n$ points in each set and say that the set **watches** them. It suffices to stop Maker taking all points watched by one set. Write $W(x)$ for the sets watching $x$. Put

$$
L=\log(Dn),\qquad r=\frac{T(n-1)}L,\qquad a=\frac{r^2}{Dn},\qquad B=\log(4M)+r^2.
$$

Each set $A$ has a balance $Y_A$, initially $a$. Let $H_z$ be the sum of $Y_A$ over $A\in W(z)$. Blocked sets stay in these sums and keep their balances up to date. A set is **live** while Breaker has none of its watched points.

Suppose Maker takes $x$. For $A\in W(x)$ let $k_A$ be the number of points watched by $A$ that are still free. If $k_A>0$, increase $Y_A$ by $Y_A/(H_xk_A)$, using the old balances. Change no other balance.

For a free point $z$ let $q_z$ be the sum of these increases over $W(z)$. Each $A$ contributes at most $Y_A/H_x$ to the sum of all $q_z$, so that sum is at most $1$. Call $q_z$ the probability of the proposal $z$. The remaining probability goes to the proposal to pass. One proposal will be chosen below. Breaker takes the proposed point. After a pass he takes any free point, if there is one.

## The charge

Give a live set $A$ with $k$ free watched points and $j=\max(k-1,0)$ the charge

```math
C_A=2r\bigl(T(n-1)-T(j)\bigr)-\tfrac12\bigl(h(n-1)-h(j)\bigr)-r^2\log\frac{Y_A}a+[k=0]\,Y_A+\sum_{z}H_z,
```

where the last sum runs over the free points watched by $A$. At the start $C_A\le nDa=r^2$.

**Claim.** Maker's move together with the increases raises $C_A$ by at most $t_A$, the sum of $q_z$ over the points watched by $A$ that are free after the move.

The sum of $H_z$ over these points increases by exactly $t_A$. If $A$ does not watch $x$, nothing else changes. If it does, the sum also loses the old value $H_x$. When no watched point is left, the only other change is the new term $Y_A\le H_x$. When $k\ge1$ are left, the other terms change by

$$
\frac{2r}{\sqrt k}-\frac1{2k}-r^2\log\left(1+\frac1{kH_x}\right)\le H_x.
$$

To see this, put $w=kH_x+\frac12$ and use $\log(1+1/u)\ge1/(u+\frac12)$ for $u>0$, the midpoint bound for the integral of $1/t$ from $u$ to $u+1$. After multiplication by $kw$ the inequality follows from $(w-r\sqrt k)^2\ge0$.

## The choice

Join two sets when they are at distance at most three in the graph where sets watching a common point are adjacent. In one step, allowing a stay, a set reaches at most $Dn+1$ sets. So closed neighbourhoods have size at most $M$. Let $p_A=e^{C_A-B}$ for a live set and $p_A=0$ for a blocked one. Initially $p_A\le1/(4M)$, so the weights are safe.

After Maker's move and the increases, a proposal $z$ sets to zero the weights of all sets watching $z$. A pass sets none to zero. A live set is hit with probability $t_A$, so its mean new weight is at most $p_Ae^{t_A}(1-t_A)\le p_A$. Under proposals of positive probability a coordinate can change only if its set watches $x$ or a point also watched by some member of $W(x)$. Any two such sets are at distance at most three and so form a clique. Hence some proposal of positive probability keeps the weights safe, and Breaker follows it. If his actual point blocks further sets, their weights drop to zero, which preserves safety. The remaining live sets lost no point to him, so their charges stay the same.

## Maker never completes a set

Safety on a singleton says $1-p_A>0$, so $C_A<B$ for every live set. This holds after every round, including one in which the board is full and Breaker cannot reply. If Maker had taken all points watched by $A$, then $k=j=0$. From $\log v\le v-1$ with $v=Y_A/r^2$ we get $r^2\log(Y_A/a)\le Y_A-r^2+r^2L$. Hence

$$
C_A\ge2rT(n-1)-r^2L-\frac{h(n-1)}2+r^2=\frac{T(n-1)^2}L-\frac{h(n-1)}2+r^2\ge B
$$

by (A), a contradiction. If Breaker starts, he takes any point and deletes the sets containing it. The remaining sets keep their sizes and degrees can only fall. The empty board is immediate.

## The two ranges

**Growing degree.** Increase $c$ if necessary so $0<c<2/\sqrt3$. Degree zero is trivial. For $1\le D\le e^{c\sqrt n}$ the left side of (A) is at most $(c\sqrt n+O(\log n))(3c\sqrt n+O(\log n))=(3c^2+o(1))n$. The right side is at least $(2\sqrt n-2)^2=(4-o(1))n$.

**Degree at most $n$.** Replace $D$ by its upper bound $n$. Since $T^2\ge2rTL-r^2L^2$ for every real $r$, it is enough to find one $r>0$ with $\log(4M)+\frac12h(n-1)+r^2L\le2rT(n-1)$. Take $r=11/6$. As $\log4<1.388$ and $3\log(1+n^{-2})<0.0005$, it suffices that

$$
1.3885+(6+2r^2)\log n+\frac{h(n-1)}2\le\frac{11}3T(n-1).
$$

At $n=79$ use $\log79<4.373$, $h(78)<5.071$ and $T(78)>16.2535$. The left side is below $59.56$ and the right side above $59.59$. From $n$ to $n+1$ the left side grows by less than $14/n$ and the right side by $11/(3\sqrt n)$, which is larger because $\sqrt n>42/11$. This proves the theorem.

At $D=n=78$ test (A) [fails](lean/Endpoint.lean). It leaves the game itself undecided.
