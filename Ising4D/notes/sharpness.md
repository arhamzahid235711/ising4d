# From the spin threshold to the thermal derivative

This is an independent route through the standard foundational results needed in §§1–3 of the paper, with a [Lean counterpart](../formal/CriticalIsing.lean). Sharpness of the Ising transition is classical. The argument uses the finite-set method of [Duminil-Copin and Tassion](https://arxiv.org/abs/1502.03050v3), §2, in a direct plus-boundary variant. The published field argument has different variables. No result on logarithmic corrections is assumed or proved here.

## Which critical point?

Let $S$ run through the finite subsets of $\mathbb Z^4$. Write $G_{S,\beta}$ for the zero-field free two-point function. Every bond is counted once, from $x$ to $x+e_i$. Along the directed set and along expanding boxes, free correlations of fixed even strings converge by the spin expansion and Griffiths. Write $G_\beta(x)=G_\beta(0,x)$ and allow $\chi=\sum_xG_\beta(x)=+\infty$.

Independently fix every exterior spin to $+1$ and retain each bond meeting $S$. Write $m_S$ for the mean spin at $0$, equal to one if $0$ is outside. Identify all exterior endpoints with one extra spin $g$. Changing variables from spins $\sigma$ to the relative spins $\sigma_x\sigma_g$ and the free sign $\sigma_g$ shows
$$
 m_S(\beta)=G_{S^+,\beta}(0,g).
$$
Distinct boundary bonds remain distinct even if their endpoints coincide after identification. For $S\subset T$, pin all spins of $T\setminus S$ to $g$ in the enlarged graph. The pinning indicator is a product of $(1+\sigma_x\sigma_g)/2$. Expand it and apply the second Griffiths inequality to each term. The pinned correlation is at least the original one. Bonds not incident to $S$ then give a common factor that cancels. Thus $m_S\ge m_T$. It follows that
$$
 m(\beta)=\inf_S m_S(\beta)=\lim_{r\to\infty}m_{\Lambda_r}(\beta),
 \qquad
 \beta_c=\inf\{\beta\ge0:m(\beta)>0\}.
$$
The formal construction is in [PlusGraph](../formal/PlusGraph.lean), [Pinning](../formal/Pinning.lean), [PlusComparison](../formal/PlusComparison.lean) and [Critical](../formal/Critical.lean). The proof below supplies a nonempty ordered set, so the real infimum has its intended meaning.

## A finite witness of order

Here is a Peierls argument with a loose constant that avoids counting parameterised surfaces. Let $E$ be all positive-oriented bonds meeting $\Lambda_R$. Extend spin bits by zero on the exterior, with spin $(-1)^{s(x)}$. Write $\partial s\subset E$ for its disagreement bonds. Call $C\subset E$ closed if the indicators $c_i(x)=1_{\{(x,x+e_i)\in C\}}$ satisfy, modulo two,
$$
 c_i(x)+c_i(x+e_1)=c_1(x)+c_1(x+e_i)
$$
for every $x,i$. Every disagreement set is closed. Use
$$
 f_C(x)=\sum_{n\ge0}c_1(x+n e_1)\pmod 2 .
$$
This is a finite count. Telescoping gives $f_C(x)+f_C(x+e_i)=c_i(x)$. The ray misses all bonds when $x_1>R$ or a transverse coordinate lies outside the box. For $x_1<-R$, move in the $e_2$ direction. The difference vanishes along that entire line, so the ray count is again zero. This justifies the boundary condition $f_C=0$ off the box. In particular $\partial f_C=C$ and $f_{\partial s}=s$.

If the spin at zero is negative, choose an inclusion-minimal closed $C\subset\partial s$ with $f_C(0)=1$. Two bonds are neighbours when their starting sites have maximum distance at most one. Then $C$ is connected in this adjacency. Otherwise a nonempty proper part with no adjacency to the rest, and also its complement in $C$, are closed, since the four starting sites in a square are mutually adjacent. One part has odd ray count, a contradiction. Write $n=|C|$. Some positive-axis bond $(k e_1,(k+1)e_1)$ with $k\ge0$ belongs to $C$. Some bond starts at a negative first coordinate as well, since the ray from $-(R+1)e_1$ has even count. Connectivity gives a starting site at each level $0,\ldots,k$, so $k<n$.

For each such $C$ consider binary assignments to $E$ with the following constraints.

1. Put a one on every edge of $C$.
2. Put a zero on all other edges neighbouring $C$, and on all other edges among the first $n$ bonds of the positive axis.

At most $4\cdot3^4 n+n=325n$ bits are fixed. If $C,D$ have a common assignment and $|C|\le|D|$, the axis bond just found for $C$ belongs also to $D$. The neighbourhood constraint propagates along either connected set to give $C=D$. Thus these assignment events are disjoint. Writing $N_C$ for their sizes gives
$$
 N_C\ge 2^{|E|-325n},\qquad \sum_C N_C\le 2^{|E|}.
$$
This count is only an encoding. No comparison between the Ising spin law and independent percolation is needed.

For a fixed $C\subset\partial s$ adding $f_C$ flips precisely its disagreements to agreements. This is injective and multiplies the Boltzmann weight by $e^{2\beta n}$. At $\beta=164$ we have $4\cdot 2^{|E|}\le N_C e^{328 n}$ since $n\ge1$. The union bound over minimal contours now gives $\mathbb P^+_{\Lambda_R}(\sigma_0=-1)\le1/4$. Thus $m(164)\ge1/2$ uniformly in the limit. The value 164 has no significance beyond existence.

[Contour](../formal/Contour.lean) proves integration and the exterior test. [MinimalWall](../formal/MinimalWall.lean) supplies connectivity and the axis bound. [WallCode](../formal/WallCode.lean) counts assignments, [ContourWeight](../formal/ContourWeight.lean) proves the injection estimate and [Peierls](../formal/Peierls.lean) takes the union and the limit. In Lean the first coordinate has index 0.

## Finite exit and the free susceptibility

For $0\in S$ put
$$
 H_\beta(S)=\sum_{u\in S,v\notin S:\,u\sim v}G_{S,\beta}(0,u).
$$
The odd-edge first-exit argument of [the current note](formal-switch.md) gives, for $z\notin S$,
$$
 G_\beta(z)\le \tanh(\beta)\sum_{u\in S,v\notin S:\,u\sim v}
          G_{S,\beta}(0,u)G_\beta(z-v).
$$
If $\tanh(\beta)H_\beta(S)<1$, the free row is summable. To see the point about infinite sums, fix a finite $A$ and put $M_A=\sup_w\sum_{z\in A}G_\beta(z-w)$. It is at most $|A|$. Apply the inequality to $z-w$ outside $S$, replace the remaining part by $|S|$, and take the supremum. Then
$$
 M_A\le |S|+\tanh(\beta)H_\beta(S)M_A .
$$
The upper bound on $M_A$ is now independent of $A$. In particular if $\chi(\beta)=\infty$ every such $H_\beta(S)$ is at least one.

Conversely, if the free sum is finite, choose a box so large that the upper bound on the exit mass given by eight times the sum of the free correlations on its inner boundary is less than one. To obtain openness in temperature keep the finite-box correlations in that bound. The resulting strict inequality persists slightly above $\beta$ by finite-dimensional continuity. An exponential moment also follows. Give the summands of $M_A$ the weights $\exp[p(|z|_1-|w|_1)]$. This supremum is finite for each $A$ by the triangle inequality. Shifting $w$ to $w+v$ multiplies the cost by at most $\exp(p|v|_1)$, with $v$ in a fixed finite set. For a sufficiently small $p>0$ the contraction still holds. This proves $\sum_z e^{p|z|_1}G_\beta(z)<\infty$. At $\beta=0$ the exit cost is zero.

Applying first exit to the wired graph itself, with target $g$, gives $m_S\le\tanh(\beta)H_\beta(S)$. This tends to zero along boxes at every summable temperature. See [SimonLieb](../formal/SimonLieb.lean), [ExponentialDecay](../formal/ExponentialDecay.lean), [ExitCriterion](../formal/ExitCriterion.lean) and [SummablePlus](../formal/SummablePlus.lean).

## Why nonsummability forces order just above it

Fix a plus volume $T$, and use its enlarged graph $D=T^+$. Let $K$ be the component of $g$ in two independent sourceless currents. Write $W_D^{gg}(K)$ for its probability. For each bond orientation $(a,b)$ the exact marked exchange gives
$$
 \sum_{K\ni b} W_D^{gg}(K)G_{D-K}(0,a)
 =\sum_L W_D^{0a}(L)G_{D-L}(g,b)^2
 \le J_D(0a,bg).
$$
Here $J_D$ denotes disconnection mass. The inequality drops one factor bounded by one and retains the deleted-terminal mask, even for $b=g$. Sum over both orientations. The right side becomes $m_T'(\beta)$ by the spin derivative. If $0\notin K$, deleting $K$ leaves exactly the free graph on $S=T\setminus K$. The sum on the left for fixed $K$ is $H_\beta(S)$. If $0\in K$ it vanishes. The one-visit identity gives $\mathbb P(0\notin K)=1-m_T^2$. Hence, whenever the free row is nonsummable,
$$
 m_T'(\beta)\ge1-m_T(\beta)^2.
$$
A box missing the origin has constant expectation one. No derivative of an infinite-volume limit was taken here.

If $\chi(\alpha)=\infty$ for $\alpha\ge0$, nonsummability persists for all $\beta>\alpha$. The mean value theorem and monotonicity yield
$$
 m_T(\beta)\ge(\beta-\alpha)(1-m_T(\beta)),\qquad
 m(\beta)\ge\frac{\beta-\alpha}{1+\beta-\alpha}>0.
$$
Together with right openness of summability and the ordered witness this proves $0<\beta_c\le164$ and $\chi(\beta)<\infty$ exactly for $0\le\beta<\beta_c$ within the nonnegative half-line. At $\beta_c$ the extended susceptibility is infinite. Taking a finite partial sum first proves $\chi(\beta)\to\infty$ as $\beta\uparrow\beta_c$, since each free two-point function is left continuous as an increasing supremum of continuous functions. The formal steps are [GhostExit](../formal/GhostExit.lean), [WiredSubgraph](../formal/WiredSubgraph.lean), [Sharpness](../formal/Sharpness.lean), [SusceptibilityLimit](../formal/SusceptibilityLimit.lean) and [CriticalIsing](../formal/CriticalIsing.lean).

## What this contributes to the main problem

Write $F(t)=\chi(\beta_c-t)^{-1}$. The derivative argument in the [paper mapping](../../context/PAPER_TO_LEAN.md#free-limit-differentiation-and-first-exit) now applies at every $0<t<\beta_c$. [LocalQ](../formal/LocalQ.lean) and [Direction](../formal/Direction.lean) identify the decreasing window limit for any one unit direction with the direction average. Thus
$$
 F(0+)=0,\qquad F'(t)=8q_\infty,\qquad
 \chi(\beta_c-t)\ge(8t)^{-1}.
$$
The last inequality uses $q_\infty\le1$. In particular this argument does not use a sharp axial spin asymptotic or the later correction to the visit probability. The exponent and amplitude are still conditional on new estimates. See `IsingLattice.main_reduction` for the exact two limits sufficient for the leading equivalent.
