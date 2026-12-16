# Rejecting later marks at displaced poles

This note records the scalar part of the ordered marked estimates in
[the charge comparison](../proofs/comparison.tex). The problem is a
large denominator. Given a first mark $x$, an unrestricted visit bound
can place $G(v-x)/G(x)$ in the second sum. A small uniform error in the
unweighted bubble sum need not remain small after this multiplication.

## What the estimate says

Use the nearest-neighbour model with its full free spin correlations.
Let $T=T(t)=\log(1/t)$, $R_a=\lfloor\exp(T/2-aT^{1/100})\rfloor$.
Take $0<s\le t$, $T(s)\le 3T/2$, $\beta=\beta_c-s$ and write $G=G_\beta$.
Set $F=\mathrm{farRadius}(s)$, $p=R_{405}$, $Q=R_{402}$ and
$\eta=T^{-80}$. Distances are in the maximum norm.
A pole $x$ is eligible if
$$
 R_{360}<|x|\le F,\qquad
 G(x)(1+|x|)^2\ \ge\ 4^8/T(s)^8 .
$$
Let $|a|_1,|b|_1\le1$. For one pole, use $y=x$ in the acceptance
test. For two, take $x,y$ both eligible with $|x-y|\ge R_{350}$.
A later mark $v$ is accepted when **each** $z=v-a,v-b,v-x,v-y$ obeys
$$
 p<|z|\le F^2,\qquad G(z)(1+|z|)^2\ge\eta .
$$

For every sufficiently small $t$, uniformly in these choices and every
finite $H\subset\{|v|>R_{400}\}$, both sums below are at most $T^{-11}$
with their respective acceptance rules.
$$
 \sum_{v\in H\text{ rejected}}G(v-a)G(v-b)\frac{G(v-x)}{G(x)},
 \qquad
 \sum_{v\in H\text{ rejected}}G(v-a)G(v-b)
               \frac{G(v-x)}{G(x)}\frac{G(v-y)}{G(y)} .
$$
The declarations are [shifted_single](../formal/ShiftedSingle.lean)
and [shifted_double](../formal/ShiftedDouble.lean). The summands here
are precisely the raw spin products. Extra terms in a visit estimate,
mass lost from a detector shell, and any conditional law used with
the products require their own estimates.

## How the denominator is paid

[ShiftedPole](../formal/ShiftedPole.lean) gathers the following
bounds with no new physical assumptions. For small $t$, $T\ge100$,
$1\le p$, $pT^{40}\le Q$, $Q+1\le R_{400}$, $p+Q\le R_{350}$
and $T^{40}\le F$. Writing $I$ for the proved infrared constant, one has
$8I^2\le T$, $1\le I$, $I\chi/F^2\le1$, $\sum_zG(z)^2\le T^2$.
There is an integer $n$ with $F\le2^n$ and $81+625n\le T^2$.

Write $d_z=1+|z|$, $K(z)=d_z^{-2}$ and $K_F(z)=K(z)1_{\{|z|\le F^2\}}$.
Each factor in the two sums is treated as one of
$$
 f_{a,x}(v)=G(v-a)G(v-x)/G(x),\qquad f_{a,a}(v)=G(v-a).
$$
Define $M_{a,x}=G(v-a)+G(v-x)$ and $L_{a,x}=K_F(v-a)+K_F(v-x)$.
In either case
$$
 f_{a,x}(v)\le T^{10}M_{a,x}.
$$
Indeed, for a displaced pole $1/G(x)\le T^8d_x^2$ by eligibility.
Since $|a|\le1$, $d_x^2\le8(d_{v-a}^2+d_{v-x}^2)$.
Absorbing each squared distance into the corresponding spin function
costs at most $I$. If instead one of $G(z)d_z^2$ is below $\eta$ and
both displacements have length at most $F^2$, retain that small factor.
The other spin function satisfies the infrared estimate, so
$$
 f_{a,x}(v)\le T^{10}\eta L_{a,x}.
$$
For the ordinary leg both claims hold immediately with repeated
indices. [ShiftedLeg](../formal/ShiftedLeg.lean) proves these bounds
for both choices and allows them to be combined without independence
assumptions.

## Charging the three failures

Suppose the first leg fails the later test. Denote the other leg by
$g_{b,y}$ and its majorant by $M_{b,y}$. Where this means an ordinary
leg, use $y=b$ in these majorants, even though the one-pole acceptance
test repeats $x$. For each mark, the product $fg$ is bounded by
$T^{-20}$ times the sum of the following three nonnegative quantities.

1. **Near a pole.** The displacement $v-a$ exceeds $p$ throughout $H$.
   If $|v-x|\le p$ the two displacements from $b,y$ both have
   length at least $Q$ by separation or by the exclusion of the
   inner box. Then $M_{b,y}\le2I/Q^2$, so the gap
   $pT^{40}\le Q$ and $2M_{a,x}/p^2\le M_{a,x}^2+p^{-4}$
   give the charge
   $M_{a,x}^2+1_{\{|v-x|\le p\}}p^{-4}$.
   See [ShiftedNear](../formal/ShiftedNear.lean).

2. **Outside the large box.** If either displacement from $a,x$
   exceeds $F^2$, both have length at least $F^2/2$, since
   $|a|,|x|\le F$ and $F\ge100$. Now $M_{a,x}\le8I/F^4$.
   The bounds $I\chi\le F^2$ and $F\ge T^{40}$ give the charge
   $M_{b,y}/\chi$. This keeps an entire summable susceptibility
   row. See [ShiftedFar](../formal/ShiftedFar.lean).

3. **Weak remaining leg.** Use the small-factor estimate just proved,
   $T^{20}\eta\le T^{-20}$ and the elementary product inequality.
   The charge is $L_{a,x}^2+M_{b,y}^2$.
   See [ShiftedReject](../formal/ShiftedReject.lean).

[ShiftedSum](../formal/ShiftedSum.lean) sums the three charges.
Their respective totals on any finite subset are at most
$4T^2+81$, $2$ and $8T^2+4T^2$. For the last total use
$\sum_{|z|\le 2^{2n}}K(z)^2\le81+1250n\le2T^2$, including $z=0$.
The combined charge is at most $T^3$. Interchanging the legs adds
at most the same amount. Thus the total error is bounded by
$2T^{-20}T^3\le T^{-11}$. The argument keeps the unnormalised
product at every mark and never divides by a depleted correlation.

All eight linked Lean modules passed standalone checking and their
pinned Lake builds. Local checks of declaration types and transitive
axioms reported only standard foundations. The estimate is specific
to the stated spin products, scale window and eligibility criteria.
It does not infer a reciprocal-intersection gain from the spin bound.

## The random obstacle estimate with the old pin retained

This estimate applies after the finite graph has been cut around
a marked site. It bounds the contribution of an actual old cluster
near a displaced mark. There is **no separation condition on the
two original poles** for this estimate.

Let $z$ be the origin in a finite volume $S$. Draw the unnormalised
union cluster $P$ under $\mathrm{pinVisit}(\beta,z,a)$, with the
incoming pin at $a$ divided by $G(a)$ and the outgoing terminal
weighted by $1/\chi$. Here $a,b$ both satisfy the eligibility rule
for original poles given above. Put $l=R_{400}$ and
$N=\lfloor\exp(T/10)\rfloor$. The integrand is
$$
 \sum_{v\in S,\ |v|>l}G(v)^2
       \left(2+\frac{G(v-b)}{G(b)}\right)
       1_{\{P\cap(v+\Lambda_N)\ne\varnothing\}} .
$$
[ObstaclePrice](../formal/ObstaclePrice.lean) proves that its
unnormalised integral is at most $T^{-10}$ uniformly under the
preceding assumptions. Its stronger *obstacles_at* bound and
*obstacle_rapid* give every fixed inverse power.

To see this, set $K_x(v)=G(v)(2+G(v-x)/G(x))$. The actual visit
estimate [pinVisit_point](../formal/PinVisitPoint.lean) gives
$G(w)(1+G(w-a)/G(a))\le K_a(w)$. Enlarge the indicator of
nonempty intersection by the number of visits in the box. Points
outside $S$ have zero visit mass. The finite interchange in
[ObstacleWindow](../formal/ObstacleWindow.lean) leaves
$$
 \sum_{u\in\Lambda_N}\sum_{v\in S,\ |v|>l}G(v)K_b(v)K_a(v+u).
$$
The earlier displaced-leg bound gives
$K_x(v)\le 3T^{10}(G(v)+G(v-x))$. Thus the squared norm on any
finite subset is at most $36T^{22}$. Apply Cauchy's inequality
for each fixed displacement $u$ and use $G(v)\le I/l^2$ on the
observed set. The result is $|\Lambda_N|36IT^{22}/l^2$. Since
$N^2\le\lfloor\exp(T/5)\rfloor$ and $\log l\ge T/4$, the stated
decay follows. [ObstacleKernel](../formal/ObstacleKernel.lean)
also gives the leaf bound $\sum_v K_x(v)G(v-y)\le T^{14}$ on
arbitrary finite subsets, uniformly in $y$. All three modules
passed their pinned builds and local type and transitive axiom
checks. This proof uses the full incoming pin mass before any
conditioning on the absence of nearby holes.

## Simultaneous eligibility in the two assignments

[UniversalKeep](../formal/UniversalKeep.lean) uses the same $p,Q,F,\eta$
and $N$ as above. Take eligible $x,y$ with $|x-y|\ge R_{350}$ and
$|a|_1\le1$. Put $R=R_{385}$. For $v$ outside the $R$ box retain the
point only when $|v|>R+N$, both $v$ and $v-a$ satisfy the later
eligibility rule, and $|v-x|>p$. In the pinned assignment also
require eligibility of $v-y$. [UniversalDiscard](../formal/UniversalDiscard.lean)
proves that on every finite subset of $|v|>R$ the following raw product
has rejected sum at most $T^{-9}$.
$$
 G(v)G(v-a)\left(1+\frac{G(v-x)}{G(x)}\right)
 \begin{cases} G(v-y)/G(y)&\text{pinned},\\ 1&\text{ordinary}.\end{cases}
$$
The split at the first parenthesis matters. The ordinary summand
still has to avoid $x$ even without the factor $G(v-x)/G(x)$.
[UniversalRegion](../formal/UniversalRegion.lean) first relaxes the
exclusion around $x$ and permits the boundary strip. This makes the
initial rejection a consequence of the preceding two-leg estimate.
To put the exclusion back, bound the incoming summand by
$T^{10}(G(v)+G(v-x))$ in either case. Inside $|v-x|\le p$ the other
leg remains at distance at least $Q$ from both of its poles. The
same rescaled counting and squared-norm bound applies, costing at
most $T^{-20}T^3$.

[UniversalStrip](../formal/UniversalStrip.lean) handles
$R<|v|\le R+N$. The displaced poles are beyond $3R$, and $N\le R$.
Every pole of either leg is thus at least $R$ away. Each summand
is at most $T^{20}(2I/R^2)^2$. The volume is at most $1000NR^3$,
so the total is at most $4000I^2T^{20}N/R$, which decays faster
than any fixed inverse clock power. The three losses together are
at most $3T^{-11}$ for each incoming summand. Summing them yields
the stated bound. All four modules passed direct Lean checks,
pinned builds and local audits of types and transitive axioms.

### From the scalar estimate to the visited sets

For an outcome $P$ of the old pinned visit with incoming pole $x$,
[Removal](../formal/Removal.lean) defines a single positive remainder.
For both assignments and every $a\in S$ with $|a|_1\le1$, sum the
outgoing factor $G(v-a)$, multiplied by $G(v-y)/G(y)$ in the pinned
case, over rejected $v\in P$ outside $R_{385}$. This remainder
dominates each individual orientation pointwise. In the original
pinned mass, interchanging the two finite sums gives exactly one
visit indicator at $v$. The pinned visit inequality supplies the
missing factor $G(v)(1+G(v-x)/G(x))$ from above.
[RemovalPrice](../formal/RemovalPrice.lean) therefore bounds the
integral by $162T^{-9}\le T^{-7}$, using the crude count of at most
$|\Lambda_1|=81$ possible roots and two assignments. The two modules
passed the same build and type and axiom checks. The incoming
normaliser is the full $G(x)$ throughout, including when the finite
box lacks some neighbours of zero.
