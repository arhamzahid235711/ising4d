# When an annulus separates two current tests

Internal mathematical audit of [crossings](../proofs/crossings.tex),
[mixing](../proofs/mixing.tex) and [temperature comparison](../proofs/gap.tex).
The labels and line references below refer to the TeX at
[the reviewed commit](https://github.com/arhamzahid235711/ising4d/commit/b8b55c95ad7e79ece81d817a4c24822a3e17a7c7).
Section 6 records the uses in the leading proof. This is an argument
for review, with finite exact checks of specified features. It provides
neither specialist certification nor a Lean proof of the estimates.

## What the argument gives

* The finite tested switch below is an exact identity on admissible totals.
  It includes **arbitrary joint tests** of the two observed edge sets. A parity
  test in the uncoloured multigraph decides whether it applies. If it fails,
  the two full joint count laws on that fixed total have disjoint supports,
  even in an example where both marginals agree. A correction for exceptional
  totals is essential.
* I find a proof of `lem:neutral` when the graphs coincide on all internal
  annulus edges. This suffices for the partition estimate `lem:partgap` on
  dense reductions. The argument is independent of a positive lower bound
  on any reduced correlation.
* Given the spin and current inputs specified below, the proof yields
  `eq:insfull`, `thm:gap` and `lem:tempTV` with their stated errors. One can
  include the realised terminal label in the exterior data of `thm:gap`.
  The graph and terminal rule must be fixed before sampling the current.
  A uniform bound can then be integrated over an independently specified
  environment. Replacing the law of a graph sampled from those same
  counts needs an additional comparison.
* These estimates by themselves say nothing quantitative about survival
  after imposing a rare disconnection. In the applications one must keep
  the earlier mass, or pay for the division. The ledger below separates
  this issue from the number of couplings changed.

### Scope and inputs

Use free nearest-neighbour graphs in four dimensions and bond strengths
$0\le J_f\le\beta\le\beta_c$, one term per unordered bond. In the
transmission argument the unchanged region has constant $J_f=\beta$,
$\beta_c/2\le\beta<\beta_c$, sufficiently near criticality. A removed
vertex can be isolated when recording edge counts. Any term with a
designated terminal removed has mass zero, including a repeated terminal.
In finite volume
$$
 w_D(n)=\prod_f J_f^{n_f}/n_f!,\qquad
 Z_D^A=\sum_{\partial n=A}w_D(n),\qquad Z_D=Z_D^\varnothing .
$$
A current has mass $w_D(n)/Z_D$ on its specified source class, hence
total mass $\langle\sigma_A\rangle_D$ by the spin expansion. Independent
products use the product of the respective $Z_D$ in the denominator.
A probability law on that class is used only when $Z_D^A>0$.
Strings of labels add modulo two. The connection relation includes the
trivial path. The variation norm is the supremum against all real
measurable tests of absolute value at most one.

The analytical inputs here are Griffiths monotonicity, the full spin
bounds `eq:mms`, `eq:grad`, `eq:slidU`, `eq:coarselow`, `eq:sharpdecay`,
$\chi\ge(8t)^{-1}$ and $c t^{-1/2}\le L_*\le C t^{-1/2}T$ from
[sections 2–3](../known_results.tex). The finite inputs are
`eq:one`, `eq:hole` before its union bound, `eq:bondrule`,
`lem:peel`, the prefix construction and the growing **total** chain
count `eq:chaincount` in [sections 3–4](../lemmas.tex).
In particular, we never assume $B\asymp T$, a sharp two-point amplitude,
a law for intersections, or a mixing theorem from the literature.
Constants in the geometry are uniform over the indicated couplings
and finite volumes. Full lattice comparisons and lower bounds always
refer to the unreduced spin law.

## 1. A finite switch with a necessary and sufficient test

Let $H$ be any set of edges on which two finite graphs have identical
strengths. Fix the individual counts of both currents on every edge
off $H$, including edges available in just one graph. On $H$ fix the
total multiplicities $n_f$, label the units $1,\ldots,n_f$ separately
on each edge, and let $E$ be their union. A colouring $c\subset E$
means red units in the first current and blue units $E\setminus c$
in the second. Its boundaries on $H$ are the required whole-graph
boundaries with the respective fixed off-$H$ boundaries toggled.
For $k_f$ red units on edge $f$ there are $\binom{n_f}{k_f}$ choices.
Each labelled colouring receives the same weight
$$
 \frac{w_1(\mathrm{fixed})w_2(\mathrm{fixed})}{Z_1 Z_2}
                 \prod_{f\in H}\frac{J_f^{n_f}}{n_f!}.
$$
Indeed $\binom{n}{k}/n!=1/(k!(n-k)!)$. A zero coupling requires
$n_f=0$ on that common edge. Multiplication by a nonnegative weight
depending only on terminal labels, the fixed counts and the uncoloured
total changes none of the identities.

Fix two disjoint edge sets $I,O\subset H$ and write the same letters
for all their units. For boundary change $D$ in both colours require
$$
 \partial t=D,\qquad t\cap I=\varnothing,\qquad O\subset t. \tag{1}
$$
This has a solution exactly when **every component including isolated
vertices** of the free-edge graph $E\setminus(I\cup O)$ contains an even
number of vertices of $D\triangle\partial O$. Necessity follows by
summing degrees on the component. For sufficiency pair these vertices
within each component, add connecting paths modulo two and then toggle
all of $O$. Thus (1) can be decided and a solution selected, for example
by a least labelled subset, using only the fixed data. A colour-specific
witness is sufficient to prove existence of this same constraint (1).
It never serves as an adaptive map of the current being summed.

On totals passing (1), $c\mapsto c\triangle t$ bijects the two source
classes. It carries red counts on $I$ into red counts on $I$ and red
counts on $O$ into blue counts on $O$. Hence, with $A,B$ the original
boundary requirements on $H$,
$$
 \sum_{c:\ \partial c=A,\ \partial(E\setminus c)=B}
       F(c|_I,c|_O)
 =
 \sum_{d:\ \partial d=A\triangle D,\ \partial(E\setminus d)=B\triangle D}
       F(d|_I,(E\setminus d)|_O). \tag{2}
$$
Here $F$ reads counts, may be non-product, and may also read all
unchanged data. The labelled identity even allows tests of the labels
themselves. Further restrictions depending on the sum or the indicated
data can be included in $F$. This is the role of
[CurrentSwitch.constrained_switch](../formal/Switch.lean).

There is a converse for the full count histograms on a fixed total.
Suppose $c,d$ contribute to the same observed entry of the two sides of
(2). Permute the labels of $d$ on each tested edge to match $c$ on
$I$ and its complement on $O$. These permutations preserve its
boundaries. Then $c\triangle d$ solves (1). Thus in the absence of
(1) the two observed supports are disjoint. If an ordinary boundary
toggle still exists and each class has mass $m$, their variation
distance on this total is exactly $2m$. On summing over different
totals one gets the **upper bound** twice the exceptional untested
mass. The converse concerns full counts on exactly the protected sets,
and does not require disjointness after a coarser projection.

Two distinct uses of this statement deserve separation.

1. For the crossing on unequal graphs take $H$ to be all internal
   annulus bonds, hold both colours' other counts fixed and use
   $I=O=\varnothing$. A path in $H$ from $z$ to $w$ gives a toggle
   with boundary $zw$. Preserve the local component test of the sum.
   Switching an edge of differing strength would in general change
   the weight, as seen from one unit on a single bond.
2. For the insertion on $D$ use two copies of **that same graph** and
   allow all edges in $H$. On the $py,\varnothing$ side require
   $p\leftrightarrow z$ in the sum. On the $pz,zy$ side it is
   automatic. The ordinary toggle of boundary $zy$ exists on every
   such total, by the single-current source paths and the visit.
   This includes $p=y$ with a genuine visit test, $p=z$ with a trivial
   visit, and $z=y$ with $D=\varnothing$. On a bad total the untested
   masses therefore still agree. In (1) take all inner units and all
   units exterior to the specified intermediate box. A test farther
   out is a projection. The comparison of different domains in the
   transmission theorem takes place **after** this insertion.

### Counterexample to inferring the joint identity from the marginals

Take a ladder with inner rung $01$, sides $02,24$ and $13,35$, outer
rung $45$. Give the left side edges multiplicity two, all others
multiplicity one. The middle rung $23$ is absent. Set $p=0,z=2,y=4$.
On $04,\varnothing$ the red counts on $01$ and $45$ agree by parity at
$1,3,5$. On $02,24$ the red count on $01$ and the blue count on $45$
are opposite. Each bit is fair, since toggling one copy on each edge
of the cycle flips it without altering boundaries. The two histograms
are respectively $(0,0),(1,1)$ and $(0,1),(1,0)$, each entry occurring
four times among the eight admissible labellings on its side. The test
of equality has expectations one and zero. The residual $24\triangle 45$
has just one vertex on each free side. The ladder can be embedded
along parallel lattice lines and the sides subdivided to give any
desired separation. This is a failure of a shortcut at fixed total.
Its mass is subject to the exceptional-event estimate below.

## 2. Geometry independent of the mixing argument

Put $L(r)=\log^8(2+r)$ and $s=L(r)/r^2$. The comparison here works
also when the surrounding graph is already depleted. For a supplemented
component $K$ of $a$ with sources $ay,\varnothing$, reduce every bond
internal to a window $U$ by a factor $\exp(-c_0s)$, with $c_0>0$
sufficiently small. In the component weight the exterior ratio
$(Z_{D-K}/Z_D)^2$ increases by Griffiths. In the internal sum, specify
each count as zero, odd or positive even. Each positive count has
bounded conditional mean uniformly down to $J\downarrow0$, by the
series for $\sinh J,\cosh J-1$. Only $O(|K\cap U|)$ internal edges
are affected. Integrating the logarithmic derivative in $\log J$
gives $W_D^{ay}(K)e^{-s|K\cap U|}\le W_{D'}^{ay}(K)$.

If $u$ is at distance at least $c_1r$ from $U^c$ and from $a$,
then $G_{D'}(a,u)\le C_A r^{-A}\langle a-u\rangle^{-2}$ for each
fixed $A$, with a constant also depending on $c_1$. Indeed, in the
box of radius $c_1r/3$ about $u$ the strengths are bounded by
$\beta_c e^{-c_0s}$. The full comparison temperature has sharp
length $O(r/\log^3 r)$. Crossing that box costs a factor at most
$C r^3 e^{-c\log^3 r}$ by the Simon–Lieb boundary sum, retaining
$G_{D'}(v,a)\lesssim\langle a-u\rangle^{-2}$ outside. For this
Simon–Lieb bound add a sourceless box current, mark a unit on an
exit bond of the first current whose inner end is joined to $u$
inside the box, remove that unit at cost $J'_f$, and switch from
$u$ to the inner end on the common box edges. An exit exists by
parity. Counting units compensates the factorial on removal.

For $|a|\ge4r$ and a nonnegative terminal function $h$ let
$C_h=\sup_{u\in\Lambda_{2r}}G(u,h)$. Then
$$
 W_D^{ah}(K\cap\Lambda_r\ne\varnothing)
       \lesssim r^2 L(r)\langle a\rangle^{-2} C_h. \tag{3}
$$
For $U=\Lambda_{2r}$ bound components of size at least $1/s$
in $U$ by $s\sum_{u\in U}G(a,u)G(u,h)$ using one visit.
For the others use at most $e$ times the primed hit mass,
the same visit bound on $\Lambda_r$ and the collar estimate
on the first leg. This proves (3) without an endpoint distance
restriction on $h$. With $h=\mathbf 1_y$ for $|y|\ge4r$ it yields
`eq:hitbox`. Taking $U$ between radii $r/3$ and $3r/4$ and
counting a visit to radius $\lfloor r/2\rfloor$ on the small part
gives $W_D^{ay}(K\not\subset\Lambda_r)\lesssim r^{-2}L(r)$ for
$|a|,|y|\le r/4$. Adding a sourceless supplement proves the same
upper bounds for the single component.

For a single source trail to $y$, $|a-y|\ge2r$, examine incident
edges in a fixed order for parity and follow the next unexamined odd
edge. Stop on first reaching distance $\lfloor r\rfloor$ from $a$.
Prefixes with length $\le C_1r^2/L(r)$ have mass at most
$C_{A,C_1}r^{-A}\langle a-y\rangle^{-2}$. Indeed a prefix weight
is the product of examined parity sums times the unexamined
sourceless partition function divided by the original one. The ratio
increases on reducing all couplings, the parity sums lose a bounded
factor in total since at most eight edges per step were examined.
At each possible first boundary point the sum of primed prefix weights
is at most its primed correlation with $a$, by targeting that point.
Sum over the boundary and retain the unprimed continuation factor
$\lesssim\langle a-y\rangle^{-2}$. This proves `eq:shortprefix`.
The proof uses an odd trail with distinct edges, not distinct visits.

### Unequal domains in the neutral crossing

Let $M\ge32m$ with $m$ large. The two graphs agree on all edges with
both endpoints in $m\le |v|\le M$. Each current has zero or two
sources. Designate the component of a nontrivial pair in its own
colour. Count components of the restricted sum meeting radii $2m$
and $\lfloor M/2\rfloor$ and missing both designated components.
Their expected number is
$$
                 \lesssim L(m)L(M)m^2/M^2 . \tag{4}
$$
For positive source mass use probabilities. In masses, multiply
(4) by the product of source correlations, thus also covering
zero mass.

For each candidate local component $S$, its identity depends only
on counts incident to $S$ inside the annulus. With the other colour
fixed, explore all whole single components meeting $S$. On source
avoidance their incident counts are sourceless, and the complementary
mass ratio is at most the original pair correlation by Griffiths.
Do this successively to both colours. Summing over $S$ now gives
exactly the expected **count** for sourceless currents on the two
graphs as an upper bound. There is no disjointness assumption on
the candidate events or on the full components outside the annulus.

Set $U=[m,4m]$, $V=[M/4,M]$ in radial coordinates. For pairs
$z\in U,w\in V$ connected in the restricted sum, the first use of
(2) gives the upper bound $G_1(z,w)G_2(z,w)\lesssim M^{-4}$.
It preserves every further local-component restriction. The following
three estimates exhaust the possibilities.

| Window counts in the local component | Count and division | Cost |
|---|---|---|
| Both at least $m^2/L(m),M^2/L(M)$ respectively | All pairs in $U\times V$, divide by both thresholds | $C L(m)L(M)m^2/M^2$ |
| Below threshold in $V$ | Use radii $2m,M/2$, first trail from $w$ to distance $\lfloor M/8\rfloor$ | $C_A m^4 M^4 M^{-A}M^{-4}$ |
| Below in $U$, at least threshold in $V$ | Use radius $2m$ and **all** $w$ in the component in $V$, divide by $M^2/L(M)$, start at $z$ to distance $\lfloor m/2\rfloor$ | $C_A m^{4-A}L(M)/M^2$ |

In each short case, after the unrestricted source switch the first
colour has its own trail from one marked site to the other. Up to
the stated distance it lies inside the window and its vertices are
in the original local component of the sum. Bounded degree and no
repeated edge imply the short-prefix bound there. The other colour
costs $C M^{-2}$. Take $A=10$. In the third row a crude count without
the division loses uniformity for $M$ arbitrarily large compared with
$m$. Nothing was switched where the two couplings differ.

### Local paths

For `cor:detnear` take $a\in\Lambda_n$, $2\le n<N$, $h$ supported off
$\Lambda_{4N}$ and $\sup_{\Lambda_{2N}}G(\cdot,h)\le C_0$. For the sum
of two currents use the same graph, with the same root for both arms
or one independent sourceless current. In unnormalised mass the event
of **any** wrong root membership in $\Lambda_n$ when paths are confined
to $\Lambda_N$ costs at most $C L(N)^2(n/N)^{1/2}$.

Take $n_1=(nN)^{1/2}$ and $m=(n_1N)^{1/2}$. Bounded separations can
be handled by the mass bound. Up to its first hit of radius $N$ the
trail has at least $N^2/L(N)$ distinct sites in $[N/4,N/2]$ except
for $O_A(N^{-A})$ mass. In the prefix argument above, lower only
couplings internal to that window. The number of affected examined
edges is bounded by eight times the number of **distinct** visited
sites there. Sum primed prefixes to the first boundary points by
counting a visit to radius $\lfloor 3N/8\rfloor$ in the corresponding
supplemented pairs. The collar estimate absorbs both surface counts.
The continuation costs at most $C_0$.

If the trail subsequently returns to $\Lambda_m$, stop on first
visiting each of these candidate sites $u$ before the boundary.
The prefix weights cost $G(a,u)$ and the unexamined continuation
hits $\Lambda_m$ at cost $C m^2 L(m)N^{-2}$ by (3). Sum over $u$
at cost $O(N^2)$ and divide by $N^2/L(N)$. Absent a return, all
trail vertices in $\Lambda_m$ connect locally. A failed connection
from $\Lambda_{n_1}$ in the single source component then needs a path
off the trail across $[2n_1,m/2]$. Indeed follow a path to its first
trail vertex. If it stays inside $\Lambda_m$, the connection succeeds.
Every edge with both ends off the trail is unexamined. Conditionally
on the completed trail and its recorded parities those remaining counts
are sourceless on the unexamined graph. Add an independent sourceless
copy there and apply (4). The two costs use
$(m/N)^2=(n_1/m)^2=(n/N)^{1/2}$.

In the sum, a missed connection inside $\Lambda_n$ requires a path
out to radius $n_1$ in a local annulus component disjoint from both
designated single components. A contact would give a local connection
by the single-colour estimates just proved for $\Lambda_{n_1}$.
Use (4) on the original common graph with $(n/n_1)^2=n/N$.

## 3. The partition ratio and one-sided domination

The [paper version of the finite result](../proofs/toggle.tex) also permits different
strengths on $I,O$. In that case, on a fixed total $N$ the raw weight
of a colouring with counts $n,m$ is $\prod_f J_f^{n_f}K_f^{m_f}/N_f!$.
The same toggle preserves it when $J=K$ off $I\cup O$ and the target
graphs exchange their strengths on $O$. Use raw sums then, as the
two sourceless normalisers may change.

In particular let $\mathcal T$ denote feasibility of (1) with empty
boundary. Under the independent sourceless pair on $D,D-I-O$ one has
the **exact** formula
$$
 \frac{Z_{D-O} Z_{D-I}}{Z_D Z_{D-I-O}}
          =\mathbb P_{D,D-I-O}(\mathcal T). \tag{5}
$$
Indeed exchange the strengths on $O$ using (2) on $\mathcal T$.
On the target graphs $D-O,D-I$, every positive-weight colouring
supplies a witness, all its blue units. Thus (5) includes the lower
bound $ZZ_{-I-O}/(Z_{-I}Z_{-O})\ge1$. The failure of $\mathcal T$
forces some component of the total to meet endpoints of both sets.
Otherwise the units in all components meeting endpoints of $O$
supply (1). This implication can be strict.

For $I$ inside $\Lambda_m$, $O$ outside $\Lambda_M$, $M\ge256m$,
such a path crosses the annulus from $2m$ to $M/2$ on which the
graphs agree. Apply (4) there to get
$\epsilon=C L(m)L(M)(m/M)^2$. For $\epsilon\le1/2$, the upper
bound on the reciprocal of (5) is $(1-\epsilon)^{-1}\le e^{2\epsilon}$.
One-step margins are absorbed by enlarging $m$ and shrinking $M$
by a bounded amount whenever the ratio is large. For bounded $m$
one may enlarge it to a fixed large value, changing only constants.
Partial reductions can equivalently be performed by deleting a
parallel bond of strength the decrement. Project by summing the
parallel counts before invoking (4). This preserves the path test.
There is no cost proportional to the number of changes.

For joint variation of a single sourceless current take two independent
copies on $D,D$. Swap all units in components of their sum meeting
endpoints of $O$ on **every** configuration. This involution preserves
the measure. The first result has the original first inner counts
and the original second outer counts unless there was a crossing.
Their joint law is therefore within $2\epsilon$ of the product.

For a single source set $A$, a tested edge set $E$ and fixed counts
$x$ on it, the corresponding mass is
$$
 w_E(x)\frac{Z_{-E}}{Z}
             \langle\sigma_{A\triangle\partial x}\rangle_{-E}.
$$
Hence for any reductions off $E$, Griffiths gives the domination
$\mu'\le C_E\mu$ of the entire projected law, where
$C_E=(Z'_{-E}/Z')/(Z_{-E}/Z)$. Removed designated terminals lose
their mass and respect this direction of the inequality. The same
bound holds for tests that record a terminal label by summing this
inequality term by term with its prescribed nonnegative weight.
Formula (5) bounds $\log C_E$ by $2\epsilon$ for either placement
of the tests. If tested sets or changes are split into several
regions, telescope the logarithmic ratios on the intermediate
graphs. For two tested sets $E_1,E_2$, for example, the cost is the
one for $E_1$ and the cost for $E_2$ on $D-E_1$. For finite measures
this domination implies
$$
 \|\mu'-\mu\|\le |\mu'(1)-\mu(1)|+2(C_E-1)\mu(1) . \tag{6}
$$
It follows by integrating the positive part first. A small ratio
cost alone gives a one-sided result. Both directions in the
transmission theorem require the mass comparison below.

### Limits of tested laws

For fixed source labels in a free exhaustion the local count masses
converge even on a fixed depleted graph. The exponential generating
function of finitely many counts is the corresponding spin expectation
with the source product and finitely many extra factors
$\exp\{J_f(e^{s_f}-1)\sigma_i\sigma_j\}$. Expand these into finitely
many spin products. Each expectation has its free limit by Griffiths,
and a positive $s_f$ gives tightness. Subcritical weighted terminal
sums are dominated by $G(a,y)h(y)$, which is summable for all allowed
$h$. In passing nonlocal cluster statements from finite volume at
fixed subcritical temperature, first truncate the terminal labels.
A connection of a fixed vertex to a distant one, for a pair on the
same graph with fixed sources, is bounded in mass by the product
of the two source correlations after toggling those vertices.
A pairing bound at the distant vertex and subcritical exponential
decay give summable boundary tails. The unequal-domain use of (4)
in (5) is entirely finite-volume. The cost estimates therefore
pass first to cylinders, then to all exterior tests by a monotone
class for the finite measures. In particular one never fixes an
infinite total in order to perform a switch. At criticality the
temperature comparison uses only finite projections, with uniform
finite-volume bounds extended by continuity.

## 4. Reconstructing transmission

Fix $d>0$, $0<\eta_0\le1$, $c_0>0$, $C_0\ge1$ and, for the displaced
root, $c_2>0$. Here $\eta_0$ denotes the exponent in `thm:gap`,
separate from the later $H/T$. Let
$$
 2\le n<N\le\rho_2=t^{-1/2}T^{-4},\qquad J=\log N,\qquad
 \delta=\min(\log(N/n),J/2)\ge dJ^{\eta_0},\quad K=\delta^{1/4}.
$$
Use arbitrary reductions incident to $\Lambda_n$ in $D_-$ and to
$\Lambda_N^c$ in $D_+$, and both in $D$. Inner edges have both ends
in $\Lambda_n$, outer edges both outside $\Lambda_N$. For $p\in\Lambda_n$
one obtains in variation
$$
 \left.\mathcal W_D^{p h^Y}\right|_{\mathrm{in,out},Y}
 =
 \left.\mathcal W_{D_-}^{p h^*}\right|_{\mathrm{in}}
       \otimes
 \left.\mathcal W_{D_+}^{b h^Y}\right|_{\mathrm{out},Y}
       +O(e^{-cK}). \tag{7}
$$
Here the subscript $Y$ on a restriction permits recording the actual
endpoint in the exterior test. Take $b=0$ or
$\log(N/(1+|b|))\ge c_2\delta$. The three choices of $h^Y(x)$ are

* $\mathbf 1_{\{x=y\}}/G(y)$ for $|y|\ge N$ and
  $G(y)\ge c_0\langle y\rangle^{-2}\log^{-C_0}(2+|y|)$,
* $h^*(x)=1/\chi$,
* $e^{\lambda\cdot x}/C_\lambda$ for $\|\lambda\|_2 N\le C_0$,
  $C_\lambda=\sum_xG(x)e^{\lambda\cdot x}<\infty$.

All denominators in (7) are those of the full lattice at zero.
In particular, the exterior mass is permitted to vanish. The constants
depend only on the fixed parameters and model, uniformly in $C_\lambda/\chi$.
It suffices to prove (7) for large $J$. Bounded $J$ is absorbed by
the full mass bound. In this proof $\varepsilon$ denotes any
$C e^{-cK}$, with constants adjusted finitely often. Since
$\log J=o(K)$, multiplying by a fixed power of $J$ is harmless.

### Bands and localising the marker

Take $k=\lfloor K^3\rfloor$ equal intervals of length
$h=\delta/(2k)\ge K/2$ in $[J-3\delta/4,J-\delta/4]$. For
interval $i$ take log radii at its quarter point, midpoint and
three-quarter point, giving $a_i,R_i,b_i$. In
$D_i=\{R_i/J<|z|\le R_i\}$ set $s_i=\sum_{D_i}G$,
$\mu_i(z)=G(z)/s_i$. Each band has log gaps at least
$h/4-\log J\ge K/16$ from both boundaries for large $J$.
By `eq:slidU` and the coarse lower bound,
$S_{4R_i}\lesssim s_i$ and $s_i\gtrsim R_i^2/J$. Indeed
$S_{R_i/J}\lesssim R_i^2/J^2$. For $z\in D_i$,
$$
 \frac{G(p,z)}{G(z)}=1+O(\varepsilon),\qquad
 f_Y(u)=G(u,h^Y)=1+O(\varepsilon)\quad (|u|\le2b_i).
$$
The first ratio costs at most $C J n/|z|$ in error by `eq:grad`.
For deterministic $Y$ bound the other error by
$C b_i\log^{C_0}(2+|y|)/|y|$ using the same gradient. The
logarithm need not be comparable to $J$, since $(\log x)^{C_0}/x$
eventually decreases. These estimates also hold with a deterministic
$y$ in a later band by the coarse lower bound there.
For the tilt use $f_Y(u)=e^{\lambda\cdot u}$ and $C_\lambda\ge\chi$
by inversion symmetry. For both non-point terminals the mass from
any such $u$ of $|y|\le4b_i$ is
$O(b_i^2/\chi)=O(\varepsilon)$ by the upper cutoff on $N$.

Use one first current and independent sourceless supplements, one per
band, all on $D$. In the sum with supplement $i$, let $V_i$ be the
number of sites in $D_i$ connected to $p$, divided by $s_i$. For
integers $l\ge1$, the many-visit argument gives
$\mathcal W_D^{p h^Y,\varnothing}[V_i^l]\le(Cl)^{2l}$.
Indeed each chain has its terminal leg at most a constant in the
full normalisation and its $l$ sites can be summed backwards at
cost $S_{4R_i}^l$. The growing count bounds the total number of
chains including multiplicities. No extra $l!$ is charged.
Thus the expected excess over $K^2$ is at most
$K^2(Cl/K)^{2l}$ with $l=\lfloor c'K\rfloor$ for small fixed $c'$,
giving $\varepsilon$.

For $\widetilde V_i$ instead count sites in $D_i$ connected to radius
$a_i$ within $[a_i,b_i]$ and cap the normalised result at $K^2$.
The mass of $|V_i-\widetilde V_i|$ is $O(\varepsilon)$.

* For a true but missed visit at $z$ the ordinary switch gives
  $pz,zy$. A single $pz$ path contained in $\Lambda_{b_i}$ would
  give the required connection. The lost mass is at most
  $C b_i^{-2}L(b_i) f_Y(z)\le \varepsilon G(p,z)$ by the exit
  bound and $G(p,z)\gtrsim R_i^{-2}/J$. Sum and divide by $s_i$.
* A spurious visit requires a crossing from $a_i$ to $R_i/J$
  off the full component of $p$. Given that component, both
  remaining currents are sourceless on its induced complement.
  Use (4) for **any** such error, at cost
  $C J^{16}(a_iJ/R_i)^2$. Multiplication by $K^2$ suffices for
  the capped test. Together with the excess bound, this avoids
  multiplying a rare event by the volume of the band.

### One insertion against an arbitrary joint test

Fix $m=n$ or $b_{i-1}$, or any $m\ge n$ with
$\log((R_i/J)/m)\ge c'K$ for fixed $c'>0$. A bounded test $F$
with $|F|\le1$ may read the first counts inside $\Lambda_m$ and
outside $\Lambda_N$ and the endpoint label. Earlier supplements
can be held fixed, then averaged independently. For auxiliary
terminals in later bands use only the inner test. In (2) take
the inner edges up through $m$ and all units with both ends outside
$\Lambda_{b_i}$ as the outer constraint. This gives, with the right
side tested on two separate currents,
$$
 \mathcal W_D^{p h^Y,\varnothing}[F\widetilde V_i]
 =\frac1{s_i}\sum_{z\in D_i}
       (\mathcal W_D^{pz}\otimes\mathcal W_D^{z h^Y})[F]
       +O(\varepsilon). \tag{8}
$$
Here is the estimate for the exceptional totals before the sum.

Use the raw $V_i$ as above, and on the new side fix the label $y$.
Suppose $y$ is outside $\Lambda_{b_i}$, the red $pz$ component
stays inside, the blue $zy$ component misses $\Lambda_m$, and no
other single component in either colour meets both $\Lambda_m$ and
$\Lambda_{b_i}^c$. Take all units in each colour's own components
meeting $\Lambda_{b_i}^c$. This set contains every required outer
unit and no forbidden inner unit. Its red part has empty boundary
and its blue part has boundary $zy$. The set therefore proves
feasibility of (1) for this total. The **same selected toggle** of
the total is then used on every colouring, including ones that were
not witnesses. The union bound for failure uses the following costs.

| Failure on the $pz,zy$ side, with $z$ fixed | Unnormalised cost after summing $y$ |
|---|---|
| $\lvert y\rvert\le b_i$ | $C G(p,z)b_i^2/\chi$ for a non-point rule and zero for the other terminals |
| Short exit | $C L(b_i)b_i^{-2} f_Y(z)$ |
| Long hit of $\Lambda_m$ | $C G(p,z) L(m)m^2\langle z\rangle^{-2}$ by (3), also for remote deterministic or tilted $Y$ |
| Crossing of a different single component | $C G(p,z) f_Y(z) L(m)L(b_i)(m/b_i)^2$ by exposing the single source component, adding a sourceless copy on the complement, then using (4) |

Each is at most $\varepsilon G(p,z)$, uniformly in all reductions.
For bounded $m$ one can enlarge the inner forbidden set by a fixed
amount. The untested masses on bad totals agree by the ordinary
switch, so twice this sum bounds the tested variation. The summation
cost is $\sum_{D_i}G(p,z)/s_i=1+O(\varepsilon)$. This proves (8).
No exceptional term has been divided by $G_D(p,z)$ or by
$G_D(z,h^Y)$.

### The remainder and the two changes of graph

Write $\lambda_0=K^{-2}$ and $P_i=\prod_{l<i}(1-\lambda_0\widetilde V_l)$
for $1\le i\le k+1$. It lies in $[0,1]$ and
$P_i=1-\lambda_0\sum_{l<i}P_l\widetilde V_l$. On the full lattice
let $u_i(Y)=\mathbb E^{pY}P_i$ in the probability law normalised by
$f_Y(p)$, and $L_i(Y)=\mathbb E^{pY}P_i\widetilde V_i$.
For a remote terminal or any terminal in a band later than $i$, (8)
with the earlier supplements in the inner data gives
$$
    \left|L_i(Y)-\sum_{z\in D_i}\mu_i(z)u_i(z)\right|
             \le\varepsilon .
$$
All the full ratios used here are $1+O(\varepsilon)$. Subtract the
telescoping identities for any two terminals admissible after $i-1$
insertions. Each summand differs by at most $2\varepsilon$. Thus
the variation of $u_i$ for terminals from band $i$ on is at most
$2(i-1)\lambda_0\varepsilon$. Consequently
$$
 |u_{i+1}(Y)-(1-\lambda_0)u_i(Y)|
 \le \lambda_0(1+2(i-1)\lambda_0)\varepsilon,
$$
and $u_{k+1}(Y)\le e^{-k\lambda_0}+k^2\lambda_0\varepsilon$.
In particular $k\lambda_0\ge K-1$ suffices.

For [IsingResidual.Estimates](../formal/Residual.lean) use Lean index
$i-1$ for paper index $i$, parameter $a=\lambda_0$, terminal set
$S(i-1)$ consisting of the three remote types and all points in bands
$i$ through $k$, and $S(k)$ consisting of the remote types alone.
Set $P(i-1)=u_i$, $L(i-1)=L_i$. Use as finite type of sites the union
of bands, extend each row $\mu_i$ by zero, and map sites outside its
band to any fixed point in that band for `next`. This last convention
ensures `landing` even off the support. The bands have positive mass,
the sets are nested, $u_1=1$ and the recursion follows from the
product definition. The preceding bound supplies `insert` in the
written argument. The Lean lemma assumes this field.

On $D$ the remainder $P_{k+1}$ reads only the band annuli and is
nonnegative. Drop both sets of changes there by the domination of
section 3 of this note. Per current the logarithmic cost is at most
$$
 C J^{16}\big(((n+1)/a_1)^2+(b_k/(N-1))^2\big),
$$
with fixed enlargements for bounded inner radius. The product over
$k+1$ currents still costs $1+O(\varepsilon)$ and the full first
mass is $f_Y(p)=1+O(\varepsilon)$. Therefore
$\mathcal W_D^{p h^Y}[P_{k+1}]=O(\varepsilon)$ including the independent
supplements.

Expand one as the remainder plus the sum of insertions, retaining a
joint test of the stated inner and outer data. The test at insertion
$i$ also contains $P_i$ and so still has bound one.

1. For the short $pz$ factor and previous supplements, remove the
   outer reductions. The tests are inside $\Lambda_{b_i}$, hence the
   log cost is at most $C J^{16}(b_i/(N-1))^2$ per current. The
   supplements have unchanged total mass. The difference in first
   masses is at most the cost of an exit to $N/2$ from $p,z$ on
   $D_-$ by `eq:hole`, at most $C L(N)/N^2\le\varepsilon G(p,z)$.
   One can delete everything outside $N/2$ since that is a stronger
   reduction. Use (6) on the joint projection before multiplying by
   $P_i$.
2. For the long $z h^Y$ factor drop the inner reductions. The log
   cost for counts outside $\Lambda_N$ is at most
   $C J^{16}((n+1)/(N-1))^2$. The difference of whole masses is
   bounded by a visit to $\Lambda_{2n+2}$ in $D_+$, by `eq:hole`
   and Griffiths, at most $\varepsilon$ by (3). Estimate (6) applies
   to the joint observation including $y$.

All resulting errors have the required factor $G(p,z)$ in the
product. After division by $s_i$, summation in $z$ and multiplication
by $k\lambda_0\le K$ the error remains $O(\varepsilon)$. We have
obtained `eq:gapinsert`. Under $D_+$ alone, integrate out the inner
data. The coefficient of the exterior law from $z$ is then
$\lambda_0\mu_i(z)((1-\lambda_0)^{i-1}+O(\varepsilon))$, independent
of $p$ up to the displayed error. To compare with an additional root
$b$, first enlarge $n$ to include it in this argument for $D_+$.
The new gap is at least $\min(1,c_2)\delta$. No assertion about
root independence on a graph with arbitrary inner defects was used.
This proves the replacement in $D_+$, in particular for all band
sites since their log gap from $N$ is at least $\delta/4$.

In the general expansion this moves every exterior factor to the
same chosen $b$ at total cost $O(k\lambda_0\varepsilon)$. The
sum of inner factors is identified by performing exactly the same
expansion, with the same bands, for $D_-$ alone and terminal $*$.
Every corresponding full exterior factor has total mass one.
This proves (7). Without reductions, division by $f_Y(p)$ and taking
marginals give `eq:betterend`, `eq:bettercov` and `eq:rootmove`.
For fixed products of independent colours, telescope the measures
one at a time with a single joint test. This step uses uniform mass
bounds, not a factorisation of the test.

## 5. Temperature comparison and the two-ball bound

Write $u\ll_* v$ for $\log(v/u)\ge cH$, $H=j^{1/100}$ and
$\mathcal E=O_A(j^{-A})$ for every fixed $A$. Take
$\log N\asymp j$, $m\le N\ll_*t^{-1/2}$ and a fixed family of
strengths $\beta u_f$, $0\le u_f\le1$. The claim of `lem:tempTV`
is a variation estimate for the restriction inside $\Lambda_m$ of
a single current of sources $ab$ in $\Lambda_N$, or sourceless.
The reference divisor is $G^\circ(a,b)$, or one. It is held fixed
throughout. If an endpoint was deleted the statement is trivial.

Put $R=N e^{c'H}$ with $0<c'<c$ where $c$ is the specified gap.
First remove the exterior of $\Lambda_R$ at either temperature.
In any larger finite volume the log cost on the tested counts,
enlarging $m$ to $N$ for the estimate, is $O(j^{16}(N/R)^2)$
by (5). The change of total normalised mass is at most
$$
 C\frac{L(R)}{R^2 G^\circ(a,b)}
      \lesssim j^9(N/R)^2
$$
by `eq:hole`, `eq:exitbox` and $G^\circ(a,b)\gtrsim N^{-2}/\log N$.
For no sources the mass is unchanged. Thus (6) gives a negligible
variation cost uniformly in the larger volume. At criticality these
finite bounds hold by continuity from below.

In the finite box let $\nu_i$ be the mass function at
$\beta_0=\beta_c-t,\beta_1=\beta_c$ with this fixed divisor,
$M_i=\nu_i(1)$ its total mass, and use subscript $h$ for
$\sqrt{\beta_0\beta_1}$. Direct multiplication gives
$$
    \sum_n\sqrt{\nu_0(n)\nu_1(n)}
        = M_h \frac{Z_h}{\sqrt{Z_0 Z_1}},\qquad
     0\le M_0\le M_h\le M_1\le 1.
$$
Here $Z_i$ is the **sourceless** partition function.
By the covariance bound by two products in `eq:bondrule`,
$M_1-M_0\lesssim t\log(2+R)/G^\circ(a,b)$, or zero without
sources. Indeed each oriented sum is at most $C\log(2+R)$ by
Cauchy–Schwarz and the critical inverse-square bound in the box.
Likewise the second derivative of $\log Z$ in $\log\beta$ is
bounded by $C R^4\log(2+R)$. The sum of means costs $C R^4$,
and for each fixed bond the covariance row costs $C\log(2+R)$,
including the diagonal. Thus the logarithmic midpoint defect costs
$C t^2 R^4\log(2+R)$. It follows that
$$
  \sum_n(\sqrt{\nu_1(n)}-\sqrt{\nu_0(n)})^2
    \le M_1-M_0+C t^2 R^4\log(2+R)=\mathcal E .
$$
The sum of the squares of the sums of the square roots is at most
four. Cauchy–Schwarz gives the desired variation estimate. This proof
uses $t R^2\le e^{-2(c-c')H}$ and $\log R\asymp j$, without any
upper restriction of the form $T\le j^C$. The estimates are
uniform even if the fixed graph has arbitrarily many holes inside
the tested set.

For the one-sided bound after `eq:twoballcost` take a $pz$ current
divided by $G(p,z)$ with $D=|p-z|$,
$G(p,z)\ge j^{-C}\langle D\rangle^{-2}$.
The tested radii are $l_p,l_z\ll_*D$. Keep reductions
up to radius $l_0$ at $p$, $l_p\ll_* l_0\ll_*D$. All additional
reductions are outside the two larger balls of radii
$l_p'\gg_*l_p,l_z'\gg_*l_z$. The logarithms of these test and
intermediate radii are comparable to $j$. Applying (5) to the two
sets in succession costs at most
$C j^{16}[(l_p/l'_p)^2+(l_z/l'_z)^2]$ in the log. This gives
an upper bound for any nonnegative joint test after dropping those
additional reductions. Apply (7) at $p$ with inner radius $l_0$
and an intermediate radius $\le\min(D/4,\rho_2)$, with the prescribed
gaps on each side. The exterior factor is now the full $pz$ law.
Read it in reverse from $z$ to $p$ and apply `eq:betterend` at $z$
with inner radius $l_z$ and another such intermediate radius. Both
terminals satisfy the deterministic lower bound since $\log D\gtrsim j$.
The resulting product is the mass from $p$ to $*$ in the retained
graph and the full probability from $z$ to $*$. The resulting error
is $\mathcal E$ times the supremum of the test. The direction
of domination matters.

## 6. Where the comparisons enter the leading proof

In this ledger $r_i=\exp(j+iH)$, $r=r_0$, $j+300H\le T/2\le2j$
with the stated fixed shifts of the upper bound. For every fixed
$i\le150$ used below, $r_i\ll_*\rho_2$. A comparison written
$(r_i,r_k)$ uses the first radius for the inner test and all inner
changes, and the second for the start of the outer region, unless
different test radii are specified. One can decrease the outer cutoff
by a factor two so that paths at that radius use only exterior edges.
The log gap is $(k-i)H+O(1)$ and the log of the upper radius is
$\asymp j$. Thus (7) applies with $\eta_0=1/100$ and a fixed $d>0$,
giving $O(\exp(-c j^{1/400}))=\mathcal E$. Fixed power gaps
$(r^\gamma,r^{\gamma'})$ with $0<\gamma<\gamma'$ give
$\eta_0=1$. Every use of $\mathcal E$ permits decreasing the
exponent in the exponential a fixed number of times, or first
requesting any larger polynomial accuracy.

All unspecified graphs in this ledger are the full lattice.
A star uses the original $1/\chi$ on every graph. A finite leg
uses the full $G$ at its indicated displacement. The normaliser
at a neighbouring root may stay at zero because `eq:grad` gives a
relative $\mathcal E$ for the retained distant legs. Every product
comparison is for a joint test of the independent input currents.
Use a variation estimate or, only for nonnegative tests, the
one-sided domination. The presence of two separately accurate
marginals would not suffice.

### Critical arms and intersection estimates

* [Avoidance, lines 4–23](../proofs/avoidance.tex).
  For any fixed inner test choose $N$ tending to infinity,
  $\delta=(\log N)/2$, and compare any two fixed far terminals
  $|y|,|y'|\ge N$ to the same weighted law. Send $t\downarrow0$
  first at fixed labels. The coarse critical lower bound makes
  both terminals admissible with the same parameters once $t$ is
  small enough for the pair. The error is uniform in these labels,
  although this last temperature threshold may depend on them.
  Taking $N\to\infty$ proves the Cauchy assertion. Two independent
  laws for the local $q_n^\circ$ test cost at most twice this error.
* [Palm, lines 205–258](../proofs/palm.tex).
  Write $N_0$ for the fixed number of bins in that argument.
  Between $A=R_{i_1}$ and $D=R_{i_2-1}$ there is $D\ge A^{1+c_{N_0}}$.
  Take $l=A^{1+c_{N_0}/3}$ and $m=A^{1+2c_{N_0}/3}$,
  increasing $A$ first. Use local paths at $(A,l)$, exterior
  membership by paths to $m$ at distances $\ge D$, and mixing
  $(l,m/2)$ on the four independent stars. The outer cutoff is
  at most $\rho$. The near-terminal cost $C l^2/\chi$ tends to
  zero. The product test after dividing by the stated powers of
  $\overline B_R$ and capping both factors at $C_1$ is bounded
  by $C_1^2$. Take $R\to\infty$ with the bin number, moment
  order and cap fixed. Remove the cap by `eq:roughXs`, sum the
  finitely many sectors, then let $N_0\to\infty$.
* [Palm, lines 320–381](../proofs/palm.tex).
  Now $l=\lceil R_{i-1}^{200}\rceil$, $m=\lfloor r_i^{1/10}\rfloor$.
  The choice of $K_0$ gives $l\le\lfloor m/2\rfloor^{1/2}$ by the
  sliding bound, allowing rounding by increasing $K_0$. Take $D$
  in that proof larger still. Use $(l,m/2)$, $\delta=(\log(m/2))/2$
  up to rounding, and the same four stars, with tests bounded by
  one. Inner localisation costs at most $C l^{-1/10}$ using
  $R_{i-1}\le l^{1/100}$, $l\le R_*$. The exterior error is
  $C r_i^{-1}$ by (4). For both radii use
  $\log R_{i-1}\gtrsim D^{i-1}$, $\log r_i\gtrsim K_0D^{i-1}$.
  Hence the combined errors are $\le C_D D^{-2i}$ and remain
  summable after multiplication by $D^{(1+\lambda)i}$
  for fixed $0<\lambda<1$.
* [Local inverse, lines 402–430](../proofs/palm.tex).
  Use $(s^\delta,s)$, $\delta$ now the fixed exponent in $(0,1)$,
  $s\le\rho$. Centre at the common root and replace each terminal
  by a star, at cost $O_A((\log s)^{-A})$ in a test bounded by
  one. The argument includes a tilt only if $\|\lambda\|_2s$
  is bounded and $C_\lambda$ finite. Detect vertices up to
  $S=\min(s^{\delta/2},R_*)$ inside $s^\delta$, at cost
  $O(s^{-c(\delta)})$ including $C s^{2\delta}/\chi$. Multiplying
  these errors by $B_s^{1+\kappa}\lesssim (\log s)^{1+\kappa}$
  is harmless. The lower-tail argument, separate from localisation,
  is required for the negative moment.

### Charges and survival under deletion

* [Charges, lines 189–259](../proofs/charges.tex).
  A local reciprocal at $v$ is a test in $v+\Lambda_m$,
  $m=r^{1/100}$. Use $(m,r^{1/5})$ at $v$. The retained finite
  legs have length $d_v\ge r^{1/4}$ and
  $G(\text{leg})\ge j^{-M}\langle d_v\rangle^{-2}$.
  Thus $\log d_v\ge j/4$ gives admissibility with fixed parameters
  once $M$ is chosen. The local reciprocal and its $1+\kappa$
  power are bounded by one. One-visit switching produces the
  two full leg factors, divided by the original terminal divisor.
  In the two-pair case first use `eq:testremote` on the full graph.
  The direct error from the two variations costs at most
  $C j^C m^8 r^{-1/2}$ times a sum of the inverse-square kernels,
  since each pole is distant. This is bounded by
  $C j^C r^{-1/3}$ times that sum. Each such kernel on the
  retained range has squared sum $O(T)$, and the other visit has
  polynomial squared sum by `eq:treelegs`. Thus the errors can be
  integrated against that visit. For discarded small legs pay
  $j^{C-M}$ against the same envelopes **before** using a ratio on
  the leg. Choose $M$ after the desired accuracy and before any
  constants involving a retained denominator.
* [Sandwich, lines 268–315](../proofs/charges.tex).
  For $d\ll_*l\ll_*s\ll_*\rho_2$ and terminals beyond $s$ by
  a gap, take $l\ll_*l'\ll_*s$. In the upper bound localise
  the single $eY$ source component at $(l',s)$ on $D$.
  After the exposure localise the supplemented $0X$ pair at
  $(l,l')$. Both use the **same** graph within each pair,
  arbitrary reductions allowed. For a weighted terminal discard
  the inner $4s$ box at cost $O(s^2/\chi)$. For a deterministic
  terminal use the gradient ratio and the fixed full divisor.
  The second inequality uses (4) on a sourceless copy at $(d,l)$.
  Multipliers are the remaining full row bounds $O(1)$, including
  on induced complements. This gives additive errors, with no
  conditioning on disconnection.
* [Price (iii), lines 77–88](../proofs/comparison.tex).
  For each fixed $P$, drop changes beyond $r$ by (5) at
  $(r_{-4},r)$ on each contact current. Compare the remaining
  contact arms by (7) at $(r,r_6)$, with inner data only,
  deterministic terminals beyond $r_{20}$ or stars and no outer
  reductions. Full exterior mass at zero is exactly one.
  For the unweighted mean of $U_j$, localise the two arms defining
  $P$ at $(r,r_2)$ and use `eq:betterend` at $(r_2,r_6)$.
  The tests are bounded by one up to the factor $16\beta_c$
  for the integrated bond. A polynomial test of the whole $P$
  can stay in the first, pointwise, inequality. It cannot be
  carried through the second replacement by this argument.
* [Price (i) and (ii), lines 169–229](../proofs/comparison.tex).
  With $j'=j-70H$, set $r'=e^{j'}$, $a=r'e^{-2(j')^{1/100}}$,
  $d=r'e^{-4(j')^{1/100}}$. Retain $D_0$ up to $r'$.
  For `eq:Kapprox` the $0v$ current tests balls $a,m$ with
  $|v|\ge r_{-20}$. Additional changes stay beyond $r'$ at
  zero and beyond $m^2$ at $v$ after `eq:atv` or the strip
  exclusion. The two-ball upper bound uses $(r',r_{-30})$
  at zero and $(m,r^{1/5})$ at $v$. The $vX$ current uses an
  extra sourceless copy on its own graph. In (2) keep inner
  radius $a$, exchange exterior counts beyond $r_{-40}$ and
  change boundary by $vX$. All units in single components meeting
  that exterior witness (1) unless a source hits the inner ball,
  a nonroot single component crosses, or a terminal is too near.
  Both sources lie beyond $r_{-21}$ except for star mass
  $O(r_{-21}^2/\chi)$. For two fixed legs the full denominator
  $G(v,X)$ is at least $c j^{-M}\langle\max(|v|,|X|)\rangle^{-2}$
  on retained terms. Thus `eq:hitbox` divided by it costs at most
  $C j^{M}L(a)(a/\min(|v|,|X|))^2$. For $*$ use (3).
  Nonroot crossings cost (4) on a sourceless remainder. The
  unrestricted switch uses the whole $vX$ source current as an
  existence witness. On the new side drop only the remote
  reductions on the inner sourceless law, and all reductions
  on the local law at $v$ with cost (5) at $(m,m^2)$.
  Use $(m,r^{1/5})$ again for endpoint comparison. This is a
  joint upper bound on the two readouts, with error
  $\mathcal E\,G(0,v)G(v,h^X)$.
* [Second pair, lines 230–298](../proofs/comparison.tex).
  Conditional on $K$ the next graph is $D-K_{l_1}$. At $v$
  the additional changes beyond $D_0-S$ are distant by at least
  $\min(m^2,l_1^{9/10})$ up to a bounded margin. Use (5)
  at $(m,m^2/2)$, then (7) for the $ev$ law on $D_0-S$ at
  $(r',r_{-30})$. Use $(m,r^{1/5})$ at $v$ on the resulting full
  reversed arm. Apply the one-ball upper comparison directly on
  the $vY$ arm. This keeps $G_{D_0-S}(e,h^*)$ precisely, with
  **additive** error $\mathcal E\,G(e,v)G(v,h^Y)$ in `eq:Lapprox`.
  For `eq:eapprox` use monotonicity and (7) at $(r',r_{-30})$
  with the original contact terminal and no test. To convert the
  retained factor into `eq:survfactor` use (4) on the independent
  sourceless complement test between $d$ and $a$. No division by
  $G_{D_0-S}$ is available. The expectations are unnormalised
  masses throughout. After multiplying by the other visit,
  $\sum_v k_X(v)k_Y(v)\le j^C$ and the bond integration is
  bounded by $16\beta_c$.
* [Remote row, lines 300–334](../proofs/comparison.tex).
  For the two currents defining $P$ localise the dependence of
  $U_{j'}$ at $(r',r_{-60})$. The bracket in `eq:remoterow` is on
  $|v|\ge r_{-20}$. Replace membership by a path to radius
  $r_{-39}$ in the exterior there, so the whole test is outside
  $r_{-40}$. A spurious visit requires (4) on the complement
  across $(r_{-39},r_{-20})$. The boxes $v+\Lambda_m$ are also
  outside $r_{-40}$. Cap the bracket by $j^L$ before replacing
  it and restore true membership before removing the cap. Indeed,
  by the leaf estimate in `eq:Pmoms` and `eq:treelegs` its
  $k$-th moment is bounded by $C_k j^{C_1+C_2k}$ with fixed
  $C_1,C_2$ depending on the original parameters. Take $L>C_2+1$
  and then $k$ arbitrarily large. Apply `eq:bettercov` at
  $(r_{-60},r_{-40})$ with test bound $Cj^L$. The inner mean
  becomes $w'$ by the local endpoint comparison of (iii).
  Multiply that error by at most a polynomial. The subsequent local
  inverse gain uses the first item above.

### Matching temperatures, endpoints and the scale comparisons

* [Narrow window, lines 25–50](../proofs/narrow.tex).
  In `eq:criticalw` localise $P$ at $(r,r_2)$ and use (7)
  at $(r,r_6)$ on each contact current with its holes fixed.
  The terminal $y_j=\lfloor r_{10}\rfloor e$ has the coarse
  lower bound. There is no exterior reduction. Replace the two
  stars for $P$ at $(r_2,r_6)$. For `lem:tempTV` take $N=r_{10}$
  and $m=r_2$ for $P$ or $r_{-4}$ for the contact test.
  The denominator is $G^\circ(y_j)$ up to the relative
  $\mathcal E$ at the neighbouring root and the change from
  $G(y_j)$, using `eq:grad` and `eq:temperatureG`. Hold the holes
  and $u/\beta$ fixed, since the lemma varies the common strength.
  Integrate over $u/\beta\in[0,1]$ and change the prefactor
  $\beta$ by $O(t)$. All other factors are uniformly bounded.
  For $q_{r_{-4}}$ no holes occur. At criticality compare the fixed
  $y_j$ to points tending to infinity as in the critical-arm
  comparison above with $(r_{-4},r_6)$. The bubble comparison
  needs only the spin difference and $S_r^\circ\lesssim r^2$.
* [Common shift, lines 58–115](../proofs/endpoint.tex).
  The first upper comparison uses price (iii) at each marked $z$
  with all distances to $z$ at least $r_{20}$, log gaps and
  test bounds as there. It allows coincidences among the four
  terminals. The lower comparison sums the two actual endpoints
  first and then uses price (i),(ii) with one deterministic
  terminal in each pair, separated by at least $r_{30}$,
  $l_1=r_{-8}$, $s_1=r_{-4}$, $s_2=l_2=\infty$,
  and additional holes beyond $r$. There is no second finite
  cutoff beyond $r_{10}$. Errors are multiplied by
  $\sum_z G(a,z)G(b,z)\le B\lesssim T$ after integrating the
  two translated endpoint probabilities. Those probabilities
  have common translation $z$ and the test is of their difference.
  The geometric comparison alone gives the upper bound. Matching
  total mass to second order needs the lower price calculation.
* [Exterior detection, lines 118–246](../proofs/endpoint.tex).
  For $m,l,M,R$ at offsets $80,85,90,95$ or $110,115,120,125$
  use local paths at $(M,R)$ on each single arm, with both roots
  inside $m/2$ and common arbitrary reductions. Star endpoints
  inside $4R$ cost $O(R^2/\chi)$. A single crossing off its own
  source component is bounded by (4) across $(m,l)$ on an
  exposed remainder with added copy. The middle crossing is
  bounded by (4) on the original common graph at $(l,M)$.
  These bounds are simultaneous over paths. On local
  disconnection, every crossing from $m$ to $R$ is assigned
  a unique root in $\Lambda_R$ by its middle contact. Follow
  the contacting single path toward its root only to the first
  hit of radius $m$ to obtain a single arm there. On global
  connection, among successive excursions away from
  $\Lambda_{m-1}$ reaching $R$, the first initial and last
  final root differ, and consecutive end and start labels agree.
  One excursion changes label, witnessing $O$. For
  $(O\setminus O')\setminus O''$ the uniqueness instead follows
  from $(O')^c$ on components of $[m,R']$ labelled by single
  arms $m$ to $l$. The same excursion argument at $m',R'$
  produces $O''$ on the good event. This does not presume a
  unique crossing per colour.
* [Endpoint covariance, lines 248–287 and 290–401](../proofs/endpoint.tex).
  Move the roots in $O''$ by (7) on the full lattice at
  $(r_{51},r_{110}/2)$ and in $O$ at $(r_{51},r_{80}/2)$.
  For $\mathbb P_i(D_i\cap O'')$ separate at
  $(r_{95},r_{110}/2)$, giving a product bounded by
  $C p_i\eta^2$ plus $\mathcal E$. Here $\eta=H/T$ and
  $p_1\asymp q$, $p_2=1$. The replacement by $O'$ makes the
  second covariance local through $r_{125}$, so separate it
  from the endpoints at $(r_{125},r_{150})$. For $E_1$ and
  the exterior joint test of $O$ and the endpoints use
  $(r_{-4},r_{80}/2)$. For $E_2$ the inner event is certain.
  Recording the endpoint as in (7) works directly. Alternatively
  recover each endpoint from exterior parity when its radius
  exceeds the cutoff by at least two, with error
  $C(r_{150}+3)^2/\chi$. Bounded covariances cost a fixed
  multiple of these errors. The moment tests in `eq:m2first`
  and `eq:unifmom` use the same separations with bound
  $T^{204k}$ on the normalised $2k$-th power after truncation,
  and an exponential tail by `eq:sharpdecay` and
  $\sqrt{m_2}\gtrsim\sqrt\chi$. Dividing negligible errors by
  $q$ costs $O(T)$. This truncation cannot be used on the
  $q\eta^2$ term itself. For that term one needs the separate
  uniform normalised sixteenth moment and Hölder, yielding
  $(q\eta^2)^{7/8}\lesssim qT^{-3/2}$.
* [Ordered half, lines 32–84](../proofs/rates.tex).
  After re-rooting at $z$, the pointwise price (iii) comparison
  is multiplied by $\mathbf1_{\{-z\in P\}}G(a,z)$, so its
  summed error costs at most $2\mathcal E\sum_zG(z)G(a,z)$.
  Localise $U_j$ inside $r_2$ and use $(r_2,r_{20})$ for the
  main range starting at $r_{90}$, or $(r_2,r_{10})$ for
  the retained omitted range starting at $r_{20}$. Use paths
  to $r_{21}$ or $r_{11}$ respectively and (4) on the remaining
  gap to the marks. Cap as in `eq:remoterow`. This only
  separates the earlier test from a visit sum. Equality of
  the two ordered leading costs also needs the matching total.
* [Two losses and mean half, lines 110–222 and 266–285](../proofs/rates.tex).
  For `eq:invM` use the local comparison $(r^{1/100},r^{1/5})$
  of the charges item on the full graph with minimum pole
  distance $r$. For the additional diagrams in `eq:Mconn`
  keep leg distance $r^{1/4}$ and the same small-leg rule.
  Each diagram has total absolute weight at most $B^2$
  before inverse gain by two Cauchy–Schwarz bounds. In `eq:meanhalf`
  the reductions $W$ are outside $\Lambda_{r_{70}}$.
  Excluding the strip of thickness $r_{70}^{9/10}$ separates
  the tested box at $v$ of radius $r^{1/100}$ from all changes,
  so (5) applies with outer radius $r^{2/100}$. The same
  endpoint comparison applies to the reversed $va$ arm, and
  the other is already a star. The integrated mark weights
  away from the two pole balls are $O(H)$.
* [Flow, lines 22–135](../proofs/flow.tex).
  For `eq:extshift` detect at the first four offsets above,
  $W$ fixed. Use the second sandwich inequality at
  $(r_{95},r_{100})$ for the two roots at offsets $50$.
  For the reciprocal at a retained hit, use (5) at
  $(r^{1/100},r^{2/100}/2)$ and the endpoint comparison at
  $(r^{1/100},r^{1/5})$. When $|v|\ge r_{20}$ discard
  $P$ meeting $v+\Lambda_{r^{2/100}}$ at cost
  $C r^{8/100} r_{20}^{-2}$ times the two full marks.
  At smaller radii $W$ is already far away. The retained weight
  sum is $O(H)$ and its gain $C/B$. For `eq:qshort` and the
  lower bound in `eq:gest` use price (i) at
  $l_1=r_{-8},s_1=r_{-4},s_2=r_{95},l_2=r_{100}$, with stars
  only. The two retained earlier factors are $q_d$ and $w'$,
  respectively. For `eq:thermalstep` use (7) at
  $(r_{-4},r_{80}/2)$, shifting the exterior roots to
  $\pm\lfloor r_{50}\rfloor e_2$ whose log gap is $30H+O(1)$.
  For the upper bound in `eq:gest` drop changes between $r$
  and $r_{70}$ by (5) twice, with tests inside $r_{-4}$ and
  outside $r_{80}/2$. For its lower bound add the same changes
  by price (ii), keeping $w'$ and using weight sum $O(H)$.
  For fixed $P$ apply (7) to both contact arms in $D'$ with
  $(r,r_{70})$ and displaced roots at offset $50$, a log gap
  $20H+O(1)$. Neither factor is separately renormalised.
  Finally localise $U_j$ inside $r_2$ and read $W$ by paths
  reaching $r_{61}$ outside $r_{60}$ with (4) up to $r_{70}$.
  Separate at $(r_2,r_{60})$ under the two stars generating
  $P$. All these tests are bounded by one or $16\beta_c$,
  and the later multipliers $B$, $b_j$, $1/q(j)$ are $O(j)$.
  The fixed number of shifts to $j-70H$ changes constants in
  the window, without changing $j\asymp T$.

### Tilted terminals and the optional faster estimate

These are separate checks of the reach of the comparison, outside
the proof through `thm:main`.

* [Tilted disconnection, lines 47–117](../proofs/mass.tex).
  Use $T/2=j+400H$, $\|\lambda\|_2\sqrt\chi\le C_2$,
  $C_\lambda<\infty$. For each cutoff through $r_{150}$,
  $\|\lambda\|_2 r_{150}\lesssim C_2e^{-250H}$ from
  $\chi\ge(8t)^{-1}$. For a tilt centred at $a$ the full
  row at $u$ is $e^{\lambda\cdot(u-a)}$, bounded throughout
  the detection collars. The near endpoint costs $C R^2/\chi$
  since $C_\lambda\ge\chi$. At a common mark $z$ the two
  exponentials multiply to $e^{\lambda\cdot(b-a)}=O(1)$.
  Only **after** this cancellation replace the centred tilted
  arms at $z$ by stars using $(r^{1/100},r^{1/5})$ in the
  reciprocal test. The two deterministic arms satisfy the
  retained-leg criterion as above. The summed comparison error
  is $O(B)\mathcal E$. Move the two roots in $O$ at
  $(r_{51},r_{80}/2)$. Compare inner disconnection at either
  $r_{-4}$ or $r_{95}$ with stars at outer radius $r_{150}$,
  then separate $A_s$ from $O$ at $(r_{-4},r_{80}/2)$.
  Products of probabilities cost bounded factors, division
  by $q$ costs at most $CT$. None of these errors uses an
  upper bound for $C_\lambda/\chi$.
* [Transmission appendix, lines 51–226](../supplements/transmission.tex).
  For fixed $J$, $\ell=\log J$, log intervals inside
  $[J/2,J]$ of length $d$, the preceding band proof needs
  $K\ge C\log J$ to pay the log width of the bands and all
  polynomial costs. Applying the exterior root argument once
  only decreases $K$ by a fixed factor. Thus at
  $d=D_0\ell^4$ it gives $J^{-B_0}$ for any fixed requested
  $B_0$ and sufficiently large fixed $D_0$. At a midpoint
  radius $R$ take $u=Re^{-h},v=Re^h$, $C_3\ell\le h\le d/4$.
  For the single insertion, a prefix up to radius $R$ has
  $\ge R^2/L(R)$ distinct sites in $[R/4,R/2]\subset(R/J,R]$
  with the error estimated in section 2. Thus $V\ge J^{-10}$
  on that event for large $J$, since $s\le C R^2$. The
  near-terminal, missed and spurious costs are bounded by
  $C J^{C'}e^{-ch}$ by the same collar estimates as for (8).
  For $\Psi=(U\vee J^{-10})^{-1}$ use
  $|\Psi(U)-\Psi(V)|^2\le J^{30}|U-V|$ where $U\le V$,
  and Cauchy–Schwarz with $\mathcal W[V^2]\lesssim1$.
  The middle total is preserved by (2), the two tests for
  (6) are inside $v$ and outside $u$, and the additional
  factor is $\le J^{10}$. In
  [AnnulusTransfer.quadratic_error](../formal/Transfer.lean)
  the four hypotheses `h11,h10,h01,h00` come by applying
  `eq:onepair` at the four choices of original and reference
  data, projecting away reference sides and tensoring by the
  indicated subprobabilities. The middle test depends only
  on the finitely many support bits. The discrepancy norms
  are projections of those on the intervals $[a,u]$ and
  $[v,b]$ with the same full divisors. For arbitrary joint
  tests use finite partitions of the two count spaces first.
  The algebra of finite unions of rectangles is dense in
  measure for the finite sum of the measures in the four
  comparisons by a monotone class, so bounded simple
  approximations give the same bound. The recursion for the
  error is $E(d)\le J^{10} E(d/2-h)^2+C J^{C'}e^{-ch}$.
  With $B_0=A+12$, $h_k=D_1 2^k\ell$ and
  $d_{k+1}=2d_k+2h_k$, choose $D_1$ large enough that the
  second term is $\le J^{-14-A2^{k+1}}$. This supplies
  `dyadic_decay` with $q=J,r=J^{-A}$ up to $d_k\le J/2$.
  For its all-index formulation one can extend the error
  sequence by zero after the last such index. Then
  $d_k=2^k(D_0\ell^4+D_1 k\ell)$, $k=O(\ell)$,
  and the stated $\exp(-cd/\ell^3)$ follows by monotonicity.
  This acceleration is unnecessary for (7).

## 7. Finite connection to the Lean sources

The following are statement correspondences. Compilation and axiom
records are in the separate formal inventory. Let the vertices and
the bond labels be finite, with two distinct endpoints per bond.
Use the original nonnegative strengths. For deleted bonds set the
strength to zero. For a deleted named terminal discard the whole
term before taking its boundary, including when the two labels coincide.

| Lean object under IsingCurrent | Instantiation in the argument | Further obligation |
|---|---|---|
| [weighted_switch](../formal/WeightedSwitch.lean) | Take the two coupling lists and source sets in the paper's raw formula. For fixed complementary counts put those bonds in $I$, preserve the total and read the first count there. Their difference determines the other count. The set of totals must be contained in $\mathcal T_\Delta$. | A particular event must imply existence of a toggle independently of the colouring. The changed partition factors are external to this raw identity. |
| [fixed_edge_switch](../formal/WeightedSwitch.lean) | In (4), $I$ is the complement of the induced annulus and $O=\varnothing$. The total event requires the marked annular connection. A path supplies the toggle. Start with two sourceless currents and take $D=zw$. | The displayed decay in (4) requires the two spatial estimates and the deficient-window count. |
| [weighted_switch_error](../formal/WeightedSwitch.lean) | Two copies of the same graph, ordinary existence on the whole event, and one bounded test reading its two protected regions. The mass on the right is the switched source mass of failure. | Integrating this mass over allowed labels must retain the short-arm factor. |
| [tested_insertion](../formal/Insertion.lean) | Use $a=p,x=y,u=z$, $L=\Lambda_m$, $R=\Lambda_{b_i}^c$ and edge sets with both ends in the respective regions. This meets the one-end hypotheses. The event in (8) is a visit. When $y$ is exterior a long source hit is a crossing of its own colour. All other single crossings are counted in the last row of the error table. | This is the raw single-mark comparison. The cap, separate supplements, uniform spatial costs and weighted terminal sum in (8) are extra. |
| [partition_defect and partition_bounds](../formal/Partition.lean) | For (5), take the sets of all endpoints of $I,O$ as $L,R$ and erase the indicated couplings. They are disjoint as bond sets. $P$ is the event of a tested zero-boundary toggle. | The abstract bound by a crossing still needs (4) on unequal graphs. Partial strengths can be split into parallel bonds in the written proof. |

## 8. Reproducible finite check and limits of the conclusion

From the checkout root run

```sh
python3 Ising4D/checks/annulus_switch.py
```

The [script](../checks/annulus_switch.py) uses only the standard
library and rejects disabled assertions. The run here used Python
3.12.14 and exited 0. It checked 279,936 count splits against the
factorial multiplicities on the seven-bond ladder with individual
totals 0, 1 or 2. Across 10,632 compatible triples at admissible
totals it checked the deterministic toggle, the parity criterion
and the joint histograms. In 3,642 exceptional cases the joint
supports were disjoint. The displayed ladder case was one such
test. These are counts of instances, without probabilistic weighting.

A second calculation summed **all multiplicities** exactly using
the three edge classes zero, positive even and odd. For
$e^{J_f}=a/20$ their weights after multiplying by $40a$ are
$40a,(a-20)^2,a^2-400$. It included 96 source triples, of which
47 had positive visit mass and 36 had repeated labels, 16 unequal
graph switches with the off-annulus classes fixed, 1,024 neutral
comparisons, eight exact partition defect identities (six with strict
crossing bounds), eight partition and partial reduction comparisons,
and four joint sourceless variation bounds. The test graphs
include a fully deleted graph to check zero-mass conventions.
The classes see support and parity. They cannot distinguish two
different positive even counts on the same bond. The first test
does distinguish multiplicities within its cutoff.

The finite identities, comparisons in this note, and numerical
checks do not establish the moment law, price inequalities, spatial
amplitude or the coefficient in the thermal flow. In particular,
the domain used for a subsequent arm and the order of integration
of an earlier survival factor remain part of those separate proofs.
A failure of (7) for joint tests would break the Palm iteration,
two-ball comparison, endpoint covariance and scale recursions.
A failure of (5) or (4) on unequal domains would also remove the
uniform estimate needed in the finite temperature collar.
