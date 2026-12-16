# A second route to transmission and tests of the four-colour bound

This is a mathematical audit for the private project, using the conventions
of [the first geometry audit](audit-geometry.md). It gives a new proof
for review of the radial contraction in [mixing](../proofs/mixing.tex)
assuming the spin and finite-current inputs listed below. It also checks
the counting and thermodynamic limits in [the four-colour
argument](../proofs/replica.tex). Neither argument certifies the rest of
the manuscript.

## 1. An exact comparison with arbitrary sources

Here is a strengthening of `eq:sgdom` that separates two kinds of loss.
Write $I$ for the observed bonds and $O$ for the disjoint bonds being
deleted. Work first on a finite graph $D$ as in
[`lem:testedtoggle`](../proofs/toggle.tex). For any source set $A$
let $\mu$ and $\mu'$ be the projected single-current measures on $I$
under $\mathcal W_D^A$ and $\mathcal W_{D-O}^A$. Write
$$
 r=\frac{Z_{D-O}Z_{D-I}}{Z_D Z_{D-I-O}},
 \qquad \mathcal T=\mathcal T_\varnothing(I,O).
$$
For every bounded test $H(n_I)$,
$$
 r\,\mu'(H)=\mathcal W_{D,D-I-O}^{A,\varnothing}
                      [\mathbf 1_{\mathcal T} H(n_I)]. \tag{1}
$$
Apply `eq:rawtoggle` to the two graphs on the right with zero change of
boundary. On the exchanged graphs $D-O,D-I$ all positive-weight
allocations admit the toggle, witnessed by the second current, even
when the first current carries sources. Its existence is a condition on
the total. The raw sum over the exchanged second current gives $Z_{D-I}$,
which proves (1).

Thus $\mu-r\mu'$ is exactly the projection of the omitted measure.
In particular
$$
 r\mu'\le\mu,\qquad
 \|\mu-\mu'\|\le \mu(1)-\mu'(1)+2(1-r)\mu'(1). \tag{2}
$$
For the second inequality use the variation of $\mu-r\mu'$ and
$(1-r)\mu'$, both positive since $r\le1$ by (1) for $A=\varnothing$.
This needs no lower bound on $r$ or either source mass. It even implies
the unnormalised comparison in `eq:sgdom` on graphs with zero source
correlation. A partial reduction off $I$ can be represented by
deleting the decrement in a pair of parallel bonds. Indeed for
every total $n$,
$$
 \sum_{j=0}^n\frac{a^j b^{n-j}}{j!(n-j)!}
   =\frac{(a+b)^n}{n!}.
$$
This proves the equality of projected weights including normalisers.
The crossing bounds below use the ordinary nearest-neighbour graph
after summing these parallel counts. There is no degree-dependent
constant arising from an artificial splitting. For a removed designated
source site apply (1) on graphs with the site merely isolated, then
impose the additional convention of zero mass for the removed terminal
when needed. Domination survives that extra restriction. Equality in
(1) concerns bond deletion, so for a repeated deleted endpoint one must
apply any site mask consistently on both sides.

### Relation of the finite comparisons to Lean

[Domination.lean](../formal/Domination.lean) takes a finite bond type
and an arbitrary vertex type with equality. `Observes I F` means that
all counts on $I$ determine $F$. `observedRaw` integrates $F$ in the
raw source sum. `observe` divides that sum by the sourceless $Z$.
`summable_observedRaw` justifies every bounded test. The bare algebra
of `tsum` on unrestricted functions should not be read as asserting
integrability of an unbounded test.

* `sgdom_deletion_exact` proves (1), and `sgdom_tv` gives (2) for
  every signed test bounded by one, allowing arbitrary partial
  reductions.
* For the partial case write $J=K+L$ with $L\ge0$ vanishing on $I$.
  `weight_convolution` is the product of the one-edge binomial
  identities. `observedRaw_convolution` sums first over the decrement
  current $m$ and shifts the retained source to $A+\partial m$.
  The tested identity `observedRaw_switch` on $K,K-I$ switches
  $B=\partial m$ from the second colour by using that entire current
  as a witness. Positivity after discarding the restriction gives
  $R_K^A(F) Z_{K-I}^B\le R_K^{A+B}(F) Z_{K-I}$ for $F\ge0$, where
  $R$ denotes the raw test sum. Multiply by $w_L(m)$ and sum,
  obtaining `sgdom_raw`. Dividing by $Z_J Z_{K-I}$ gives `sgdom`,
  with ratio $r=Z_K Z_{J-I}/(Z_J Z_{K-I})$. The empty observed set
  gives `correlation_mono_strengths`.
* `partition_ratio_crossing` bounds $1-r$ for a partial reduction
  on $O$ by the sourceless crossing under $J,J-I-O$. The ratios
  telescope through $K$, and the additional ratio for full deletion
  on $O$ is at most one. `sgdom_tv_crossing` combines this with (2).

[Terminal.lean](../formal/Terminal.lean) multiplies each endpoint
term by $h_y\mathbf 1_{\{p,y\notin S\}}$, where the removed set $S$
is separate from the supplied coupling list. Use `eraseSites G S J`
to implement the induced complement. `terminalRow_remaining` then
identifies the sum with the usual deleted row, even for $p=y$.
Only $p$ and the endpoints of the finite bond set can carry a
nonzero term, proved via `mass_of_not_terminalSites`. The
`terminalObserve_hasSum` and `terminalRow_hasSum` statements sum over
the entire vertex type. The point and scaled rules use externally
supplied denominators. `terminal_tv_crossing` includes a test $F(y,n)$
that may depend on the realised terminal and allows the removed set
to grow on the smaller graph. This is a finite-volume result.

[GapInsertion.lean](../formal/GapInsertion.lean) combines the finite
tested switch with **both** changes of outgoing graph. In `gap_insert_band`
write $D$ for both reductions, $J$ for inner only and $L$ for outer only.
The hypotheses require $0\le D\le J,L$, with $D=J$ on $I\cup U$ and
$D=L$ on $O\cup U$. Each realized test
$F(z,y,N,n,m)$ is determined by the mark, terminal, middle sum on $U$,
first counts on $I$ and second counts on $O$. In the input both
restrictions use the first current. In the output they read different
currents. The removed sets are $S\cup T$ for $D$, $S$ for $J$ and $T$
for $L$. Every mark must be outside $S\cup T$. The full endpoint
rule $h$ is held fixed. Let $c_z$ be the product of the short mass
and the weighted long row on the two outgoing graphs, $d_z$ the
same product on $D,D$, and $b_z$ the switched exceptional mass
`InsertionBad` under $D,D$ after summing $h$ with its input mask.
Set $r_1=r(J,D,I\cup U)$ and $r_2=r(L,D,O\cup U)$. For any nonnegative
weights $w_z$ on a finite band, the theorem bounds the absolute error
by
$$
 M\sum_z w_z\big[2b_z+(c_z-d_z)+2(1-r_1r_2)d_z\big],
                  \qquad |F|\le M .
$$
The proof of `pair_sgdom` integrates the joint test first against
one source measure, then the other. This gives domination with the
product ratio even when both observations use the middle bonds.
Applying it to $M\pm F$ gives `pair_sgdom_tv`. Any extra endpoint
weight in the outgoing law is paid by $c_z-d_z$, via
`weighted_tv_bound`. Finally `insertionPenalty_le` bounds the
last multiplier by twice the sum of the two sourceless crossing
probabilities for the full deletions. The observations on the two
arms may overlap. This proves the finite raw step used in (8) below.
The geometric decay, localisation and contraction are separate
analytical obligations.

## 2. Stress test of the radial contraction

### What is different in this proof

A long current crossing an annulus can be sampled at a visit. The
difficulty is that this operation weights its law by the number of
visits. We average over many disjoint bands of the **same supplemented
pair**. Ordered products with every band used once have mean close to
one. The second moment of the average already gives a weak comparison
of the two ends. To amplify this comparison, expand a product of
squared fluctuations in well-separated blocks. Only terms with some
repeated bands need the weaker comparison, and their fraction is
small. This improves the exponent in a polynomial bound by a fixed
amount per iteration.

This argument uses neither the residual identity `eq:residual` nor
any growing-order bound on the number of chains. The last step adapts
the alternating sum from [`eq:mixedrec`](../supplements/transmission.tex)
with the starting estimate proved here. There is no use of the result
`thm:gap` or the stronger `thm:fastmix` as an input.

### Assumptions and quantity to be estimated

Assume the full-lattice spin estimates `eq:mms`, `eq:grad`,
`eq:coarselow`, `eq:slidU`, `eq:temperatureG`, $\chi\ge(8t)^{-1}$
and the sharp length bounds in `eq:bcompare`. Use the finite switching
identities, `eq:hole` before its union bound, `lem:peel`, `eq:one`,
`eq:two` and `eq:manyvisit` only at specified **fixed** orders.
Use `lem:hitexit`, `lem:neutral`, the first-hit prefix argument in
`cor:detnear` and `lem:partgap`, as reconstructed in
[the first audit](audit-geometry.md). The constants in `eq:manyvisit`
may depend arbitrarily on the order. All limits use the fixed-source
free-box procedure in `sec:currents`. In particular we need no prior
estimate of a probability conditioned on survival.

Fix $J=\log N$ sufficiently large, $N\le\rho_2$, and all intervals
$[a,b]\subset[e^{J/2},e^J]$ of log length $d'=\log(b/a)$. Let
$I$ denote the inner data, root $p\in\Lambda_a$ and arbitrary reductions
incident to $\Lambda_a$, and $O$ the outer data, terminal rule and
arbitrary reductions incident to the exterior of $\Lambda_b$. Both
regions allow a one-step margin. Write $D_-,D_+,D$ for inner, outer
and both reductions as in `thm:gap`. The graph and rule are fixed
before sampling. Put
$$
 M(I,O)=\left.\mathcal W_D^{p h^Y}\right|_{\mathcal I_a,\mathcal O_b},
 \qquad A_I=M(I,O_0)_{\rm in},\qquad B_O=M(I_0,O)_{\rm out},
$$
where $I_0$ has root zero without reductions, and $O_0$ has terminal
$*$ without reductions. One may include the terminal label in the
outer data. The bonds in $\mathcal I_a$ have both ends inside,
those in $\mathcal O_b$ both ends outside. The norm is the supremum
against measurable real tests bounded by one, allowing joint tests.
Set
$$
 E_J(d)=\sup_{d'\ge d}\|M(I,O)-A_I\otimes B_O\|. \tag{3}
$$
The supremum uses the same bounds on the terminal parameters
throughout. With $\langle y\rangle=1+|y|$, the three choices are

* $h^y(x)=\mathbf 1_{x=y}/G(y)$ for $|y|\ge b$ and
  $G(y)\ge c_0\langle y\rangle^{-2}\log(2+|y|)^{-C_0}$,
* $h^*(x)=1/\chi$,
* $h^\lambda(x)=e^{\lambda\cdot x}/C_\lambda$,
  $\|\lambda\|_2 b\le C_0$,
  $C_\lambda=\sum_x G(x)e^{\lambda\cdot x}<\infty$.

Choose $c_0$ small and $C_0\ge1$ large enough once that the point
class includes every site of radius in $[e^{J/2},e^J]$. The lower
bound follows from `eq:coarselow` and `eq:temperatureG`. The full
normalisers are always centred at zero. In particular $A_I(1),B_O(1)
\le1$ and $M(I_0,O_0)(1)=1$. With $\eta\in(0,1]$ fixed the goal is
$$
 E_J(d)\le C\exp(-c d^{1/4}),\qquad d\ge c_*J^\eta
                 \quad(0<c_*<\infty\ \text{fixed}). \tag{4}
$$
For a smaller inner radius enlarge it to $e^{J/2}$ and project back.
The original gap parameter is precisely the resulting log length.

### A single band and explicit leakage controls

We record estimates used repeatedly. Throughout, a log separation $h$
is at least a sufficiently large constant times $\log J$. Errors of the
form
$$
 \epsilon(h)=C J^{C'}e^{-c h} \tag{5}
$$
allow the constants to change a **fixed** number of times. For the
polynomial part of the proof all these gaps exceed a positive power
of $J$ times a constant. We will then absorb (5) at any prescribed
fixed polynomial accuracy.

Take a band $D_R=\{R/J<|z|\le R\}$ between radii $\alpha,\omega$,
where
$$
 a\ll\alpha,\quad \log(R/(J\alpha))\ge h,\quad
 \log(\omega/R)\ge h,\quad \omega\ll b .
$$
In its applications $\alpha/a,b/\omega\ge e^h$. Round down radii in
vertex sets. Write $s_R=\sum_{D_R}G(z)$ and $\mu_R(z)=G(z)/s_R$.
The spin estimates give
$$
 c R^2/J\le s_R\le C R^2,\qquad S_{4R}\le C s_R .
$$
Indeed $S_{R/J}\le C R^2/J^2$, $S_R\ge c R^2/J$ and
$S_{4R}\le C S_R$ by `eq:slidU`. For $z\in D_R$ we have
$G(p,z)/G(z)=1+\epsilon(h)$. Also $f_Y(w)=G(w,h^Y)=1+\epsilon(h)$
for $|w|\le 2\omega$ by `eq:grad` in the point case and by the
respective identities $f_*(w)=1$ and $f_\lambda(w)=e^{\lambda\cdot w}$
otherwise. For a point site arbitrarily far away use
$\sup_{u\ge b}\log(2+u)^{C_0}/u\le C J^{C_0}/b$. The $\lambda$
identity uses a shift of the summation variable in the finite row sum.
Evenness of $G$ implies $C_\lambda\ge\chi$. Hence at $|w|\le2\omega$
the total row contribution from $|y|\le4\omega$ is bounded by
$C\omega^2/\chi=\epsilon(h)$ in either non-point case. These estimates
use $\omega/b\le e^{-h}$ and $b^2/\chi\le C$. For a later band
terminal replace $b$ by its distance and use its own point normaliser.

For a single pair with sources $p h^Y,\varnothing$ define $V_R$ to
be the number of sites of $D_R$ in the sum component of $p$, divided
by $s_R$. Let $U_R^0$ count instead sites connected to radius $\alpha$
within the annulus $[\alpha,\omega]$ in the sum, with the same divisor.
Uniformly in both reductions,
$$
 \mathcal W_D[V_R^q]\le C_q,\qquad
 \mathcal W_D[(V_R-U_R^0)_+]\le\epsilon(h),\qquad
 \mathcal W_D[\text{some spurious local visit}]\le\epsilon(h).
 \tag{6}
$$
The notation $\mathcal W_D$ here and below includes the supplement.
For each fixed $q$ use the chain bound `eq:manyvisit`, dominate by
full correlations and sum from the far end of the chain. The last
row is at most a constant, and each spatial sum costs $S_{4R}$ at
most. For $q=2$ only `eq:two` is required. To bound a missing visit,
switch at $z$. The single $pz$ component must reach beyond $\omega$.
Its unnormalised mass is at most $C\omega^{-2}L(\omega)$, where
$L(r)=\log(2+r)^8$. The other arm costs at most $f_Y(z)$. Thus the
cost after summation and division by $s_R$ is at most
$C J^9(R/\omega)^2$. For a spurious visit expose the full component
of $p$ first. Both remaining currents are sourceless on its complement.
Apply `lem:neutral` from inner scale $\alpha/2$ to outer scale $R/J$,
adjusting endpoints by bounded factors. The bound is
$C J^{16}(J\alpha/R)^2$ times a bounded total mass. No union over
the individual sites of a spurious component is taken.

For a polynomial cutoff $H\ge1$ write $U_R=\min(U_R^0,H)$. From (6)
$$
 \mathcal W_D[|V_R-U_R|]\le C_q H^{1-q}+(1+H)\epsilon(h),
 \qquad
 \mathcal W_D[U_R^r]\le C_r+H^r\epsilon(h) \quad(r\le q). \tag{7}
$$
Indeed on the absence of a spurious mark $U_R^0\le V_R$, and in
general $(V_R-U_R)_+\le(V_R-U_R^0)_++(V_R-H)_+$.
Only the positive excess of the local count needs the cap on a
spurious configuration.

### Reading the two ends through a middle test

Use $u,v$ with log gaps at least $h$ to $a,b$ respectively, and
require all selected bands to satisfy $u<\alpha<\omega<v$,
$\log((R/J)/u)\ge h$, $\log(v/R)\ge h$. Let $\mathcal M$ be the
middle bonds $\mathcal O_u\cap\mathcal I_v$. For finitely many
bands use $\langle\cdot\rangle_R$ for the uniform average and put
$V=\langle V_R\rangle_R$. Let $\Psi$ be any bounded test of the
**sum** on $\mathcal M$ and let $H_\Psi$ bound its absolute value.
For each $z$ define
$$
 L_z(I)=\left.\mathcal W_{D_-}^{pz}/G(z)\right|_{\mathcal I_a,\mathcal M},
 \qquad
 R_z(O)=\left.\mathcal W_{D_+}^{z h^Y}\right|_{\mathcal M,\mathcal O_b}.
$$
Let $[L,R]_\Psi$ mean the signed measure on the end variables formed
by integrating their product against $\Psi$ of the two middle
configurations added bondwise. All $L_z,R_z$ have uniformly bounded
mass. With $\mathcal W_D[V\Psi\,\cdot]$ projected on the two end
restrictions of the **first** current and optionally its terminal,
$$
 \left\|\mathcal W_D[V\Psi\,\cdot]-
      \left\langle \sum_{z\in D_R}\mu_R(z)
             [L_z(I),R_z(O)]_\Psi\right\rangle_R\right\|
 \le H_\Psi\,\epsilon(h). \tag{8}
$$

Here are the domain and test details of (8).

1. At prescribed $z,y$ apply `eq:togglebad` with $I=\mathcal I_a$,
   $O=\mathcal O_v$, boundary change $zy$ and the visit in the sum.
   This preserves the entire middle sum, keeps the inner red counts
   and transfers the outer red counts to blue. The factor $\Psi$
   can multiply an arbitrary joint test of the ends.
2. Bound the exceptional totals on the $pz,zy$ side. Exclude
   $|y|\le4v$ at cost $C v^2/\chi$ for non-point weights by the row
   estimate. Exclude an exit of the single short component through
   $v$ at cost $C v^{-2}L(v)$ times the bounded long row. Exclude a
   hit of $\Lambda_a$ by the single long component at cost
   $C a^2 L(a)|z|^{-2}$ times $G(p,z)$, using `eq:hitbox` with
   $G(w,h^Y)\le C$ for $|w|\le 2a$ on its far leg. Non-source
   components spanning the gap have mass at most
   $C J^{16}(a/v)^2 G(p,z)$ times the bounded long row. For this last
   bound expose the single source component in the relevant colour
   and add a sourceless copy on its complement before applying
   `lem:neutral`. The two colours may be treated by a union bound.
   Otherwise the union of units in single-colour components meeting
   the exterior of $v$ witnesses a feasible toggle. Existence permits
   the same deterministic toggle on the entire labelled total.
   Each cost after summing with $1/s_R$ is bounded by (5), since
   $\sum_{D_R}G(p,z)/s_R\le C$ and
   $|D_R|/(s_R v^2)\le C J(R/v)^2$.
3. The short factor first has graph $D$. Drop outer reductions for
   all its data in $\mathcal I_v$. By `lem:partgap` and (2) the
   partition loss is $C J^{16}(v/b)^2 G(p,z)$. The full source-mass
   change is at most $C L(b)/b^2$ by `eq:hole` and `eq:exitbox`
   through $b/2$. In the long factor drop inner reductions on the
   test $\mathcal O_u$, with partition loss $C J^{16}(a/u)^2$
   times a bounded row and a source-mass change bounded by the
   hit estimate at $2a+2$ plus the near endpoint bound. These
   comparisons are made before testing with $\Psi$. They also
   apply termwise in $y$, with the nonnegative weights summed last.
   Thus a retained terminal label is harmless.
4. A pointwise product error has norm at most the first error
   times the second mass plus the second error times the first
   replacement mass. The weights above make this summable with
   divisor $s_R$. No factor counts the number of reduced bonds or
   divides by a reduced correlation.

If a nonnegative test $F$ reads only the sum on $\mathcal M$,
then changing both graphs to full gives
$$
 \mathcal W_D[F]\le(1+\epsilon(h))\mathcal W_{\rm full}[F]. \tag{9}
$$
Indeed use (1) and `lem:partgap` on each side successively for each
current. In the long current sum termwise over the realised terminal.
For a finite set of projected bonds (1) holds first in finite volume.
The uniform estimates pass to cylinder sets by the free-box limits.
Extension to the product sigma field follows by a monotone class for
finite measures. The same argument by bounded cylinder approximation
in $L^1$ of the sum of the compared measures passes variation bounds
to infinite outer data. Unbounded nonnegative tests in (9) follow
by truncation. For the $\lambda$ row use the full summable majorant
$G(p,y)e^{\lambda\cdot y}/C_\lambda$ at the fixed temperature.

### Products with distinct indices

For the next steps take $d\ge J^{\eta/4}$ and $d'\ge d$. Constants
may depend on $\eta$. Put $u=a e^{d'/4}$, $v=b e^{-d'/4}$.
Use $m$ fixed blocks inside
$[\log a+3d'/8,\log a+5d'/8]$. Divide this region into $2m$
equal pieces and take the first, third, and so on. Each selected
piece has log length $d'/(8m)$ with the same length of empty
space between pieces. In each selected piece divide into
$k=\lfloor\sqrt{d'}\rfloor$ equal cells, choose $\log R$
at each cell centre and $\log\alpha,\log\omega$ at its quarter
and three-quarter points. With $h=d'/(128mk)$, all the needed
log separations hold for large $J$, including the width $\log J$
of each band. Taking $d$ to be any fixed multiple of $J^{\eta/4}$
works as well. In particular $J^A\epsilon(h)$ is smaller than
every inverse power of $J$ for each fixed $A$.

Use $H=J$ in (7). Given a fixed accuracy exponent $B$ and
fixed $m,s$ with $s>1$ integral, take, for example, moment order
$q\ge 2ms+2m+B+3$ in (6). In the **full** supplemented mass, for
every ordered collection $i_1<\dots<i_r$ of distinct cells,
$0\le r\le2m$, we have
$$
 \mathcal W_{\rm full}\left[\prod_{j=1}^r U_{i_j}\right]
                     =1+O(J^{-B}). \tag{10}
$$
Here $U_i=U_{R_i}$. This holds also if the terminal is in any
later cell with point normalisation at zero. For $r=0$ this is
the row estimate $f_Y(p)$. For the induction write $F$ for the
product of the first $r-1$ markers and replace the last by $V_{i_r}$
at cost at most $J^{r-1}$ times (7). Switch at the last visit.
There are no protected end tests in this step. Every earlier $U_i$
reads the **same sum**, so all survive the ordinary switch. On the
$pz,z h^Y$ side the long arm can be replaced on the earlier cells
by an independent sourceless current times $f_Y(z)$, with error
at most $C J^{r-1}\epsilon(h)$ before summing the short factor.
To see this, take $w$ to be the outer radius of the last earlier
cell. In the long arm exclude a source hit of $\Lambda_w$ by the
weighted hit estimate and near endpoints by the row estimate.
On absence of a hit, `lem:peel` dominates the projected law by
the sourceless law times the source mass. Since the lost mass is
bounded by the hit cost, the variation error is at most twice this
cost. This works on all nonnegative terminal sums and there is no
division by $G(z,y)$.

The remaining expression is the $\mu_{i_r}$-average of the
earlier product in the full supplemented mass from $p$ to terminal
$h^z$, times $f_Y(z)=1+\epsilon(h)$. This proves (10).
The same relations hold under the full probability obtained by
dividing by $f_Y(p)=1+\epsilon(h)$. In particular two different
bands have covariance $O(J^{-B})$, even though the supplement is
shared.

### A start from the variance only

First use a single block of $k$ bands. The following one-sided
version of (10) requires only the second moment. By `eq:one` and
(7), $\mathcal W_{\rm full}[U_i]\ge1-C/J$ for the original
terminal. For $i<j$,
$\mathcal W_{\rm full}[U_i U_j]\le
\mathcal W_{\rm full}[U_i V_j]+J^2\epsilon(h)$ because excess of
$U_j$ over $V_j$ requires a spurious local visit. Switch at $j$
and peel as for (10). The earlier $U_i$ has mass at most
$1+J\epsilon(h)$ for every such new terminal, by the upper bound
$U_i\le V_i$ off the spurious event and `eq:one`. Consequently
$\mathcal W_{\rm full}[U_i U_j]\le1+J^2\epsilon(h)$ after
adjusting constants. With (7) for the diagonal this gives
$\mathcal W_{\rm full}[(1-\langle U_R\rangle_R)^2]\le C/k+C/J$.
Thus (9), Cauchy–Schwarz and (7) give
$\mathcal W_D[|1-V|]\le C k^{-1/2}$ uniformly.
Apply (8) with $\Psi=1$ to get
$$
 M(I,O)=
 \left\langle\sum_z\mu_R(z)L_z(I)^{\rm in}\otimes
                            R_z(O)^{\rm out}\right\rangle_R
                  +O_{\rm TV}((d')^{-1/4}). \tag{11}
$$
For the comparison of exterior roots use (11) on $D_+$ alone.
After integrating out inner data the first mass is
$G(p,z)/G(z)=1+\epsilon(h)$, so the mixture of exterior laws
is independent of the root to the stated accuracy. Repeating
this argument with enlarged inner radius $v$ covers every root
$z$ in the original bands. The new log gap is $d'/4$.
Hence each exterior factor on the right of (11) differs from
$B_O$ by $O_{\rm TV}((d')^{-1/4})$. For $O_0$ every exterior
factor has exactly mass one. Using that instance of (11) and
projecting onto the inner test identifies the averaged first
factor with $A_I$ to the same accuracy. In particular
$$
 E_J(d)\le C d^{-1/4}\qquad(d\ge C_1 J^{\eta/4}). \tag{12}
$$
This estimate has used no approximation to the joint law by a
product of its own marginals.

### The lower tail improves the exponent

Return to $m$ blocks and write $\overline U_l=k^{-1}\sum_i U_{li}$
for the mean in block $l$, $U=m^{-1}\sum_l\overline U_l$. Under the
full pair **probability**, the joint law of all the blocks differs
from the product of the individual block laws by at most
$$
 \delta_0=C_m\big(E_J(d'/(8m))+\epsilon(h)\big). \tag{13}
$$
Indeed for the first current use (3) on each interblock gap,
project the product comparison onto block data on each side and
then take marginals. Since the unreduced masses agree with one up
to $\epsilon(h)$ this gives comparison with the product of the
actual marginals at most three times the original error plus
$O(\epsilon(h))$. All roots and terminals are admissible for
each subinterval. The supplement independently satisfies the
sourceless comparison in `lem:partgap`. Combine the two independent
comparisons before projecting onto the summed block data. Separating
the first block from the others and repeating on the latter costs at
most $m-1$ such errors. In particular (13) is a consequence of the
weaker bound already available on shorter gaps. It does not invoke
(4).

On $\{U<1/(2m)\}$ all $\overline U_l<1/2$ by nonnegativity.
Therefore
$$
 \mathbf P_{\rm full}\{U<1/(2m)\}
              \le 4^m\,\mathbf E_{\rm full}
                              \prod_{l=1}^m(1-\overline U_l)^2.
$$
Expand the product as the uniform average of
$$
 Z=\prod_{l=1}^m(1-U_{li_l})(1-U_{lj_l})
$$
over $2m$ independent indices, two in each block.

* With no equality $i_l=j_l$ all $2m$ markers are distinct. Every
  nonempty subproduct of the uncentred markers has expectation
  $1+O(J^{-B})$ by (10), and the empty subproduct has expectation
  one. Thus the centred expectation is $O_m(J^{-B})$ by cancellation.
* With $i_l=j_l$ in every block the fraction of index choices is
  $k^{-m}$. Their expectations are bounded by $C_m$ by Hölder
  and (7) at order $2m$.
* The remaining choices have fraction at most $m/k$. Under the
  product block law at least one off-diagonal block has expectation
  $O(J^{-B})$ by (10), and every other block has bounded expectation.
  Against the difference of the two laws the error is at most
  $C_{m,s}\delta_0^{1-1/s}$. Indeed apply Hölder with respect to
  the absolute variation measure, which is dominated by the sum
  of the two laws. Under each, $\mathbf E|Z|^s\le C_{m,s}$ by (7)
  at order $2ms$ and Hölder. Every individual marker has its original
  marginal in either law.

Applying (9) to the resulting nonnegative test gives
$$
 \mathcal W_D[U<1/(2m)]\le C_{m,s}\left(
     J^{-B}+ k^{-m}+k^{-1} E_J(d'/(8m))^{1-1/s}\right). \tag{14}
$$
The factor $k^{-1}$ in the last term is essential. Applying (13)
directly to the low-count event would lose it.

### From a lower-tail bound to a joint comparison

In (8) use $\Psi=(U\vee(2m)^{-1})^{-1}$, so $H_\Psi=2m$.
The unnormalised error in replacing one by $V\Psi$ is bounded by
$$
 \mathcal W_D[U<1/(2m)]+2m\,\mathcal W_D[|V-U|].
$$
The second term is $O_m(J^{-B})$ by (7). This applies to all four
pairs of data $(I,O),(I,O_0),(I_0,O),(I_0,O_0)$, with the same
geometric bands, same $\Psi$ and same $\mu_R$. Subtract the second
measure projected onto inner data times $B_O$, and $A_I$ times the
third measure projected onto outer data. Add back the mass of the
fourth times $A_I\otimes B_O$. Since $M(I_0,O_0)(1)=1$ the result
on the left is exactly $M(I,O)-A_I\otimes B_O$. On the right of
(8) bilinearity gives the average of
$$
 [\,L_z(I)-A_I\otimes L_z(I_0)^{\mathcal M},
       R_z(O)- R_z(O_0)^{\mathcal M}\otimes B_O\,]_\Psi .
$$
Here the superscript retains only the middle bonds. The first signed
factor is a projection of the comparison on $[a,u]$ with terminal
$h^z$ normalised by $G(z)$, the second of the comparison on $[v,b]$
from root $z$ with the original terminal normaliser. Both have norm
at most $E_J(d'/4)$. The norm of the displayed measure is bounded
by $2m E_J(d'/4)^2$, since the total variation of a product is at
most the product of the norms. Any error in the four input measures
costs at most its original norm because $A_I(1),B_O(1)\le1$.
With (14) and monotonicity in $d$, for $d\ge J^{\eta/4}$ this yields
$$
 E_J(d)\le C_{m,s}\left(
 E_J(d/4)^2+ d^{-m/2}+d^{-1/2}E_J(d/(8m))^{1-1/s}
                     +J^{-B}\right). \tag{15}
$$
All $\epsilon(h)$ terms have been absorbed before taking the
supremum. Polynomial factors in $J$ and fractional powers of
those errors are harmless at this step.

For clarity take $P=\lceil 28/\eta\rceil$,
$m=2(P+1)$, $s=B=4(P+1)$ and $q=2ms+2m+B+3$. Only orders up to
this fixed $q$ are needed. Given $E_J(d)\le C d^{-a_0}$ for
$d\ge C_1 J^{\eta/4}$ with $1/4\le a_0<P$, (15) gives the same
statement with $a_0+1/4$ and a new threshold constant $8mC_1$.
Indeed $2a_0\ge a_0+1/4$ and
$1/2+(1-1/s)a_0\ge a_0+1/4$. Since $d\le J/2$ the other terms
are smaller. Starting with (12), this takes at most $4P$ steps.
All constants now depend on fixed parameters only. For sufficiently
large $J$ we obtain
$$
 d_0=J^{\eta/2},\qquad E_J(d_0)\le J^{-13}. \tag{16}
$$
This proof of (16) permits arbitrary fixed-order constants and
uses no asymptotic upper bound for them.

### A deterministic floor for the last iteration

For an interval of log length $d'\ge 3d_0$ choose a single band
at $R=\sqrt{ab}$, $u=R e^{-d'/6}$, $v=R e^{d'/6}$,
$\alpha=2u$, $\omega=v/2$. Use the uncapped local count $U^0$
and $\Psi=(U^0\vee J^{-10})^{-1}$. The estimates (5), (6), (8)
hold with $h=d'/12$. We claim
$$
 \mathcal W_D[|1-V_R\Psi|]\le C J^{C'}e^{-c d'}. \tag{17}
$$
Exclude $|y|\le 4v$ at unnormalised mass $O(v^2/\chi)$. For the
remaining endpoints the first current has an odd trail which must
reach radius $R$. Outside mass $O_A(R^{-A})$ it visits at least
$R^2/L(R)$ distinct vertices of the window $R/4\le|x|\le R/2$.
For this apply the proof of `cor:detnear` to the first-hit prefix.
When the count in the window is below threshold, at most
$C R^2/L(R)$ queried bonds internal to the window are affected by
the weakening. The penalty is then bounded by a constant. The
primed prefix sum is bounded by the primed correlations to radius
$R$, which are superpolynomially small in $R$ by a visit to radius
$3R/8$ and `eq:weakcollar`. The unprimed continuation row sum is
bounded uniformly by $f_Y$ on that boundary. All comparisons apply
with arbitrary reductions by the same partition monotonicity and
full-lattice upper bounds. Thus $V_R\ge c/L(R)>J^{-10}$ apart
from the indicated mass.

Write $a_*=J^{-10}$. Off the spurious event, $U^0\le V_R$, hence
$$
 |1-V_R\Psi|\le\mathbf 1_{\{V_R<a_*\}}+
                                  a_*^{-1}(V_R-U^0)_+ .
$$
On the spurious event use $1+a_*^{-1} V_R$ and Cauchy–Schwarz
with (6). This proves (17). It uses no inverse moment theorem.
The same alternating sum as before with $H_\Psi=J^{10}$ now gives
$$
 E_J(3d)\le J^{10}E_J(d)^2+C J^{C'}e^{-cd},
                        \qquad d\ge d_0,\quad 3d\le J/2. \tag{18}
$$
Set $d_j=3^j d_0$. By induction
$E_J(d_j)\le J^{-12-2^j}$ as long as $d_j\le J/2$. Equation (16)
starts the induction. The first term of (18) costs at most $J^{-2}$
times the desired bound, and the second fits since
$3^j d_0\gg 2^j\log J$ uniformly. For $d\ge c_*J^\eta$ use the
largest $d_j\le d$. Then
$$
 2^j\ge\tfrac12 (d/d_0)^{\log_3 2}
       \ge c\, d^{(\log_3 2)/2}.
$$
The exponent $(\log_3 2)/2$ is greater than $1/4$, proving (4).
An exterior root $p'$ with
$\log(N/(1+|p'|))\ge c_2\min(\log(N/n),J/2)$ is covered by applying
(4) twice on $D_+$ with the enlarged inner radius and projecting
onto the exterior. The new gap is at least a fixed fraction of the
old one. The probability versions for the full graph follow by the
row estimates and taking marginals.

### Limits of the comparison

This second argument also survives cuts removing every bond at the
root or the point terminal. In such a case a reduced two-source
mass can vanish. Every estimate above is on the projected finite
measures with full terminal weights. At no point is a relative error
for that vanishing mass inferred. In particular an isolated retained
root can contribute a repeated terminal under $h^*$, at cost $1/\chi$
for that endpoint, while a deleted terminal is assigned zero by
definition. Such near-terminal terms are included in the absolute
row costs. The fixed-total counterexample in the first audit still
precludes a proof of the joint estimate using marginal switches only.

This argument is for fixed graphs, or mixtures obtained by first
choosing a graph and then using exactly the indicated current law.
It gives no license to choose the graph after observing a sample
and reuse its original law. An event of small probability in the
comparison has an additive error. Division by its probability needs a separate bound. These restrictions
matter for the subsequent random deletions and survival comparisons.

## 3. Four-colour argument and the visit normalisation

The source files are [`proofs/replica.tex`](../proofs/replica.tex),
[`proofs/palm.tex`](../proofs/palm.tex), and
[`proofs/avoidance.tex`](../proofs/avoidance.tex). This check concerns
the written argument. It does not vouch for the priority or scope of
a third-party preprint.

### Boundary count, including coincident marks

For fixed labelled multigraph $M$ with boundary the four labels modulo
two, first fix the units of colours three and four, each sourceless.
In each remaining component, including isolated sites, the number
of mark occurrences is even. Every colour-one boundary even on these
components is feasible by pairing vertices inside each component.
The number of feasible splits is the same for all such boundaries by
symmetric difference with a fixed witness. Components with no labels
do not affect the argument. One component containing four occurrences
allows all three pairings, while a split into two pairs allows exactly
the indicated labelled pairing. Thus the number $N$ connecting all
marks in the first two colours is common, and $L=\sum R_\pi-2N$.
The argument counts occurrences even when some sites coincide.

For the local sign calculation on $F=\mathbf F_2^2$, substituting the
Boolean representations of $s,t$ gives
$$
 \phi_{h,i}=\tfrac12 (-1)^{q(i)+bq(h)+v\cdot h+c+d}
 \sum_p (-1)^{(a+b)q(p)+(i+\lambda+bJ_0 h)\cdot p}.
$$
For $a=b$ the support is fixed given $a,b,\lambda$ and the nonzero
signs form a uniform affine character. For $a\ne b$ the Walsh sum
is $2(-1)^{q(i+\lambda+bJ_0 h)}$. Given this branch the map
$$
 (\lambda,v,c+d,b)\mapsto
 (J_0\lambda,v+b\lambda,c+d+q(\lambda),b)
$$
is a bijection, so its images are independent uniform coefficients.
Each local product has nonnegative expectation. Orthogonality gives
$\sum_{h,i}\phi_{h,i}(x)\phi_{h,i}(y)
=(s(x)\cdot s(y))(t(x)\cdot t(y))$ because $p+h$ ranges freely
as $h$ varies.

On expanding the four mark factors each occurrence receives the
same colour in the $s,t$ allocations, and each colour must occur
evenly. With all four colours equal the coefficient sum is
$4(-1)/16=-1/4$, since $\sum_i q(i)=1$ and $\sum_i i=0$ in $F$.
For a prescribed two-pair split into different colours the sum
including the diagonal would vanish by row orthogonality. Removing
the all-equal diagonal leaves $+1/4$ for **each** split. Both
allocations count independently even at repeated marks. This gives
$L^2\le\sum_\pi R_\pi^2$ and hence $N\ge f(R)$ with the factor
$1/2$ in `lem:colourcount`.

### Reciprocal allocation, factorial weights, and limits

For each pairing $ij\mid kl$ relabel colours before counting so $i,k$
carry the two pairs. Choose an intersection site $z$ of the two
supplemented components. Within each labelled group total the path
toggles $a_j z$ and $a_l z$ preserve both components. The reverse
map is defined on every allocation of four arms to $z$ by the same
paths, including the trivial path at coincidence. Thus each nonempty
intersection contributes exactly one after summing $1/X_\pi(z)$
over its sites, and all three maps have the common range
$\mathcal S_z$. Superadditivity of $f$ on nonnegative vectors follows
from the triangle inequality. Monotonicity follows because a positive
increase in one coordinate raises the norm by at most that increase.
This justifies the direction of all three inequalities for $N$.

At fixed counts $n_{i,e}$ the number of assignments of labelled units
is $\prod_e M_e!/\prod_i n_{i,e}!$. Multiplying by
$\prod_e J_e^{M_e}/M_e!$ and dividing by $Z^4$ gives exactly the
product of four current masses. In the connected count $N$ the two
unused sourceless colours sum to one each, leaving $I$ in the
normalisation $-\tfrac12 U_4$. The upper bound by $H_\pi$ must be justified at
the level of masses. A pointwise inclusion of allocations would fail.
For example take the path on $0,1,2,3,4,5$ with marked pairs
$01,45$. In the first colour use one unit on $01$ and two on each
of $23,34$. In the second use two units on $12$ and one on $45$.
Both supplements are empty. The first two colours jointly connect
all four labels, while the two separately supplemented source
components $\{0,1\}$ and $\{4,5\}$ are disjoint. Instead expose the first
supplemented component $K$ and bound
$$
 I(a_i,a_j;a_k,a_l)
 =\sum_K W^{a_i a_j}(K)\, A_K(a_k,a_l)
 \le \sum_{K,K'} W^{a_i a_j}(K)W^{a_k a_l}(K')
                              \mathbf 1_{\{K\cap K'\ne\varnothing\}}.
$$
The right side is exactly the weighted $H_\pi$ sum. The symmetry
of $I$ allows any pairing.

There is also a stronger **fixed-total counting** comparison from
the project discussion. Call the pair colours red and blue and the
two sourceless colours green and amber. In an allocation for which
the red-plus-green component $K$ of $a_i$ misses the single blue
component of $a_k$, exchange green and blue globally. Now switch
$a_k a_l$ on the joint blue-green total off $K$. Such a path exists
by the original blue connection. For coincident sites use the empty
path. The new blue has the pair boundary again and agrees on edges
incident to $K$ with the old green. Hence the component of $a_i$
in red plus new blue is exactly $K$ and misses the second pair.
Recover $K$ from this component in the image and recover the toggle
from the unchanged blue-green total by a fixed path ordering. Undo
the toggle and then the exchange. This is an injection into the
$R_\pi-N$ allocations. Subtracting the counts from $R_\pi$ proves
$$
 N\le\#\{K\text{ meets the blue source component}\}\le H_\pi .
$$
For the path example, the exchange followed by the switch on $45$
leaves new blue on $45$ only, with doubled $12$ in green, and
recovers $K=\{0,1\}$ from red plus new blue. Thus the example
rules out the direct inclusion but respects the count inequality.

At fixed subcritical temperature and fixed $a_i,z$, truncate the
six pair components. Exponential tails for their boundary hits
follow from ordinary switching and the fixed-source pairing bound
in `sec:currents`. The remaining two independent factors in each
tail estimate have mass at most one. The tests $f((1/X_\pi)_\pi)$
and $1/X_\pi$ are bounded by one, since $X_\pi\ge1$ and
$f(1,1,1)=(3-\sqrt3)/2<1$. Each summand thus has majorant
$\prod_i G(a_i,z)$, summable over $z$ for fixed marks. The free
limit commutes with the sum. Now anchor $a_1=0$ and sum the other
labels. The map
$$
 (a_2,a_3,a_4,z)\mapsto(-z,a_2-z,a_3-z,a_4-z)
$$
is a bijection. The majorant sums to $\chi^4$, and every translated
arm sum divides by $\chi$ to give $\mathbf P^{0*}$. There is no
extra factor of four or volume. At $\beta=0$ the check gives
$\chi=B=g=1$, $X_\pi=1$ and $\overline B=1/4$. Hence
$\overline B$ cannot be silently replaced by $B$ in the definition
of the mean intersection.

### A quantitative refinement using only a one-dimensional marginal

Here is an additional inequality implied by `eq:pairedvisits`. It
keeps the defect in the pointwise estimate, including outcomes for
which the three sizes differ at fixed sum. Put
$$
 \kappa=(3+\sqrt3)/9,\qquad
 \theta=\frac{\kappa-4/9}{\kappa^2}>0,\qquad
 d_X=\mathbf E\left|X/(4\overline B)-1\right|.
$$
Then for $0\le\beta<\beta_c$,
$$
 \boxed{\displaystyle
 \overline B\,g\ \ge\ \frac{3-\sqrt3}{8}
           \left(1+\frac{d_X^2}{1+8/(3\theta)}\right).} \tag{19}
$$
This estimate uses neither a joint limiting law nor a reciprocal
moment limit. It can be taken together with `eq:visitlower` by
retaining the larger of the two corrections.

For the proof write $x,y,z$ for the three positive intersection sizes,
$S=x+y+z$, $P=xy+yz+zx$, $V=\sum(x-S/3)^2=2(S^2/3-P)$ and
$D=P+\sqrt{P^2-2Sxyz}$. The Schur estimate of `proofs/replica.tex`
gives
$$
 (\kappa S^2-P)^2-(P^2-2Sxyz)
                  \ge(\kappa-4/9) S^2 V.
$$
The other factor $\kappa S^2-P+\sqrt{P^2-2Sxyz}$ is positive
and bounded above by $\kappa S^2$. Dividing through gives
$D\le\kappa S^2(1-\theta V/S^2)$. Consequently
$$
 f(1/x,1/y,1/z)=S/D
       \ge(\kappa S)^{-1}(1+\theta V/S^2).
$$
With $M=\mathbf E S=12\overline B$, put
$A=\mathbf E[(S-M)^2/(MS)]$ and $C=\mathbf E[MV/S^3]$.
By the exact identity $\mathbf E[M/S]=1+A$,
$\kappa M g\ge1+A+\theta C$.

For any zero-sum three-vector $v$,
$\|v\|_1\le\sqrt{8/3}\|v\|_2$. Indeed subtract the mean from a
maximising vector of three signs before applying Cauchy–Schwarz.
The squared norm of the projected sign vector is either zero or
$8/3$. Apply this to $(x/S-1/3)_x$. Since each $x$ has the same
marginal law,
$$
 \begin{aligned}
 d_X
  &=\mathbf E\sum_x |x/M-1/3|\\
  &\le\mathbf E|S/M-1|+\sqrt{8/3}\,\mathbf E(\sqrt V/S)\\
  &\le\sqrt A+\sqrt{8C/3}.
 \end{aligned}
$$
In the first inequality use $x/M-1/3=(x/S-1/3)+(S/M-1)x/S$.
For the second multiply and divide each integrand by $\sqrt{S/M}$
and use $\mathbf E[S/M]=1$. Another Cauchy–Schwarz gives
$d_X^2\le(1+8/(3\theta))(A+\theta C)$, proving (19).

If only the weak limit $X/(2\overline B)\Rightarrow Y$ with density
$y e^{-y}$ is established, then $d_X\to4 e^{-2}$. Indeed the exact
mean gives $d_X=2\mathbf E[(1-X/(4\overline B))_+]$, a bounded
continuous test, and
$2\int_0^2(1-y/2)y e^{-y}\,dy=4 e^{-2}$.
The resulting conditional lower bound is
$$
 \liminf_{t\downarrow0}\overline B g\ \ge\
 \frac{3-\sqrt3}{8}\left(1+\frac{16e^{-4}}{1+8/(3\theta)}\right)
 \ >\ 0.1631 .
$$
The correction inside parentheses is about $0.02912$, compared with
$e^{-6}$ from the large-size tail alone. This implication remains
conditional on the marginal weak limit. The finite-volume counting
and the bound (19) are independent of that limit.

## 4. Quantitative finite crossings and partition comparison in Lean

This section records a second proof of the estimates behind
`lem:neutral` and `lem:partgap`. The only spatial inputs to the
finite four-dimensional estimates are the following two hypotheses
on the **ordinary free spin** two-point function from
[FreeLimit.lean](../formal/FreeLimit.lean).

1. `InfraredMajorant β C` means $G_\beta(v)(1+|v|)^2\le C$ for all
   $v\in\mathbb Z^4$. We use $C\ge0$ and the maximum norm.
2. `SharpEnvelope β A B c` requires $\beta,c>0$, $A,B\ge0$ and some
   $\delta>0$ such that for **every** $0<t\le\delta$ there is
   $\ell>0$ with
   $$
   \ell\sqrt t\le A\log(1/t),\qquad
   G_{\beta-t}(v)\le B\exp(-c|v|/\ell)\quad(v\ne0).
   $$
   The same $\ell$ must work for all $v$. This uses the upper
   length bound of `eq:bcompare` and the consequence of
   `eq:sharpdecay` obtained by dropping the prefactor at most one.

For the manuscript set $\beta=\beta_c$. This is a bound on all
couplings in the finite systems, allowing any lower temperature
parameter $\beta'\le\beta$ and any further reductions, including
zeros. These Lean proofs do not establish the two hypotheses at
$\beta_c$. They give a reduction to exactly these spin estimates.
No hypothesis refers to crossings, the mass of a terminal on the
depleted graph, the visit bubble, or the desired logarithmic exponent.

### A path pays only for the units it changes

[SoftToggle.lean](../formal/SoftToggle.lean) gives
`fixed_total_soft_switch` and `soft_switch`. For two bond lists $J,K$
and costs $\lambda_f$ assume $J_f\le e^{\lambda_f}K_f$ and
$K_f\le e^{\lambda_f}J_f$. A total test $F\ge0$ may be carried through
a source switch if each total $N$ with $F(N)>0$ admits a subset $t$
of its labelled units with boundary $D$ and
$\exp(\sum_{u\in t}\lambda_{f(u)}) F(N)\le M$. Then
$$
 \mathcal W_{J,K}^{A,B}[F(n+m)]
 \le M \langle\sigma_{A\triangle D}\rangle_J
             \langle\sigma_{B\triangle D}\rangle_K .
$$
The normalization is $Z_J^\varnothing Z_K^\varnothing$.
`labelWeight_product` and `labelWeight_distortion` compare the two
per-colouring coefficients without dividing by any coupling.
`hasSum_splits` and `split_eq_color` justify the unrestricted factorial
sum. All colours on one total use the same $t$. For the indicator
of a toggle of cost at most $R$, take $M=e^R$. This is
`cheap_toggle_bound`, the statement `eq:softtoggle`.

[ShortPath.lean](../formal/ShortPath.lean) proves `eq:softsingle`,
`eq:softmark` and the single-current form of `eq:softrow` as
`short_path`, `short_mark` and `terminal_short_path`.
`WindowPath G n U r a z` requires a supporting set containing both
endpoints, meeting $U$ in at most $r$ vertices, and a connection in
$n$ avoiding every edge incident to its complement. This includes
the starting site for the trivial path. `last_departure` recursively
peels the final departure from each starting point. Removing that
vertex from the remaining departures at every step makes the
construction finite. `cheap_of_departures` proves the resulting bound
for any nonnegative per-vertex departure budget dominating the edge
costs. For $\lambda_f=s$ on bonds internal to $U$ and zero elsewhere
the total cost is at most $sr$. For a single path we add a sourceless
copy with couplings $e^{-\lambda_f}J_f$. The path witnesses an event
on the total. Discarding its original colouring **before** choosing
a toggle is essential. For a marked small supplemented component
we first retain the size test through the ordinary visit switch at
equal couplings. Only then do we apply the single-path comparison to
one arm.

[HitExit.lean](../formal/HitExit.lean) works directly with
`clusterMass`. For a hit of $P$ and any window $U$ the price is
$$
 r^{-1}\sum_{z\in U}G_J(a,z)G_J(z,y)
   +e^{sr}\sum_{z\in P}G_{J'}(a,z)G_J(z,y).
$$
`window_price_point` proves the counting step separately for each
component. `supplemented_hit_price` and `supplemented_exit_price`
give the finite bounds, and `singleHit_le_supplemented` transfers
them to the first colour. `terminal_hit_price` replaces the last
factor in both sums by a row on any larger ambient system, with
unchanged nonnegative terminal weights. The incoming endpoint mask
is explicit. The finite bounds do not take an infinite-volume limit.
For `cor:detnear`, `terminal_short_to_level` in
[NeutralCost.lean](../formal/NeutralCost.lean) also covers the event
that some path reaches a height at least $R$ on at most $r$ distinct
window sites. This gives the exceptional initial segment estimate
with $R=\lfloor3N/8\rfloor$, $s=L(N)/N^2$, $r=1/s$ and
$U=\{N/4\le |x|\le N/2\}$. The mark bank is the entire level $R$.
The factor is $e$ times the bound on the continuation row. No length
restriction outside $U$ is needed. The separate analysis of returning
to the inner region or leaving a trail by another path is not a
consequence of this short-path statement.

### Uniform collar and explicit scales

[WeakCollar.lean](../formal/WeakCollar.lean) uses a second graph
softened **everywhere**. For a ball of radius $R$ centred at $a$
inside $U$, and $y$ outside the open ball, `vertex_separator` gives
`eq:collarvertex`. Indeed its local path test can be switched up to
any vertex at height $R$ in the sum restricted to the ball. No bond
factor is required for the vertex version. `weak_collar` additionally
dominates the far leg by the original correlation.

[LatticeCollar.lean](../formal/LatticeCollar.lean) proves the
four-dimensional maximum-norm geometry for `spinGraph S` with an
arbitrary finite $S\subset\mathbb Z^4$. It gives the shell sum
$$
 G_{J'}(a,y)
 \le\sum_{\substack{z\in S\\|z-a|=R}}
     G_{\beta e^{-s}}(z-a)G_\beta(y-z).
$$
This comparison uses no sharp spin input. With $2R\le|y-a|$,
`lattice_collar_bound` bounds the left side times $(1+|y-a|)^2$
by $(2R+1)^4\cdot B_R\cdot4C$, where $B_R$ majorizes the softened
homogeneous spin function on that shell. Even the crude ball
cardinality is sufficient.

[CollarScale.lean](../formal/CollarScale.lean) uses precisely
$L(m)=\log(m+2)^8$, $s=L(m)/m^2$ and $t=\beta(1-e^{-s})$.
For large $m$, $s\le1$ and $t\ge\beta s/2$. Choose any $k>0$
with $2k^2\le\beta$. For $k^2m\ge1$ and $\log m\ge1$ we have
$t\ge m^{-3}$ and $\sqrt t\,m\ge k(\log m)^4$. The length input gives
$\ell k(\log m)^3\le3Am$. For any fixed positive integer $q$ and
nonnegative integer $p$, as soon as
$3qpA\le ck(\log m)^2$ we get $qp\ell\log m\le cm$.
Thus `eventually_softTail` gives the exterior estimate
$G_{\beta e^{-s}}(v)m^p\le B$ for all $q|v|\ge m$.
`eventually_weak_collar` uses the power $p+4$ to prove
$$
   m^p (1+|a-y|)^2 G_{J'}(a,y)\le324 BC
$$
uniformly in volumes, initial bonds and balls of radii
$m/q\le R\le m$ with $2R\le|y-a|$. The coefficient is
$3^4\cdot4$. Integer inverse powers imply every fixed positive
real inverse power by increasing $p$. The cutoff may depend on
$q,p$ and the spin input. For the counting argument below we only
need `SoftTail β 32 m 12 B` at each of the two scales.

### Counting neutral components

[Neutral.lean](../formal/Neutral.lean) counts local vertex sets,
with equality of bond lists required only on the tested annulus.
For a repeated pair $aa$ there is no designated source component.
For a genuine pair the comparison removes its sources by exposing
the single-colour components meeting the candidate set, successively
in both colours. The test of one candidate component reads only its
incident counts within the annulus. Summing over candidates counts
all crossings even if some merge outside it. The bound is multiplied
by the **original** two source correlations.

For $M\ge32m$ let $P,Q$ be the levels $2m,\lfloor M/2\rfloor$,
and $U,W$ the bands $[m,4m]$ and $[\lceil M/4\rceil,M]$.
The thresholds are $s=m^2/L(m)$ and $t=M^2/L(M)$. Write $H(z,w)$
for the product of the two correlations at $z,w$. The three terms
of `neutral_crossing_bound` and `neutral_cost` are
$$
 \frac{\sum_{U\times W} H(z,w)}{st}
  +\frac{\sum_{P\times W}h_U(z,w)G_K(z,w)}{t}
  +\sum_{P\times Q}h_W(w,z)G_K(z,w).
$$
The first counts large components. For an inner deficit and no
outer deficit we sum over **all** of $W$ and retain the denominator
$t$. For an outer deficit there is no denominator. No symmetry of
the depleted laws is used. In the last two terms $h_U,h_W$ are
`shortExitPrice` for the first colour. The source path reaches a
sphere of radius $\lfloor m/2\rfloor$ from $z$ or $\lfloor M/8\rfloor$
from $w$ while still in the common graph. The small local component
bounds its distinct visits in the corresponding window. Every such
mark has a softened collar of radius $\lfloor m/4\rfloor$ or
$\lfloor M/16\rfloor$, proved in `inner_exit_geometry` and
`outer_exit_geometry` including rounding. This argument starts
after switching the restricted sum to sources $zw,zw$.

[NeutralRate.lean](../formal/NeutralRate.lean) gives one explicit
constant. Put
$$
 V=9^4,\quad D=64C,\quad F=V e(324 BC),\qquad
 C_*=V^2D^2(1+2F).
$$
Each window at scale $n$ has at most $Vn^4$ sites. The unsoftened
far legs have length at least $M/8$, so cost at most $D/M^2$.
One softened leg costs at most $324BC/n^8$ after dropping even
its distance factor. Summing the shell leaves
$h_U\le(F/m^4)(D/M^2)$ and $h_W\le(F/M^4)(D/M^2)$.
The three terms are therefore bounded by
$$
 V^2D^2\left[
 \frac{m^2L(m)L(M)}{M^2}
 +\frac{F L(M)}{M^2}
 +\frac{F m^4}{M^4}\right]
 \le \epsilon:= C_* L(m)L(M) \frac{m^2}{M^2}.
$$
`uniform_neutral_crossings` proves the raw bound, uniformly for
all large $m$ and all $M\ge32m$. [NeutralProbability.lean](../formal/NeutralProbability.lean)
passes to `uniform_neutral_expectation` only when both source
partitions are positive. It proves convergence of the defining
series by `HasSum`. No source normalisation is used to obtain the
raw bound.

### A translated partition estimate without enlarging the logarithms

[AnnulusRate.lean](../formal/AnnulusRate.lean) sharpens the
application to `lem:partgap`. Take the common graph on the **open**
integer band $m+1\le|x|\le M-1$, retaining the previous windows
and marks. Any path from $|x|\le m$ to $|y|\ge M$ first reaches
$Q$. Retrace from there to $P$. The resulting segment lies in the
open band. The two visible spheres used for short paths remain
strictly inside this band. Hence the neutral counting proof applies
with exactly the same $\epsilon$ and $M\ge32m$. Window vertices
outside the band simply cannot be in a crossing component. The
translation argument uses the embedding into $S-o$ with zero
padding of both currents. The centre $o$ need not belong to $S$.

[PartitionGap.lean](../formal/PartitionGap.lean) bundles the two
ready scales, $32m\le M$, infrared majorant and nonnegative constants
in `GapScale`. `uniform_gapScale` proves this for all sufficiently
large $m$ and all such $M$ from the two homogeneous inputs.
`SpansGap` permits either order and checks one distinguished end
of each observed or reduced bond. If only an incident endpoint is
specified, `spansGap_of_incidence` uses the neighbouring radii
$m+1,M-1$. The following are finite statements.

* `GapScale.partition_gap` proves
  $1\le ZZ_{-I-O}/(Z_{-I}Z_{-O})\le(1-\epsilon)^{-1}$ when
  $\epsilon\le1/2$. `partial_ratio_gap` gives the same bounds for
  the multiplier in `eq:sgdom`, also for partial reductions.
  Each logarithmic cost lies in $[0,2\epsilon]$.
  `partition_ratio_union` uses the actual intermediate graphs,
  `partition_ratio_trans` handles intermediate strengths, and
  `partition_log_cost` sums the logarithms.
* `GapScale.sourceless_gap` bounds the joint error for every test
  $F(n|_I,n|_O)$ with $|F|\le L$ by $2L\epsilon$. The switched
  expectation uses two independent copies, with no product assumption
  on $F$. This statement requires no upper cutoff on $\epsilon$.
* `sgdom_gap_tv` and `terminal_gap_scaled` keep the loss of source
  mass separately. For a terminal test bounded by $L>0$, if $c,d$
  are the original and reduced masked rows with the same nonnegative
  external weights, the bound is $L(c-d+2\epsilon d)$.
  The same raw comparison permits reductions down to zero and
  repeated endpoints.

These results concern `lem:partgap` and the corresponding
single-source projection costs. In particular, the two-sided
sourceless comparison does not by itself give `thm:gap` for a long
source pair. The insertion and radial contraction steps in Section 2
remain separate obligations, as do the infinite-volume applications
of the finite estimates.

## 5. Single insertion with the actual costs of restoration

This section records a second way of bounding the exceptional event
in `eq:insjoint`. It also gives an explicit bound in `eq:gapinsert`
for the two marked currents. The estimates are for finite subsets
$S\subset\mathbb Z^4$ with arbitrary reductions down to zero.
They use the homogeneous inputs and scale conditions in Section 4.
Write $d(v)=|v-o|_\infty$ for any centre $o$, possibly outside $S$.
Use $m,M$ with $32m\le M$, with both radii satisfying
`CrossingReady`, and write $\epsilon=\texttt{gapError}(B,C,m,M)$.
Here $B$ is the constant from the softened tail and $C$ the infrared
constant. The actual undiluted strength $\gamma$ can be any value
between $0$ and the reference strength $\beta$ in the hypotheses.

### Hits, exits and short initial paths

Let $H_J(T;a,y)$ be the mass that the component of $a$ meets $T$
under $\mathcal W_J^{ay,\varnothing}$. This dominates the
single-current hit mass by adding a vacuum current. Put
$$
 W=9^4(1+e\,324 B),\qquad E=W(144 C)^2,
 \qquad L(t)=\log^8(2+t).
$$
For $J\le\beta$, [HitExitRate](../formal/HitExitRate.lean) proves
the following estimates, after the finite switches in
[HitExit](../formal/HitExit.lean).

* If $d(a),d(y)\ge4m$, `hitbox_rate` gives
  $H_J(\Lambda_m;a,y)\le E m^2 L(m)/[(1+d(a))^2(1+d(y))^2]$.
* If $4d(a),4d(y)\le M$, `exitbox_rate` gives
  $H_J(\Lambda_M^c;a,y)\le E L(M)/M^2$.
* If $d(a)\ge4m$, $h\ge0$ and
  $\sum_y G_K(u,y)h(y)\le F$ for $d(u)\le2m$ in any $K\ge J$,
  `hitbox_row` gives
  $\sum_y h(y) H_J(\Lambda_m;a,y)\le
  W\,144 C F m^2 L(m)/(1+d(a))^2$.
  The same bound holds using any mask on the terminal labels and
  the starting site. The displayed continuation row has no mask.

The common proof uses a window $U$ and a set $P$ of charged marks.
For hits take the boxes of radii $2m,m$. For exits take the band
$\lceil M/3\rceil\le d\le\lfloor 3M/4\rfloor$ and the level
$\lfloor M/2\rfloor$. For scale $r=m$ or $M$, respectively, every
mark has a closed internal collar of radius $\lfloor r/16\rfloor$.
On the window each long leg is at most $144C/D^2$, with $D=1+d(a)$
in the hit case and $D=M$ in the exit case. For a large component
charge the sum of visits in $U$, divided by $r^2/L(r)$. For a small
component use a marked path with the softened first leg at cost $e$.
The softened leg is at most $324B r^{-8}$ times the preceding
long-leg bound. Bounding both cardinalities by $9^4 r^4$ gives the
constants above.

[ShortPrefix](../formal/ShortPrefix.lean) proves
`short_prefix_point` and `short_prefix` for a path to distance $r$
using at most $b r^2/L(r)$ distinct sites. For each natural $p$ and
all sufficiently large $r$, the price is bounded by
$$
  9^4 e^b 324BC\, r^{-p} F
$$
where $F$ is the continuation row bound on the marked sphere.
For $|a-y|_\infty\ge 2r$, the fixed-endpoint version uses
$F=4C/(1+|a-y|_\infty)^2$. The condition on the softened tail
is explicitly at order $p+8$ and is eventual by
`eventually_prefix_ready`. In `detnear_short` the event is a path
to radius $N$ about $o$, starting at $8d(a)\le N$, with at most
$N^2/L(N)$ distinct sites in
$\lceil N/4\rceil\le d\le\lfloor N/2\rfloor$. The charged
mark is at $\lfloor 3N/8\rfloor$. The same bound holds with
$r=N,b=1$. This covers exactly the short-window exception at the
start of `cor:detnear`. It places no length bound on the part of the
path outside the window.

### An extra vacuum current avoids the random-domain step

On each outgoing arm work first with its own single current $n$.
Call a fault the union of a connection from that arm's root $u$
to a forbidden side $T$ and the existence of *any* single component
crossing from $d\le m$ to $d>M$. Use $T=\Lambda_M^c$ on the short
arm and $T=\Lambda_m$ on the long arm. Add a fresh vacuum $k$ on
the same graph. A through-root fault persists in $n+k$. If some
crossing was present and $u$ still does not touch $T$, the ends of
that crossing must remain connected to each other and disconnected
from $u$ in the total. Otherwise $u$ would now touch $T$.

Call this last event a bypass. One crossing component disjoint
from $u$ suffices. Other crossing components are allowed, including
ones through $u$. Follow the crossing until the outer mark at
$\lfloor M/2\rfloor$, then retrace to the inner mark at $2m$.
The local component of this segment in the annulus $[m,M]$ cannot
meet the single source component, since that would connect the
crossing to $u$ in the total. The other current is sourceless.
Apply the neutral count in Section 4, with source strings $uv,uu$,
to bound the mass of a bypass by $G_J(u,v)\epsilon$. If $u=v$
there is no designated source component in the count and the
inequality remains valid. The proof works with arbitrary translations
by zero extension, which preserves the complete cluster of $u$ and
therefore also disconnection. These steps are `bypass_count`,
`bypass_pad` and `GapScale.bypass_rate` in
[Bypass](../formal/Bypass.lean).

Thus the entire probability cost under the original unnormalised
one-arm measure obeys
$$
 \mathcal W_J^{uv}[\text{fault}]
 \le H_J(T;u,v)+G_J(u,v)\epsilon .
$$
This is `GapScale.armFault_rate`. There is no conditioning on
a particular depleted set, nor any need to keep the auxiliary
vacuum in the earlier tested switch. In particular one does not
assume the crossing persists *as an off-root crossing* after adding
the vacuum.

### All four costs before dividing by any source correlation

Use a source $a$, mark $z$ with
$4d(a)\le M$, $4m\le d(z)$ and $4d(z)\le M$. In graph $D$
write $q_z=G_D(a,z)$ and $T_z=\sum_y h(y)G_D(z,y)$.
Take $F$ bounding the continuation rows from every $d(u)\le M$,
and $H_0$ bounding $\sum_{d(y)\le M}h(y)G_D(z,y)$. Put
$$
 e_M=E L(M)/M^2,\qquad
 w_m(s)=W\,144 C F m^2 L(m)/(1+s)^2,\qquad
 P_z=e_M F+q_z\,[H_0+w_m(d(z))+2\epsilon F].
$$
On the switched side with independent arms $az,zy$, the obstruction
`InsertionBad` is contained in the union of a near endpoint and
the two arm faults. Apply the preceding charge individually, retaining
the other arm's actual unnormalised mass. Before replacing rows by
upper bounds the summed exceptional mass is at most
$$
 [H_D(\Lambda_M^c;a,z)+2\epsilon q_z]T_z+
 q_z\!\left[
   \sum_{d(y)\le M}h(y)G_D(z,y)
   +\sum_y h(y)H_D(\Lambda_m;z,y)\right].
$$
This is at most $P_z$. The coefficient two belongs to the two
different neutral costs. An additional factor two for the two signs
of the tested exceptional mass gives a total error at most
$2Z\sum_z w_z P_z$ for arbitrary mark weights $w_z\ge0$ and joint
tests bounded by $Z\ge0$. The tests can read the actual endpoint,
the site $z$, the two end restrictions and even the entire uncoloured
total. Both outgoing arms here use $D$. See
[InsertionLoss](../formal/InsertionLoss.lean),
`insertion_union`, `GapScale.weighted_exception`,
`GapScale.exception_rate` and `GapScale.raw_insertion_band`.

### Restoring both graphs without cancelling a small mass

In [ArmRestoration](../formal/ArmRestoration.lean), `ArmGraphs`
requires $0\le D\le J,L\le K$ in the sense of two separate chains.
Drop the exterior reductions to obtain $J$ from $D$, with changed
bonds having left endpoint at $d>M$. Drop the interior reductions
to obtain $L$, with changed bonds having left endpoint at $d\le m$.
Masks $X,Y$ of deleted labels are respectively inside $\Lambda_m$
and outside $\Lambda_M$. The input uses $X\cup Y$. In the output
$J$ keeps $X$ and $L$ keeps $Y$. The short and long tests read
bonds with left endpoints at $d\le m$ and $d>M$, respectively.
A one-bond buffer in each radius suffices for reductions defined
by incidence at either endpoint. They can be dense. The common
upper graph $K$ supplies $F$. All current tests can still depend
jointly on both restrictions, $z$ and the terminal label. When
changing graphs the test is restricted to these data.

Let $u,v$ be the masked short-arm masses in $J,D$ and $l,d'$
the masked terminal rows in $L,D$. By `hole_to_hit`,
`leg_restoration` and `row_restoration`,
$$
 u-v\le e_M,\qquad l-d'\le w_m(d(z)).
$$
Indeed the smaller graph dominates the one obtained by deleting
the entire affected side, except for any labels masked in both
laws, whose contributions are zero. Use the hole bound before
its union bound. The original terminal weights are unchanged.
The deficit $u l-vd'=(u-v)l+v(l-d')$ costs at most
$e_M F+q_z w_m(d(z))$ since $0\le v\le q_z$. For the two
partition ratios $r_1,r_2\in[1-\epsilon,1]$, the additional
loss $2(1-r_1r_2)vd'$ is at most $4\epsilon q_zF$.
Consequently `ArmGraphs.restored_band` gives the joint error
$$
 4Z\sum_z w_z P_z.
$$
No lower bound on $q_z$ is needed.

### From the three full-lattice laws to a band estimate

[AmbientRow](../formal/AmbientRow.lean) proves `ambient_row_le`
by comparison with the infinite-volume spin row at the same
$\gamma$. The finite conditional measure never uses a denominator
computed in its own volume. For a point $y$ use the weight
$1_{x=y}/G_\gamma(y-b)$ normalized at $b$ when $G_\gamma(y-b)>0$.
The row at $z$ is $G_\gamma(y-z)/G_\gamma(y-b)$. The constant
weight $1/\chi(\gamma)$ gives row one under summability. For an
additive real functional $l$, define $C_l=\sum_v G_\gamma(v)e^{l(v)}$.
Assume the summand is summable. Symmetrization via $v\mapsto-v$
gives ordinary summability and $C_l\ge\chi$, by
$e^x+e^{-x}\ge2$. The weight $e^{l(y-b)}/C_l$ gives row
$e^{l(z-b)}$. All three statements are `HasSum` identities or
their immediate consequences, and the finite caps hold also for
partially reduced strengths and deleted labels.

[TerminalControl](../formal/TerminalControl.lean) records the
fixed weight $h$, full row $f$, $f(o)\le F_0$, the bound
$|f(z)-f(o)|\le\delta$ and $h(z)\le H$ throughout a box of radius
$R\ge M$. Then $F=F_0+\delta$. The point law outside the box has
$H=0$ and needs a separate bound on the spin ratio. For the
constant weight take $H=1/\chi$, $F_0=1$, $\delta=0$.
For $|l(z-o)|\le D_0$ there, take $H=e^{D_0}/\chi$,
$F_0=1$, $\delta=e^{D_0}-1$. The bound is uniform in $C_l/\chi$.

By [ControlledInsertion](../formal/ControlledInsertion.lean),
`TerminalControl.near_le`, the infrared shell count gives
$H_0=HC[1+40(2M)(2M+1)]$. If $d(z)\ge r$ on the band,
$\sum w_z\le A$ and $\sum w_z G_\gamma(z-a)\le Q$,
`TerminalControl.controlled_band` gives the restored joint error
$$
 4 Z\{ A e_M F + Q[H_0+w_m(r)+2\epsilon F]\}.
$$
With $w_z=1/s_i$, $A=|D_i|/s_i$ and $Q$ bounded by the full
shifted-to-unshifted comparison on this band, this is the desired
cost split in `eq:inserror`. The conversion from these spatial
quantities to a uniform exponential error in $K$ requires the
specific annular gaps and the lower bound on $s_i$.

The preceding comparisons are for a raw marker and any fixed values
of earlier independent supplements. These results alone do not
localise or cap the marker, transfer the laws of the earlier
supplements, prove the radial contraction, or identify an
infinite-volume tested-current limit.

## 6. Localising the marker before the tested insertion

This step is now separate from both the moment bound and the estimate
of the tested exceptional mass. Use $t>0$ as the cap in this section.
Keep $m,M$ as the tested sections in Section 5. Suppose
$d(a)\le m\le l$, $32l\le r$, $r\le d(z)\le M/4$ for marks
$z\in P$. Require `GapScale` for $(m,M)$ and $(l,r)$.
Use a nonnegative mark weight $w$ with $\sum_{z\in P} w_z\le A$.
The uncoloured total $N=n+k$ comes from one source current and one
vacuum current, both on $D$. Let $V$ be the weighted number of marks
connected to $a$ and $V'$ the weighted number with a path to level
$l$ in the closed belt $[l,M]$. Set $\widetilde V=\min(t,V')$.
Then $0\le\widetilde V\le t$ and only counts of bonds with **both**
endpoints in this belt matter.

[LocalMarker](../formal/LocalMarker.lean) proves for every integer
$p\ge0$ the pointwise estimate
$$
 |V-\widetilde V|\le \frac{V^{p+1}}{t^p}
 +\sum_{z\in P}w_z 1_{\{a\leftrightarrow z,\ \text{local test fails}\}}
 + t 1_{\{\text{bypass from }l\text{ to }r\}}.
$$
Indeed a local false positive gives a path from a mark of radius
at least $r$ to radius $l$ in a component avoiding $a$ in the full
total. In the absence of this event $V'\le V$. Even on the event,
the excess $\widetilde V-V$ is at most $t$, so we pay for a single
bypass. For the other sign, $V$ is at most $V'$ plus the weighted
count of misses. If $V>t$ the first term already dominates $V$.

The missed contribution uses ordinary switching on the entire event
with endpoints $a,y$ and mark $z$. Its mass equals the mass on
$az,zy$ of failure of the local test in the total. If the single
$az$ component does not exit $\Lambda_M$, follow a path from $z$
back to $a$ up to its first hit of level $l$. This gives a local
visit, a contradiction. The loss on this arm is therefore bounded
by $e_M G_D(z,y)$. This is an absolute estimate and uses no choice
of a particular coloured path to define a tested toggle.

Write $U$ for an upper bound on $\mathcal W_D^{a h,\varnothing}
[V^{p+1}]$ with the actual terminal mask. [Marker](../formal/Marker.lean)
defines it using a single supplement, proves the equivalent
cluster-mass formula with repetitions, and identifies the first moment
by a two-arm convolution. [MarkerPrice](../formal/MarkerPrice.lean)
and [CappedInsertion](../formal/CappedInsertion.lean) give
$$
 \mathcal W_D^{a h,\varnothing}[|V-\widetilde V|]
 \le U/t^p + A e_M F + t F\,\texttt{gapError}(B,C,l,r).
$$
Here $F=F_0+\delta$ is as in Section 5. In the proof the last term
initially retains the masked source row, before replacing it by $F$.

[TestedMarker](../formal/TestedMarker.lean) transfers this estimate
to arbitrary bounded signed tests jointly reading the realised
terminal and the whole first current. With the two end restrictions
of Section 5, `TerminalControl.capped_band` then compares the tested
local marker to the two restored arms. Its error is bounded by
$$
 Z\left[ U/t^p + A e_M F + t F\,\texttt{gapError}(B,C,l,r)
 + 4\{ A e_M F + Q[H_0+w_m(r)+2\epsilon F]\}\right].
$$
The input $U$ is kept explicit. The proof of this comparison alone
does not give the all-order growth estimate needed to choose
$p+1$ proportional to the square root of the cap. This distinction
also applies to any later use through the abstract residual bound.

## 7. The finite residual with no inverse depleted row

This subsection follows the original residual route, with a small
finite-volume correction. It is independent of the alternative
contraction in Section 2. Lowercase $k$ denotes the number of bands
and the first band has index zero.

### Integrate each fresh supplement while holding the first current fixed

Use a common cap $T>0$, with $0\le\alpha\le1$ and $\alpha T\le1$.
For a fixed first current $n$ on a finite graph of strengths $D$,
put
$$
 m_j^D(n)=\mathcal W_D^\varnothing
   [\widetilde V_j(n+k_j)],\qquad
 P_i^D(n)=\prod_{j<i}(1-\alpha m_j^D(n)).
$$
All products below use these integrated factors.
[MarkerPrefix](../formal/MarkerPrefix.lean) proves that one step
with a fresh supplement gives exactly $P_{i+1}^D(n)$ and that the
prefix reads only the union of the earlier belts. Indeed, with $n$
fixed, the earlier factors are constants for the integration over
$k_i$ and the vacuum has mass one. This is also a direct route that
does not need to construct a product space of all supplements. The
product and its factors lie in $[0,1]$. The only averaging of a marker
is against an independent vacuum with $n$ held fixed.

Let $X$ be the mask of unavailable terminals and write $\mu_h$
for the actual finite current mass from $a$ with rule $h$ and mask
$X$. For an arbitrary bounded terminal and current test $\Psi$,
[PrefixLaw](../formal/PrefixLaw.lean) proves the exact expansion
$$
 \mu_h[\Psi]=\mu_h[P_k^D\Psi]
 +\alpha\sum_{i<k}
   \mathcal W_D^{ah,\varnothing}
    [\widetilde V_i(n+k_i)P_i^D(n)\Psi].
$$
The absolute value of the first term is at most
$\|\Psi\|_\infty\mu_h[P_k^D]$. In particular this identity does not
require relative accuracy on a rare event. The same module proves
the iterated formula for a joint split test in the two arms, and
the ordinary product formula when the test happens to factor.

### Projection of a whole prefix

Take $0\le D\le J$ agreeing on a set of observed bonds $I$
containing all $i$ earlier belts. Set
$r=\texttt{partition_ratio}(J,D,I)\in(0,1]$. By Section 1,
applied to the vacuum with $n$ fixed, both
$$
 r\alpha m_j^D(n)\le\alpha m_j^J(n),\qquad
 r(1-\alpha m_j^D(n))\le1-\alpha m_j^J(n)
$$
hold. Each is a projection with a nonnegative test. Thus
$|\alpha m_j^J(n)-\alpha m_j^D(n)|\le 1-r$ and consequently
$$
 |P_i^J(n)-P_i^D(n)|\le i(1-r),\qquad
 r^i P_i^D(n)\le P_i^J(n).
$$
Use the projection once more, now on the original source current
with test $P_i^D$. For masks $X_J\subseteq X_D$ the result is
$$
 r^{i+1}\mu_h^D[P_i^D]\le \mu_h^J[P_i^J].
$$
This is a multiplicative retention bound. Using
$1-r^{i+1}\le(i+1)(1-r)$, the additive cost is at most
$(i+1)(1-r)\mu_h^D[1]$. There is no smallness condition on the
product of $i$ with the defect. These are
[PrefixTransfer](../formal/PrefixTransfer.lean),
the two marker comparisons and the two prefix transfer estimates.
The earlier supplements have thus been charged even if the
source test in the next insertion is not a product.

### Actual instantiation of the abstract residual argument

[FiniteResidual](../formal/FiniteResidual.lean) constructs
the fields of the abstract Lean structure
[IsingResidual.Estimates](../formal/Residual.lean) as follows, with
the lattice specialization in
[LatticeResidual](../formal/LatticeResidual.lean).

* The ambient lattice graph has homogeneous coupling $\gamma$ and
  no label mask. The terminal type is the set of real functions on
  lattice sites. At stage $i$ the admissible set contains the chosen
  $h$ and all point rules in bands $j\ge i$ up to $k-1$.
  Thus the nesting is literal. The next terminal at mark $z$ is
  $h_z(y)=1_{\{y=z\}}/u_z$ with $u_z=G_\gamma(z-o)>0$. At an index
  outside the band it is $h$, ensuring the required landing even for
  zero routing probabilities.
* The probability at mark $z$ is $w_z u_z$ on the band and zero
  elsewhere. The assumption $\sum_{z\in D_i}w_z u_z=1$ holds for the
  manuscript weights $w_z=1/s_i$. There is no finite-volume change
  to this denominator.
* Let $R_a(v)$ denote the actual finite row from $a$ with terminal
  $v$. The field named $P$ in the abstract theorem is assigned
  $\mu_v[P_i]+(1-R_a(v))$. The field $L$ is the actual tested marker
  term above with $\Psi=1$. The additive correction forces the initial
  value to be exactly one and cancels in the recurrence. In particular
  the corrected variable itself need not be a probability.
* The original short-arm term at $z$ is $u_z\mu_{h_z}[P_i]$ exactly.
  Set $x=\mu_{h_z}[P_i]$, $v=R_a(h_z)$ and $t'=R_z(h)$ for the
  current terminal of this insertion. Assume $|v-1|,|t'-1|\le\eta$.
  Since $0\le x\le v$, the termwise price of replacing the split mass
  by the corrected landing observable satisfies
  $$
   |u_z x t'-u_z(x+1-v)|
     \le u_z\{\eta(1+\eta)+\eta\}.
  $$
  This is summed with the routing weights. A finite inserted test
  costs at most the explicit charge from Section 6. There is no
  division by an actual finite-volume row.

In [BandBudget](../formal/BandBudget.lean) the data for an application
consist precisely of the two gap scales, the band geometry, the
terminal controls, bounds $A,Q$ as above, and one `markerMoment`
bound with the actual graph, denominator and mask. The function
`BandBudget.charge` evaluates the right side of Section 6 at $Z=1$.
The theorem `prefix_insert` proves the required insertion bound
with that cost, using $P_i$ as the test since every earlier outer
radius is at most the current inner radius. This is where the
previously abstract insertion hypothesis is discharged.

For a uniform bound $\epsilon$ on these costs over all stated
applications and a uniform bound $\eta$ on the absolute finite row
errors at the original and marked roots, the error field of
the abstract structure is
$\epsilon'=\epsilon+\eta(1+\eta)+\eta$.
Consequently `lattice_residual` proves
$$
 |\mu_v[P_i]-(1-\alpha)^i|\le i^2\alpha\epsilon'+\eta,
 \quad
 \mu_h[P_k]\le e^{-k\alpha}+k^2\alpha\epsilon'+\eta.
$$
The last $+\eta$ is the price of undoing the correction. This is a
finite theorem. The moment input and the smallness of all displayed
costs for the actual growing family of bands remain mathematical
obligations. The geometric conclusion cannot be claimed merely
from successful compilation of the abstract residual file.

## 8. Finite annulus comparison with arbitrary joint observations

The endpoint label is part of the outer observation. In particular
an argument conditioning just on this endpoint could require a
uniform pointwise estimate on all possible endpoints. The proof below
integrates the label with its weight before making each comparison.

### Precise statement and price

[GapProduct](../formal/GapProduct.lean) proves the following version
of the candidate transmission theorem. Let $S$ be a finite set of
lattice sites, with the nearest-neighbour bonds in $S$ and free
boundary. The reference strength is $\gamma\ge0$ and the centre is
$o$. Fix an orientation of the bonds as in the lattice graph. The
inner observation $I$ reads bonds with first endpoint of radius
$\le m$, the outer $O$ those with first endpoint of radius $>M$.
A unit margin in a radius covers bonds incident to either side
instead. All radii here use the sup norm relative to $o$.
The data [TwoEnds](../formal/GapRestoration.lean) consist of

* inner-only strengths $J\in[0,\gamma]$, unchanged off $I$,
  and mask $X$ within radius $m$,
* outer-only strengths $L\in[0,\gamma]$, unchanged off $O$,
  and mask $Y$ beyond $M$,
* $D$ with the two reductions, coinciding with $J$ up through $M$
  and with $L$ beyond $m$.

No cardinality limit is imposed on the sets of changes. A mask
removes the starting and terminal labels in it. Ordinary site
deletion also sets the incident couplings to zero.
Write $\mu_{D,X\cup Y}^{ah}$ for the finite current measure with
the original vacuum normalisation in $D$ and terminal rule $h$.
Write $\mathcal E$ for the error specified below. Then
$\texttt{finite_gap}$ gives, for $|\Psi|\le Z$,
$$
 \left|\mu_{D,X\cup Y}^{ah}[\Psi(y,n,n)]-
   \mu_{J,X}^{a h_*}\left[
       \mu_{L,Y}^{b h}[\Psi(y,n,l)]\right]\right|
 \le Z\mathcal E .
$$
For every $y$ the value $\Psi(y,n,l)$ depends only on the
restriction of $n$ to $I$ and of $l$ to $O$. This includes every
joint test on the two restrictions, since the dependence can be
defined separately on the two input currents. The inner label is
summed out and $y$ in the product is the actual endpoint of the
second measure. The functions $h,h_*$ are fixed nonnegative rules
on the ambient lattice. The prescribed application has
$h_*=\chi(\gamma)^{-1}$. No product structure is imposed on
$\Psi$. In particular no factor $1/\mu_{D,X\cup Y}^{ah}[1]$
appears when deletions make the mass small.

Here are the assumptions on the numerical data. One series $w$
in [AnnularSeries](../formal/AnnularSeries.lean) consists of the
bands and cap from Sections 6 and 7. Each earlier belt ends before
the next inner cut. Every belt is between common radii $\ell,r$
where the two gap estimates of Section 4 are available from $m$ to
$\ell$ and from $r$ to $M$. The nonnegative weights $w_{iz}$ obey
$\sum_{z\in P_i}w_{iz}G_\gamma(z-o)=1$ with positive spin values
at every mark. Here $P_i$ denotes the finite mark set in this
paragraph only. We continue to use $P_i^J(n)$ for a prefix.
Set
$$
 \begin{aligned}
 d_i&=i^2\alpha(\epsilon+\eta(1+\eta)+\eta)+\eta,\\
 g&=\texttt{gapError}(B,C,r,M),\qquad
 g'=\texttt{gapError}(B,C,m,\ell),\\
 D_w(\eta,\epsilon,\xi)
   &=e^{-k\alpha}+d_k+(k+1)(g+g')(1+\eta)+\alpha k\xi,\\
 A_w(a)&=\alpha\sum_{i<k}\sum_z w_{iz}G_\gamma(z-a).
 \end{aligned}
$$
Every $\eta,\epsilon$ pair is a full profile at the stated root and
terminal, comprising the row accuracies and full charges of Section 7.
The reduced price $\xi$ bounds for every band the Section 6 charge
on the specified reduced graph plus $i g Q_i(F_i+\delta_i)$. Here
$Q_i$ bounds the short spin sum, $F_i+\delta_i$ the long terminal
row on that band. This uses only the original terminal on the
reduced graph. Future deterministic labels in Section 7 are needed
on the full graph.

Use these data at $(a,h)$ with reduced graph $D$, and separately
at $(a,h_*)$ with reduced graph $J$, denoting the second data by
$\eta',\epsilon',\xi'$. The two use identical $w$. For a second
series $v$ with the same outer radius $M$, centre and temperature
but possibly larger inner radius, specify full profiles and reduced
prices at $(z,h)$ for every mark $z$ of $w$ and at $(b,h)$.
All these reduced graphs are $L$. An exterior budget at a root
is an upper bound on
$$
 D_v(\eta_v,\epsilon_v,\xi_v)
  +\alpha_v\sum_{i<k_v} d_i^v(1+\eta_v).
$$
Write $\rho$ for an upper bound for the marks and $\rho'$ for one
at $b$. With $R_b=\mu_{L,Y}^{b h}[1]$ the claimed price is
$$
 \boxed{\mathcal E=
 D_w(\eta,\epsilon,\xi)+A_w(a)(\rho+\rho')
  +R_b\big[D_w(\eta',\epsilon',\xi')+A_w(a)\eta'\big].}
$$
All the displayed errors are absolute. In the ideal infinite
homogeneous long row of the inner-only expansion, the final
$A_w(a)\eta'$ contribution disappears.

### Why the joint estimate follows

1. [GapRestoration](../formal/GapRestoration.lean) applies Section 7
   twice to the remainder, restoring $D$ to $J$ and then $J$ to the
   full graph. All earlier supplements are in the common belt. These
   comparisons cost $(k+1)(g+g')(1+\eta)$ at most. For insertion $i$,
   [GapExpansion](../formal/GapExpansion.lean) uses the Section 6
   comparison with the earlier prefix still computed in $D$. On
   the split graph replace this by its value in $J$ at a pointwise
   price $ig$, then integrate both arms at total mass at most
   $Q_i(F_i+\delta_i)$. The absolute error in the resulting series
   of split measures, tested by $\Psi$, is at most $ZD_w$.
   This completes the finite comparison through paper equation
   $\texttt{gapinsert}$.

2. [RootMove](../formal/RootMove.lean) applies that expansion to $L$
   alone using $v$. The integrated short factor is now on the full
   graph. By Section 7 with deterministic terminal $z$ at its own
   band $i$, its difference from
   $G_\gamma(z-o)(1-\alpha_v)^i$ is bounded by
   $G_\gamma(z-o)d_i^v$. Multiply by the outer test integral at $z$,
   of absolute value at most $Z(1+\eta_v)$, and sum by the mark
   normalisation. What remains is independent of the initial root.
   Comparing through this single common series costs
   $Z(\rho+\rho')$ with the original function of the outer endpoint.
   The argument allows root-dependent data bounds at each
   application. The series, outer graph and terminal rule must
   remain fixed in this comparison.

3. For a fixed inner current $n$ put
   $H(n)=\mu_{L,Y}^{b h}[\Psi(y,n,l)]$. It reads $I$ and
   $|H|\le ZR_b$. Step 2 applies to $\Psi(y,n,l)$ at this fixed
   $n$. [ArmContrast](../formal/ArmContrast.lean) integrates the
   difference against the short measure times its prefix. The price
   is multiplied by at most $G_\gamma(z-a)$, since the prefix lies
   in $[0,1]$. [InnerSeries](../formal/InnerSeries.lean) sums the
   resulting bound with the actual weights. The same short series
   with test $H$ occurs when expanding $\mu_{J,X}^{a h_*}[H]$.
   Each full exterior arm there has mass within $\eta'$ of one.
   This costs $ZR_b A_w(a)\eta'$ after integration. The triangle
   inequality yields the boxed formula.

Only the second expansion reads a rescaled test $H$. Its bound
$ZR_b$ is valid even when $R_b=0$. The two graph-restoration
steps and all exterior moves used actual masses prior to any
conditioning.

### Scope of the result

The finite theorem entails no uniform rate by itself. It requires
spin inputs from Section 4 and concrete small charges, including
the high moments, point-terminal variation and separation estimates.
The exponential error for the growing family of bands, passage to
the required infinite-volume laws and application to conditional
tests are separate obligations. Neither the abstract recurrence nor
a check of marginal TV would give the joint conclusion above.

## 9. Eliminating the current estimates from the finite price

### The all-order marker bound with constants

[ChainPower](../formal/ChainPower.lean) defines $C_0(a,y)=G_D(a,y)$
and
$$
 C_{p+1}(a,y)=\sum_{z\in P}w_zG_D(a,z)C_p(z,y).
$$
Here $P$ is any finite mark set and $w_z\ge0$ there. The field
coefficient proof [CJNSplit](../formal/CJNSplit.lean) and labelled
path argument [ManyVisit](../formal/ManyVisit.lean) give
$$
 \sum_K W_D^{ay}(K)\left(\sum_{z\in K\cap P}w_z\right)^p
 \le (2p+1)!\, C_p(a,y).
$$
The coefficient is the total multiplicity after the weighted
summation of the marks. In particular one must not insert a further
factor of $p!$. The estimate includes repeated marks and arbitrary
nonnegative strengths, simultaneously allowing coincidences with
$a,y$.

[ChainMoment](../formal/ChainMoment.lean) proves the remaining
summations and [MarkerGrowth](../formal/MarkerGrowth.lean) applies
the coefficient theorem to the true finite Ising law. Suppose
$h\ge0$, $Q,F\ge0$,
$$
 \sum_{z\in P} w_z G_D(x,z)\le Q\quad(x\in P\cup\{a\}),
 \qquad
 \sum_y h(y)G_D(z,y)\le F\quad(z\in P).
$$
The first bound requires a shifted spin sum also at the marks.
Sum out $y$ first, retaining terminal exclusion only on the left.
Summing successive marks from right to left then costs $Q$ for
each one and $F$ once. For every integer $p\ge1$,
$$
 \mathcal W_D^{ah,\varnothing}[V^p]
 \le (2p+1)!\,Q^p F
 \le ((3p)^2 Q)^p F
 \le (Cp)^{2p}
 \qquad\big(C^2\ge9Q\max(F,1)\big).
$$
The first factorial factor is one, leaving at most $2p$ factors
of size $3p$. With $36p^2 Q\le T$ the moment price divided by
$T^{p-1}$ is at most $TF4^{-p}$. No lower bound on a depleted
spin value was used. This resolves the independent high-moment
obligation in Sections 6–8 for actual finite currents given the
two displayed spin bounds.

### Finite rows with the volume limit taken last

[AmbientLimit](../formal/AmbientLimit.lean) pads every spin pair by
zero off the free volume. For $h\ge0$ and
$\sum_y G_\gamma(y-x)h(y)=f(x)<\infty$ one has
$$
 \sum_y G_{S,\gamma}(x,y)h(y)\longrightarrow f(x)
 \qquad(S\uparrow\mathbb Z^4)
$$
by domination by that summable row. Given $o$ and fixed finite $R$,
the family consisting of $h$ and the point terminals normalised at
$o$ for sites of radius at most $R$ is finite. Thus for all large
enough free volumes the error is at most any prescribed $\kappa>0$
simultaneously at every root of radius at most $R$ and for every
member with a finite row. This is the precise meaning of
$\texttt{RowTolerance.eventually}$. The threshold volume can depend
on the fixed temperature, rules, radius and $\kappa$.

[ProfileRows](../formal/ProfileRows.lean) supplies the row part of
$\texttt{FullProfile}$ with error $\theta=\kappa+\eta$ if

* for every mark $z$ the ratio $G_\gamma(z-a)/G_\gamma(z-o)$
  is within $\eta$ of one,
* for every terminal used in each full insertion the row control
  has $|f(o)-1|+\delta\le\eta$.

In the first band no earlier insertion is available for its point
terminals. The first condition covers these explicitly. The same
ratios give $A_w(a)\le\alpha k(1+\eta)$ because the weights are
normalised at $o$.

### A sufficient numerical rate, conditional only on homogeneous spin inputs

[ChainBand](../formal/ChainBand.lean) derives the finite moment
and charge from the homogeneous weighted spin bounds.
[SpinProfile](../formal/SpinProfile.lean) requires the point and
terminal controls just stated, and at each required full insertion
an upper bound $\epsilon$ on the charge plus
$i g Q_i(F_i+\delta_i)$. This last quantity is nonnegative. The
same budget therefore applies to the full graph and every reduced
graph. The maximum of the shifted mark sum is used at all roots.

Suppose the two series have band counts at most $U-1$ and
$0\le\theta\le1$. Let $d$ bound $\theta,\epsilon$, the projection
errors $g,g'$ and $e^{-k\alpha}$ on each series.
[SeriesRate](../formal/SeriesRate.lean) gives the following
bounds directly from Section 8:
$$
 d_i\le5U^2d,\qquad D_w\le11U^2d,\qquad
 \rho,\rho'\le21U^3d,\qquad
 A_w(a)\le2U,\qquad R_b\le2 .
$$
Thus the inner-only price is at most $13U^2d$ and the joint price is
at most $(11+84+26)U^4d=121U^4d$.

[SpinGap](../formal/SpinGap.lean) proves this implication and
[CJNAnnulus](../formal/CJNAnnulus.lean) discharges the full chain
premise at every coupling profile.
The theorem $\texttt{IsingLattice.joint_annulus}$ uses
$h_*=\chi(\gamma)^{-1}$ with $G_\gamma$ summable and $\kappa>0$.
After fixing the ambient radius and terminal rules, the conclusion
holds for all sufficiently large free volumes, uniformly over
deletions and arbitrary bounded tests, whenever the two spin
profiles and the scalar rate inequalities hold there. No TV or
mixing assertion is a hypothesis. Proving those profiles with the
required rates and passing from finite volumes to arbitrary
infinite-volume outer tests remain separate tasks.

### Spin bounds for genuine translated mark sets

[CoarseSpin](../formal/CoarseSpin.lean) gives a direct version of
the lower bound for any integer cutoff $R$,
$$
 G_\gamma(x)(1+|x|)^2\log(2+|x|)\ge c\quad(|x|\le R).
$$
The input $\texttt{DP13}$ of [DPInput](../formal/DPInput.lean)
is explicit. Use its axial consequence with constant
$b'=b/(1283\beta_c)$ and
$H=\texttt{hardyConstant}(b',\texttt{initialAxis}(n_0))$.
At $r=|x|$ let $i=\lfloor\log_2(r+1)\rfloor$. Then
$4r\le8\cdot2^i\le8(r+1)$ and
$(i+1)\log2\le2\log(2+r)$. By MMS the spin at $x$ is at least
the axial value at $8\cdot2^i$. The infrared constant $C$ bounds
the axial prefix by $(i+1)C$. The axial product lower bound
therefore gives $c=H\log2/(128C)$. The proof applies at criticality
or directly at $\gamma=\beta_c-t$ provided $0<t\le\beta_c/2$ and
$3856C[32(R+1)]^2 t<1$. The latter excludes a small-exit witness
before $32(R+1)$ by the susceptibility lower bound and infrared
upper bound. It avoids differentiating a pointwise equivalent.

[BandSpin](../formal/BandSpin.lean) and
[WindowMarks](../formal/WindowMarks.lean) use
$s=S_R-S_r$ for $0\le r\le R$, $R\ge1$. The check
$$
 82 C(1+r)^2\log(2+R)\le c(1+R)^2
$$
suffices for $2S_r\le S_R$. Indeed the coarse bound implies
$c(1+R)^2\le S_R\log(2+R)$, while
$S_r\le C(1+40r(r+1))$. In particular
$2s\log(2+R)\ge c(1+R)^2$.
The check holds when $J\ge\log(2+R)$,
$328C\le cJ$, $rJ\le1+R$ and $J\le1+R$.
Writing $T_s=\texttt{Sliding.constant}$ for the proved sliding
constant, the spin sum at dilation $n\ge1$ is at most
$2n^2 T_s s$. The sum at $4R$ is therefore at most $32T_s s$.

Take the actual marks $r<|z-o|\le R$ with $w_z=1/s$, in any
finite volume containing $o+\Lambda_R$. The normalisation is
exact. The total weight is at most
$(32/c)(1+R)^2\log(2+R)$. For every $x$ in $o+\Lambda_R$ the
shifted displacement of every mark lies in $\Lambda_{2R}$.
By injectivity and the dilation bound the weighted spin sum is
at most $8T_s$. This last uniform constant, with no logarithmic
loss, is the one needed to select a moment order comparable
to the square root of the cap.

## 10. A discrete proof route for the growing comparison

The manuscript uses real logarithmic blocks. The following Lean route
changes the internal bands and the fixed constant in the cap. The
model, full-lattice terminal denominators and tested laws are unchanged.

### Relative point errors and arbitrary real tilts

[TerminalRatio](../formal/TerminalRatio.lean) uses the actual
lattice gradient with constant
$L=32\,\texttt{Sliding.unitCost}$. If $4|x|\le |z|$,
$c\le G_\gamma(z)(1+|z|)^2 U$ and
$UD|x|\le1+|z|$, then
$$
 \left|\frac{G_\gamma(z-x)}{G_\gamma(z)}-1\right|\le\frac{L}{cD}.
$$
For marks of radius at most $M$ use $U=\log(2+|z|)$ and the
hypotheses $\log(2+M)\le D$ and $D^2|x|\le|z|$.
For an arbitrarily distant point with $|z|\ge M$ and
$U=\log(2+|z|)^a$ use
$$
 \log(2+|z|)^a(1+M)\le\log(2+M)^a(1+|z|)
 \quad (0\le a\le\log(2+M)).
$$
This follows from $\log u\le u-1$ applied to the ratio of
logarithms, and $(2+|z|)/(2+M)\le(1+|z|)/(1+M)$. It suffices
that $\log(2+M)^a\le D$ and $D^2|x|\le M$.

[UniformTerminal](../formal/UniformTerminal.lean) also gives the
ordinary constant rule and the real tilted rule. For an additive
functional $l$ with $M|l(x)|\le C_0|x|$, on $D|x|\le M$ the
variation from one is at most $C_0 e^{C_0}/D$, and the local
terminal weight at most $e^{C_0}/\chi$. In particular there is
no comparison of the two denominators from above. The hypothesis
$\|\lambda\|_2 M\le C_0$ implies the sup-norm version with
$2C_0$ in dimension four by Cauchy–Schwarz.

### The actual integer mesh

Fix $K\ge1$, $D=2^K$, $k=K^3$. Choose
$$
 A=1+36Q+(\log2)^{-1},\qquad Q=8\,\texttt{Sliding.constant},
 \qquad T=AK^2,\quad \alpha=T^{-1}.
$$
The band at level $i$ has inner cut $x=D^{4i}m$,
detector $Dx$, marks $D^2x<|z-o|\le D^3x$ and outer cut $D^4x$.
All choices are integers. The second mesh begins at
$n=D^{4k}m$ with the same parameters. The room condition
$D^{8k+2}m\le M$ leaves $D^2$ between the last outer cut and the
tested exterior. In the second series the root may be any mark
of the first, or any $b$ with $|b-o|\le n$. A label from any
later band has radius at least $D^2$ times the shifted root radius
of the current band.

[Grid](../formal/Grid.lean) checks every scale and constructs
the actual weights of Section 9. Its central discard test uses
$J=D$ in that section. The requirement $328C\le cD$ holds
eventually, with $C$ the critical infrared constant and $c$
the coarse lower constant. [GridProfile](../formal/GridProfile.lean)
constructs every terminal profile, using the same $\eta$ at
all roots. [GridPlan](../formal/GridPlan.lean) selects the two
series before any depleted graph and
[GridComparison](../formal/GridComparison.lean) supplies the
resulting uniform eventual finite comparison. Restricting the
inner test or taking a more distant exterior preserves the
comparison. The latter module also specialises to the ordinary
joint law at root zero used by the Palm analysis.

### Why exponential accuracy survives

Suppose $(1+\log(2+M))^{16}\le D$ and $HM^2\le P$ with $H$
the local bound on a single endpoint weight.
For an inner radius $x>0$ and $Dx\le y\le M$ the product of
the two eighth powers of the logarithms is at most $D$.
[GridSeparation](../formal/GridSeparation.lean) thus bounds the
gap cost by $N/D$ where $N=\texttt{neutralFactor}(B,C)$.
Write $E=\texttt{hitExitFactor}(B,C)$ and
$W=\texttt{windowFactor}(B)$, with $B$ the tail envelope
constant. The cost of an exit including the entire marked
weight is at most $256E/(cD)$, the return at most
$288WC/D$, and the nearby endpoints at most $241CP/D$.
These estimates use $1+\eta\le2$. The exit price uses
the ninth combined logarithmic power after summing the marks.

[GridPrices](../formal/GridPrices.lean) bounds the total
single-step price through replacement of the earlier supplements
by
$$
 2T4^{-K}+\frac{1}{D}\left[
 5\frac{256E}{c}+2TN+
 4Q(241CP+288WC+4N)+2kNQ\right].
$$
Here the moment order is $K$, with $36K^2Q\le T$.
By [GridDecay](../formal/GridDecay.lean) and
[GridArithmetic](../formal/GridArithmetic.lean) this is at most
$d=e^{-K/A}$ for all large $K$, simultaneously for all the
radii in both meshes. The threshold depends only on the displayed
fixed constants. This follows termwise by polynomial growth
times a geometric ratio strictly below one, since
$e^{-1/A}>1/2$. Also $N/D\le d$ and
$L/(cD)\le d/2$. Take $\kappa=\eta=d/2$,
$\epsilon=d$, $U=K^3+1$. Then $e^{-k\alpha}=d$ exactly.
The resulting error from Section 9 is at most
$121(K^3+1)^4 d\le e^{-K/(2A)}$ for all large $K$.

[GridThermal](../formal/GridThermal.lean) obtains the actual
near-critical estimates from $\texttt{DP13}$, using the
coarse-spin cutoff of Section 9 at $M$. It also proves
$M^2\le\chi(\beta_c-t)$ in this regime, so $P=1$ works for
the ordinary rule and $P=e^{C_0}$ for the tilt.
[GridGap](../formal/GridGap.lean) verifies that taking
$K=\lfloor\delta^{1/4}/8\rfloor$ fits the two meshes for
$\delta/2\le\log(M/m)$, and then
$e^{-K/(2A)}\le e^{-\delta^{1/4}/(32A)}$ for
$\delta^{1/4}\ge16$. For any fixed exponent $\epsilon>0$ and
constant $a>0$, the condition
$(\log M)^\epsilon\le a\delta$ implies that $K$ eventually
exceeds every fixed threshold and that $D$ dominates every
fixed power of $1+\log(2+M)$. This is precisely where the
uniform lower bound on the logarithmic gap enters.

At this checkpoint the remaining assembly is the theorem with
the paper's logarithmic gap and terminal classes, the ordinary
Palm projection, and passage to outer observations beyond fixed
finite cylinders. The discrete calculation is an implication of
the named spin theorem DP13. It does not formally prove that
published input or the susceptibility conjecture.

## 11. Uniform logarithmic scale theorem and Palm transfer

[GridFit](../formal/GridFit.lean) takes
$\delta=\min(\log M-\log m,(\log M)/2)$, $K$ as above,
and replaces $m$ internally by $\max(m,m_0)$ if needed. For
$\log M\ge 2\log m_0$ this retains at least $\delta/2$
of logarithmic room and all observations from the original
window. The threshold in $\log M$ is chosen before $t,m,M,o$
and the tested modifications. In particular
[GridPalm](../formal/GridPalm.lean) obtains the infinite
ordinary Palm comparison on all finite windows from the
uniform finite equality with its estimated error. The Lean
input to the later Palm projection is
`Grid.exp_arm dp_lattice dpStart_pos dpConstant_pos`. The three
spin arguments are now theorems in [DPLattice](../formal/DPLattice.lean),
so no spin estimate is left as a premise at this application.

[GridTerminal](../formal/GridTerminal.lean) verifies all three
terminal rules with common $P=e^{C_0}$. The tilt uses an additive
real functional $l$ with $|l(z)|M\le C_0|z|_\infty$ and summable
tilted spin mass. The fixed point may be arbitrarily distant.
It requires the actual lower bound on its two-point function.
No count on the number of removed bonds enters. For a second
root at distance at most $n$ obeying
$\log M-\log(1+n)\ge c_2\delta$, increasing the inner radius
once more to $\max(m,n)$ retains a fraction $\min(1,c_2)$ of
$\delta$. The admissible constant $a$ in Section 10 becomes
$a/\min(1,c_2)$.

[GridTransmission](../formal/GridTransmission.lean) supplies a
single $J_0$ for any $a,\epsilon,c_0,c_2>0$ and $C_0\ge0$.
For all sufficiently small $t>0$, $\gamma=\beta_c-t$ and
$1\le m<M\le 1/(\sqrt{t}\,T^4)$ satisfying
$J_0\le\log M$ and $(\log M)^\epsilon\le a\delta$, the full
finite comparison in Section 10 holds at cost
$$
 Z\exp\left(-\frac{\min(1,c_2)^{1/4}}{32A}\delta^{1/4}\right)
$$
for each bound $Z$ on the absolute joint test. The theorem
`Grid.transmission` uses no analytical premise apart from these
parameter, terminal and scale restrictions. Its conclusion
`Grid.Comparison` quantifies over all sufficiently large free
finite volumes after the parameters are fixed. The quantifiers
over the common test and the two-sided reductions are inside
the volume quantifier. The cuts at this step refer to the first
endpoint of the oriented representative of each bond. Remaining
tasks for the paper formulation are passage to all measurable
tests of arbitrary reduced infinite laws and the one-step margin
for incident bonds. These distinctions matter for an exterior
deletion that has infinitely many bonds.

## 12. Full measurable transmission theorem

[GridPaper](../formal/GridPaper.lean) now assembles
`IsingLattice.Grid.paper_gap`, the claim of
[Theorem gap](../proofs/mixing.tex) for the original lattice at
$\gamma=\beta_c-t$. Fix $d,\epsilon,c_0,c_2>0$ and $C_0\ge0$.
There are $c>0$ and $C\ge1$ such that for every sufficiently small
$t>0$, all real $2\le r<N\le\rho_2(t)$ with
$\delta=\min\{\log(N/r),\tfrac12\log N\}\ge d(\log N)^\epsilon$,
all centres $o$, roots $|a-o|\le r$ and
$b=o$ or $\log(N/(1+|b-o|))\ge c_2\delta$, the following holds.
Take any terminal rule of the paper centred at $o$, inner and outer
strength profiles $J,L$ and deleted-site masks $X,Y$ as specified
below. Write $D=\min(J,L)$ pointwise and use the sign convention
$\Psi(y,u,v)$ for an arbitrary joint test of the actual terminal
site, the inside of $u$ and the exterior of $v$. If $|\Psi|\le Z$,
then
$$
\left|\int \Psi(y,n,n)\,d\mathcal W_{D,X\cup Y}^{a h}(y,n)
-\int \Psi(y,u,v)\,d\big(
\mathcal W_{J,X}^{a *}\otimes \mathcal W_{L,Y}^{b h}
\big)((x,u),(y,v))\right|
\le Z C e^{-c\delta^{1/4}} .
$$
The ignored variable $x$ is the first terminal on the product side.
The measured quantity is an absolute mass difference. This is the
TV convention of the manuscript at $Z=1$, including endpoints and
vanishing source rows. No disconnection cost can be divided out of
this bound without further work.

### Infinite law and convergence

[ModifiedMeasure](../formal/ModifiedMeasure.lean) turns the
[inhomogeneous finite tests](../formal/FiniteModification.lean)
into the unique projective limit `Cylinder.Modified.current` on
the full count space. A count $n$ on a finite edge window $H$
has density proportional to its actual factorial weight times
the exterior free spin mass of $A+\partial n$, with the denominator
computed using $A=0$. This works at zero strengths. The total
mass is the free spin correlation, and constant profiles recover
the existing lattice current measure by uniqueness.

[WeightedCurrent](../formal/WeightedCurrent.lean) defines
`Cylinder.Modified.terminal` on pairs (site, counts) as the sum
over $y$ of that source mass times the fixed weight $h(y)$.
The weight vanishes when either $a$ or $y$ belongs to the mask,
including $a=y$. The dominating series at root $a$ is
$\sum_y G_\gamma(y-a) h(y)$ times the absolute test bound.
This remains valid for volume-dependent cylinder tests converging
pointwise. [TerminalProduct](../formal/TerminalProduct.lean)
therefore passes to the product by first taking the outer
integral as the varying test in the inner one. It also transfers
the source masks between the two finite graph representations,
checking the zero contribution of sites outside the volume.

[GridMeasure](../formal/GridMeasure.lean) passes the comparison
through the finite restrictions. [TerminalTV](../formal/TerminalTV.lean)
preserves the precise estimate on all signed measurable functions.
For a continuous bounded test, fill the unseen counts by zero and
take the directed limit in finite edge windows. This converges
pointwise, hence in both integrals. For an arbitrary bounded
measurable test, approximate in $L^1(\mu+\nu)$ by bounded continuous
functions and clip at $[-Z,Z]$. Clipping decreases the pointwise
error. This simultaneously controls both integrals, with no factor
two in the conclusion. [GridJoint](../formal/GridJoint.lean)
uses the common space (site, counts), carrying the first counts on
the inner edges and the second counts on the outer edges, and
zero elsewhere. Only the diagonal restriction of the joint test
needs to be measurable, since the joint test is its composition
with this measurable insertion.

### Exact geometric and terminal hypotheses

[GridIncident](../formal/GridIncident.lean) takes $0\le J,L\le\gamma$.
The profile $J$ agrees with $\gamma$ on every edge with both ends
outside the inner box, and $L$ on every edge with both ends inside
the outer box. The masks are subsets of their respective regions.
They may suppress further terminal labels. For an actual site deletion
set the incident strengths to zero as well. Each edge changes the
height by at most one, so the enlarged left-endpoint comparison
at $\lfloor r\rfloor+1$ and $\lfloor N\rfloor-1$ covers all changes.
Actual tests use the smaller disjoint sets with both endpoints
on the prescribed side, including for coincident integer parts.

[GridRules](../formal/GridRules.lean) uses the Euclidean norm of a
four-vector $v$ and the additive map $z\mapsto\sum_i v_i z_i$.
The summability and $\|v\|_2N\le C_0$ conditions are exactly
those stated. The factor eight in the internal $C_0$ covers norm
conversion and rounding of the radius. A fixed label $y$ is subject
to the stated power and logarithm bound at $y-o$.
[TerminalDraw](../formal/TerminalDraw.lean) and
[GridDraw](../formal/GridDraw.lean) identify the unreduced
probabilities with both the old starred current and the fixed-pair
law. [GridInner](../formal/GridInner.lean) extracts the inner
marginal at $a=o$ for use with the inverse-intersection estimates.
At $a\ne o$ its raw statement retains the absolute row weights.

[GridSmall](../formal/GridSmall.lean) controls the bounded range
of $\log N$. In particular, for $|a-o|\le R$ the fixed-label ratio
is at most $1/G_\gamma(a-o)$ by Griffiths, uniformly even as the
label goes to infinity. The axial lower theorem bounds this by
the reciprocal of the positive spin mass at $\beta_c/2$ and axial
distance $\max(8,4R)$. [GridMargins](../formal/GridMargins.lean)
and [GridReal](../formal/GridReal.lean) absorb all rounding losses
and remove the large-log restriction. At large scales the logarithmic
loss is at most $2\log 4$, leaving at least half the gap. The
threshold depends on the fixed parameters alone. All named modules
passed direct Lean and their pinned Lake builds. A separate local
audit of the full type and transitive axioms of `Grid.paper_gap`
reported only `propext`, `Classical.choice` and `Quot.sound`. This
is a theorem about raw weighted current comparisons. Its applications
to disconnection-conditioned products still require their own error
budgets.

## 13. Tested disconnection with two actual sets of holes

### Choosing physical windows

Write $R_a=\lfloor\exp(T(t)/2-aT(t)^{1/100})\rfloor$.
[NarrowGrid](../formal/NarrowGrid.lean) proves that when $0<a<b$
the grid fits between $R_b$ and $R_a$ with error $T(t)^{-P}$ for
every fixed $P\in\mathbb N$. The cutoff at the original deficit $t$
continues to hold for all $0<s\le t$, since that condition is linear
in the deficit once the radii are fixed. The law and its terminal
weights are evaluated at $\gamma=\beta_c-s$.

[WindowGrid](../formal/WindowGrid.lean) applies this at $s=t$ to
the three two-cut tests with the following offsets.
The short inner observation is at 400, the first product separates
340 from 330, the first detector uses $(320,310,300,290)$, the second
product separates 290 from 280, the next detector uses
$(270,260,250,240)$, and the third product separates 240 from 230.
Detector entries are $(m,l,M,R)$ and their interior sections are
$2l,\lfloor M/2\rfloor$. Consecutive detector radii have ratio at
least $T(t)^{50}$. The final radius obeys $R_{230}^2T(t)^{40}\le
\chi(\beta_c-t)$ by comparison with the cutoff at $R_{115}$. For
every initial point in the $R_{340}$ box the exterior reference is
at zero. The error per product is $T(t)^{-36}$.

### Transferring the price before conditioning

[PriceFactor](../formal/PriceFactor.lean) and
[GestFactor](../formal/GestFactor.lean) compare the mass of the
intersection of local disconnection with failure of the exterior
detector. The test may use both colours. For one frozen colour it
is a product of a local test and an exterior test on the other.
The first error is multiplied by the total second row mass. The
remaining error is multiplied by the product of the masses of the
two independent replacement rows for the first colour. All three
bounds are one, including after the deletions. The final product
has the local disconnection mass intact. No division by a source
correlation or by a previous survival probability has occurred.

Concretely, $X$ is an arbitrary subset of the $R_{385}$ box and
$W$ is any set outside the $R_{330}$ box. The four roots have
radius at most $R_{350}$. In the full experiment the sites in
$X\cup W$ are erased, in the inner one only $X$, and in the
exterior one only $W$. The incident strength at zero is $u\in
[0,\gamma]$ in the full and inner experiments and $\gamma$ in
the exterior experiment. The common terminal denominator remains
$\chi(\gamma)$. Masks suppress either endpoint in the erased set.
The grid lies between $R_{340}$ and $R_{335}$ and the test scales
satisfy $d\le R_{395}$ and $C.m\ge R_{320}$. The finite volume
threshold for each $t,s$ works for every such choice, with
error at most $2T(t)^{-P}$. [GestExterior](../formal/GestExterior.lean)
defines the resulting exterior factor and proves it belongs to $[0,1]$.

[GestDensity](../formal/GestDensity.lean) checks integrability of the
actual two-colour indicator under the interpolation. The constant
profile at strength $\gamma$ dominates the unnormalised pair series
at every $u$. The positive vacuum partitions vary continuously.
This argument applies without assuming the test is determined by
the total counts. The two weights are equal, so the two assignments
give twice the same integrand. Its magnitude after summing the at
most eight incident edges is at most 16.
[GestIntegral](../formal/GestIntegral.lean) proves the uniform bound
$$
 \left|\int_0^\gamma D_{\rm restricted}(u)\,du
       - U_{\rm finite}(\gamma,X,d)\,
          E_{\rm exterior}(\gamma,W,a',b',C)\right|
 \le 32\gamma\, T(t)^{-P}.
$$
The isolated diagonal from differentiating the deletion price belongs
to the separate identity for the full charge. The displayed bound
controls the restricted detector term only. Returning to the original
disconnection needs the two detector inequalities and the earlier
annular loss. Replacing $W$ by another random set and taking the
volume limit require separate arguments. All seven modules passed
their pinned builds and local type and transitive axiom checks.
