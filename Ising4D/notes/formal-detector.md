# Two cuts for an endpoint difference

The target is [eq:covtrans followed by eq:TVwave](../proofs/endpoint.tex). [The scalar route](capped-endpoint.tex) uses the same estimates for one capped test. Both require a factor of the early disconnection **and** a second-order error after it. The exact finite results below make each loss visible. No statement here proves the required rates on $\mathbb Z^4$.

## Pointwise geometry

[Detector.lean](../formal/Detector.lean) uses an arbitrary graph `G` with integer heights `r` of its vertices. `Height G r` requires both inequalities $r(u)\le r(v)+1$ and $r(v)\le r(u)+1$ on every bond. In a box of the lattice use the supremum norm about the chosen centre. Joins in a current use positive counts. Edges in a forbidden set cannot be used. Thus `above R` forbids edges with either endpoint above $R$, `below m` those with either endpoint below $m$, and `belt m R` their union.

A `Cut` consists of $m<l\le u\le v\le M\le R$. The extra parameters $u,v$ specify the cross sections inside the middle annulus $[l,M]$. For `lem:neutral` take $u=2l$ and $v=\lfloor M/2\rfloor$. Let $n,k$ be the two currents, $a,b$ their respective roots and $N=n+k$.

* `Arms C n` consists of vertices of height $m$ joined in $n$ to height $l$ by a path in $[m,l]$. The two radial truncations are proved by `hit_upper` and `hit_lower`. Paths can be restricted to their local component by `joins_within_localCluster`.
* `Exterior C n k` is $O$. It requires a path in $N$ above or at $m$ between the two respective arm sets. `Capped C R' n k` is $O'$ with this connecting path restricted to $[m,R']$.
* `Direct C a n` requires every vertex of height in $[l,M]$ connected in $n$ to $a$ to be connected within $R$. `Clear C a b n k` requires **each** component of $N$ in $[l,M]$ meeting $u$ and $v$ to touch the full single component of $a$ in $n$ or of $b$ in $k$. `Stray C a n` is the existence of an arm in $n$ outside the single component of $a$. Its definition also makes sense if the terminal repeats $a$.

With $a,b$ of height at most $m$, `first_cut` proves $(A_R\setminus A_\infty)\subset O$ when both Direct conditions and Clear hold at $C$. Here $A_R$ is separation in the sum through height $R$. With a second cut $D$ satisfying $l_C\le m_D$, `second_cut` proves $(O\setminus O')\subset O''$ when the same three conditions hold at $D$. Here $O'$ uses $R_D$, and $O''$ is `Exterior D`. Finally `false_positive` gives $A_\infty\cap O$ contained in the union of the two Stray events at $C$.

The proof of the two inclusions avoids choosing a unique crossing. Start with the set reachable from one side inside the cut wall. If reachability changes when the wall is removed, there are points $x,y$ of height at most $m$ with different local reachability which are joined in the exterior. Indeed, otherwise closing the inner reachable points under exterior paths gives a set closed under all allowed edges. An edge leaving the exterior region has both endpoints at most $m$ by the height condition. This would contradict the new connection. From each of $x,y$ a path in the exterior then reaches the wall, since an exterior component confined below it would already connect the two points locally. Clear and Direct attach the two points to opposite single-colour arms. In the second application the original sides are themselves the two earlier arm sets. Truncating a path towards a root at the earlier height gives the required attachment within the old exterior. These are the two uses of the same argument in `detect_passage`.

## Actual exceptional masses

[Stray.lean](../formal/Stray.lean) proves the conditional law needed for a stray arm with **no division**. For every specified set $K$, write $C_a(n)$ for the full component of $a$ in one current, $W_J^{ax}$ for current mass divided by the sourceless partition function, and $J-K$ for the graph with incident strengths set to zero. For bounded signed $F$ of counts on edges entirely outside $K$, `single_exterior_resample` gives
\[
 W_J^{ax}[\mathbf1_{C_a(n)=K}F(n)] =
 W_J^{ax}[C_a(n)=K]\,W_{J-K}^{0}[F].
\]
Pair $n$ with an independent sourceless current on $J-K$. The coloured cluster event agrees on supported pairs with the uncoloured total event that the component of $a$ is $K$. Its source labels $a,x$ lie in $K$. Toggle **all** units off $K$, fixing every incident count. This toggle has empty boundary because $K$ is closed and contains both source labels. All exchanged couplings agree. Summation with the factorial weights gives the formula, including cases of zero mass.

On $C_a(n)=K$, a stray arm persists after deleting $K$. For $4m\le l$, `arm_sections` extracts its subpath from $2m$ to $\lfloor l/2\rfloor$. Add a second sourceless current **on $J-K$** and count components in $[m,l]$ meeting these two sections. This expected count is `offCost`. The sections lie away from the boundaries, as needed for the short-path bounds. `stray_bound` gives
\[
 W_J^{ax}[\mathrm{Stray}] \le G_J(a,x)\delta_a
 \quad\text{whenever }\ \mathrm{offCost}(J-K)\le\delta_a\quad
 \text{for every }K.
\]
`not_clear_count` bounds the indicator of a failure of Clear by the corresponding `neutralCount` in $[l,M]$ with the original two colours. This holds even for a repeated pair since a vacuous source pair creates no avoidance constraint in `neutralCount`. These two uses of neutral counts concern different graphs.

[TwoCut.lean](../formal/TwoCut.lean) combines the fixed-label estimates in `pairEvent_bad`. The event $B$ includes the two Stray events at $C$, failures of Direct for each colour at either cut, and both failures of Clear. Write $d(a,x)$ for the $ax$ mass of the union of its two Direct failures and $N_C,N_D$ for the two expected middle neutral counts in source **mass**. For terminals $x,y$ the upper bound is
\[
 G_J(a,x)G_J(b,y)(\delta_a+\delta_b)
  + d(a,x)G_J(b,y)+G_J(a,x)d(b,y)+N_C+N_D .
\]
Thus no division by a correlation on an arbitrary graph is needed. In the application one needs the single-source `cor:detnear` estimate on $M_C,R_C$ and $M_D,R_D$ and the `lem:neutral` estimate on both kinds of annuli. When using `cor:detnear` discard weighted terminals of height at most $4R_D$ and charge the discarded mass separately. All pairs with terminals still present are allowed in the exact identities. Isolating a vertex does not discard a designated terminal. For a graph with missing vertices take the vertex type of the remaining graph and retain the original external weight.

## Losses and centring

The finite vertex type now has a linear order to support the charge decomposition, and an injection $\iota$ into any additive commutative group. Write
\[
 W[H]=w^2\sum_{x,y} W_{J,J}^{ax,by}[H],\quad
 F=f(\iota x-\iota y),\quad |f|\le1,\quad
 M_0=W[1],\quad Z(P)=M_0 W[F\mathbf1_P]-W[F]W[P].
\]
The weight $w$ is fixed, equal to $1/\chi$ for the lattice comparison. It is never recomputed at the finite boundary. `massAt`, `signal` and `cov` evaluate $W[P]$, $W[F\mathbf1_P]$ and $Z(P)$, respectively. `cov_apart` identifies $Z(A_\infty)$ exactly with the difference of products in [Endpoint.lean](../formal/Endpoint.lean). In particular $M_0$ is allowed to differ from one or vanish.

Let $L\supset A_{R_C}$ be the early event, $D_0=L\setminus A_{R_C}$ and $p$ the predicted early mass. `indicator_balance` proves
\[
 \left|\mathbf1_{A_\infty}-\mathbf1_{L\cap O^c}
                   +\mathbf1_{D_0\cap (O')^c}\right|
       \le \mathbf1_B+\mathbf1_{D_0\cap O''}.
\]
The second term on the right is joint. Dropping either factor generally loses one power of the small parameter. `cut_covariance` applies this to the test $M_0 F-W[F]$, bounded by $2M_0$. Put $P=W[D_0]W[O'']$. Then $|Z(A_\infty)+p Z(O)|\le\mathrm{cutError}$, where
\[
 \mathrm{cutError} =
 2M_0\left(W[B]+P+|W[D_0\cap O'']-P|\right)
 + |Z(L\cap O^c)-p Z(O^c)| + |Z(D_0\cap (O')^c)|.
\]
For $M_0\le1$ and $p,\epsilon\ge0$, `cutError_bound` gives $8p\epsilon^2$ when $W[D_0]\le p\epsilon$, $W[O'']\le\epsilon$, and $W[B]$ and each of the three absolute differences are at most $p\epsilon^2$.

Use roots $a,b$ in law 1 and $c,d$ in law 2. Both laws have the same cuts, with all roots of height at most $m_C$. Use $L=A_s$, $s\le R_C$, and $p=W_1[A_s]$ in law 1. Use $L$ certain and $p_2=1$ in law 2. `two_cut` gives
\[
 |Z_1(A_\infty)|\le \mathrm{cutError}_1+
 p\left(|Z_1(O)-Z_2(O)|+\mathrm{cutError}_2+|Z_2(A_\infty)|\right).
\]
`two_cut_defect` substitutes [`current_defect`](../formal/Endpoint.lean), including its pointwise nonnegative terminal upper bound with discarded labels, its separately integrated lower bound on `siteMass`, and the reference shift and free-boundary costs. The general `two_cut` can also use a separately proved far bound just for one specified cap. If the two cut errors meet the preceding bounds, the root-move and far errors are each at most $\epsilon^2$, and only now $p\le K W_1[A_\infty]$, `wave_bound` yields $18 K W_1[A_\infty]\epsilon^2$. There is no assumption of independence after conditioning on disconnection.

## Use sites and scope

For the paper $T/2=j+400H$, $H=j^{1/100}$, $s=r_{-4}$, with $r_i=\exp(j+iH)$. Law 1 has adjacent roots and law 2 has opposite roots at $\lfloor r_{50}\rfloor e_2$ and its negative. Use integer parts.

| Quantity | Radii and estimate needed |
| --- | --- |
| $W_1[D_0]$, $p$ | `eq:qnarrow` gives $p-q=O(qH/T)$ and $p\asymp q$. |
| $W_2[D_0]$ | The total far connection mass is $O(H/T)$ from the untested charge upper bound. |
| $C$, $D$ | Heights $(m,l,M,R)$ at offsets $(80,85,90,95)$ and $(110,115,120,125)$. Use the two interior sections above. |
| $W_i[O'']$ | Move both roots at $r_{60},r_{105}$ to the second law. There a false positive costs two Stray events at $D$. The far connection upper bound suffices. |
| $W_i[D_0\cap O'']-P$ | Product comparison at $R_C,r_{105}$ for a local loss and an exterior detector. |
| $Z_i(D_0\cap(O')^c)$ | Local through $R_D$ against a centred endpoint test read beyond $r_{150}$. |
| $Z_1(L\cap O^c)-p Z_1(O^c)$ | Product comparison at $2r,r_{70}$ against the joint exterior test, which keeps the detector and the endpoint label. In law 2 the difference vanishes identically. |
| $Z_1(O)-Z_2(O)$ | Root move at $r_{60},r_{70}$ for the joint detector and test as well as each centring factor. |
| $Z_2(A_\infty)$ | The two-sided charge comparison after summation over the marked sites, with the earlier factor $w_{j'}(t)/B$ in the lower bound. |

Take $\epsilon$ a fixed sufficiently large multiple of $H/T$. Absolute errors from transmission, crossings and label recovery must be $o(p\epsilon^2)$ where the earlier survival is present. The coarse lower bound $q\gtrsim T^{-1}$ makes fixed superpolynomial errors sufficient. In a finite graph, raw comparisons with products of marginals also see the missing total mass. Those errors cannot be set to zero without controlling the free boundary.

`lake build Ising4D.formal.TwoCut` builds the three files described here with the pinned Lean 4.19.0 project. Direct inspections of types, definitions and transitive axioms covered 45 public theorems and 30 definitions, abbreviations and structures in these files, observing only subsets of `propext`, `Classical.choice` and `Quot.sound`. These checks do not supply the analytic inequalities in the table, nor the passage to infinite volume.

## From counts to the tested covariances

[ReadLabel.lean](../formal/ReadLabel.lean), [CountMix.lean](../formal/CountMix.lean) and [CutMix.lean](../formal/CutMix.lean) reduce all three mixing errors and the joint change of roots to tests on counts. The following statements all use the same finite graph and full terminal weight $w$.

### Visible and missing labels

For a single current with boundary $ax$ and $r(a)\le N$, `label_source` proves that `label` is `some x` if $r(x)>N+1$, and `none` otherwise. A repeated pair has no odd vertex and is included in the second case. For any count vector the selection depends only on edges with **both** endpoints outside height $N$. In fact every incident edge of a vertex of height $>N+1$ has that property. `label_uses` uses the one-step bound on height here. Off the prescribed source support the value is arbitrary but fixed.

`readTest` evaluates $f(\iota x-\iota y)$ when both labels are visible and gives zero otherwise. `Uses` means equality of the test upon keeping all counts in each colour on the prescribed bonds fixed. `uses_exterior`, `uses_capped`, `uses_local` and `masked_uses` discharge this condition for the actual events and the joint exterior test $\mathbf1_Q f$. The cutoff for an exterior detector is strictly below its starting radius $m$. The local event $O'$ uses $R_D\ge l_C$.

`draw` integrates a test reading only the two currents. `masked_exact` identifies its value on the masked test with the original terminal sum restricted to the visible pairs. For arbitrary $P$ in the two currents, `signal_read` gives
\[
 \big|W[\mathbf1_P F]-W[\mathbf1_P\,\mathrm{readTest}]\big|
 \le \ell(N) =
 w^2\!\sum_{r(x)\le N+1\ \text{or}\ r(y)\le N+1} G_J(a,x)G_J(b,y).
\]
No probability of $P$ has been inverted. `unread_bound` bounds $\ell(N)$ by the two near rows times the opposite full rows, added together. In the lattice use $w=1/\chi$ and roots in $\Lambda_N$. The preliminary inverse-square bound and summation in a ball of radius $2N+1$ around either root give $\ell(N)\lesssim(N+1)^2/\chi$.

### Quantifiers of the sufficient count comparison

Let $E_a$ denote the single-current integral `singleDraw`, equal to `terminalObserve` with no deleted vertices and constant terminal weight $w$. Put $m_a=E_a[1]$. Assume $0\le w$ and $m_a\le1$ for each root used. For a finite free graph with $wG_J(a,x)\le\pi(\iota x-\iota a)$, $\pi$ a probability on the group, `row_le_one` gives this last inequality even when the embedded graph omits many vertices.

`OneProduct` at $s,N$ and reference root $z$ requires, uniformly for every $|U|,|H|\le1$ reading respectively the single counts inside $\Lambda_s$ and outside $\Lambda_N$,
\[
 |E_a[UH]-E_a[U]E_z[H]|\le\delta.
\]
This is a sufficient specialisation of `eq:gap` for the full, weighted-terminal application here. Obtaining a finite-volume comparison with these raw finite marginals is a separate obligation. Taking $U=1$ costs $\delta+1-m_a$ for `OneMove`. Putting this back costs $2\delta+1-m_a$ for `OneMix` using both original marginals. `OneMove.via` telescopes two such comparisons through a common reference root. The extra $1-m_a$ is explicit because the raw row can be strictly less than one.

`pair_mix` proves `PairMix` with the two single-colour errors added. Each inner or exterior test of the two colours can be arbitrary, including a single event about paths in their sum. Fix one colour and apply the product comparison to the slices in the second. Then apply the comparison in the first to the two separately averaged functions. `pair_move` gives the corresponding two-colour root move. This reduction concerns products between the two spatial regions. It does not justify joint total variation for a general test of both regions.

### Costs used in `cutError_of_mix`

Write $\Delta$ for the stated two-colour error. With $M_0\le1$, the resulting bounds are as follows.

* For $P$ inner and $Q$ exterior, the count covariance error $|W[P\cap Q]-W[P]W[Q]|$ is at most $\Delta$. For the signed signal $F$ the error is at most $\Delta+2\ell(N)$, paying separately for the two signal approximations. Hence `PairMix.covariances` gives $|Z(P\cap Q)-W[P]Z(Q)|\le2(\Delta+\ell(N))$. Setting $Q$ certain gives `PairMix.local_cov`.
* For two root pairs and the same exterior test, `PairMove.covariances` gives $|Z_1(Q)-Z_2(Q)|\le4\Delta+2(\ell_1(N)+\ell_2(N))$. This accounts for all centring factors. `exterior_cov_move` applies it to $Q=O$.
* In `cutError_of_mix` choose early support $2r$ and exterior heights $N_1=r_{70}$, $N_2=r_{105}$, $N_3=r_{150}$ from the table. The required bounds are $2(\Delta_1+\ell(N_1))\le p\epsilon^2$, $\Delta_2\le p\epsilon^2$, $2(\Delta_3+\ell(N_3))\le p\epsilon^2$. The first is omitted if $L$ is certain and $p=1$. In addition to the count estimates one must still bound $W[B]$, $W[D_0]$ and $W[O'']$ as specified above. No conditional mixing estimate on the event $L$ is used.

`lake build Ising4D.formal.CutMix` builds these additional files. Inspection of 54 public theorem types and 16 definitions in the three files gave only subsets of `propext`, `Classical.choice` and `Quot.sound`. The radii, smallness of the single-current count errors, and passage between finite and infinite volume require separate mathematical arguments.
