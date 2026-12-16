# The surviving mass at an ordered contact

This audit concerns [charges](../proofs/charges.tex), [comparison](../proofs/comparison.tex) and [narrow](../proofs/narrow.tex), starting from the TeX at `b8b55c9`. It includes an [exact adaptive switch](../proofs/adaptive.tex) and a replacement for the remote source comparison in [survival-bridge.tex](survival-bridge.tex). This is an internal analytical check. There is no claim of specialist review or Lean certification.

## Result and dependencies

**Conditional conclusion.** The cutoff and matching argument can be reconstructed with the displayed powers of $B$ and $H/T$. The susceptible points are the joint comparison at the mark, the domain left for the second pair, and the order of removing the cap on a random sum. The finite identities below and the exchange on a fixed total are exact. Their small error bounds use the indicated inputs.

* Use the zero-field free-box current representation, Griffiths, the one-visit identity, the deletion bound before summing sites, the chain bound for every fixed number of visits, and the coarse spin estimates through (in manuscript labels) `eq:temperatureG`. In particular $c\log T\le B\le CT$, $q\ge c/B$, $\chi\ge 1/(8t)$, and $L_*\le Ct^{-1/2}T$. All asymptotic assertions below are for this model.
* Use `lem:hitexit`, `lem:neutral`, `cor:detnear`, `lem:partgap` on the domains specified below, including uniformly over the values of the remaining couplings. Use `thm:gap` for the joint law and its consequences `eq:bettercov` and `eq:betterend`. An estimate for each marginal alone would leave a gap in the marked comparison. The use of `lem:tempTV` is confined to the critical transfer.
* For these three sections it suffices that under **four independent full weighted arms**, with the pairs grouped as in `lem:invlocal`, the reciprocal of the intersection size in a box of radius $m=r^{1/100}$ has mean at most $C/B$. This follows from that lemma with $s=r^{1/5},\ \delta=1/20$, since $s\le \rho$ and $B_s\asymp B$ by the sliding bound. Also $g\le\mathbb E(1/X)\le\mathbb E(1/X_{\rm loc})\le C/B$ by the hit inequality and rerooting below. The precise Gamma limit and the asymptotic of the **visit** bubble relative to the spin bubble are unnecessary as inputs here. The higher inverse moment has a separate role in [rates](../proofs/rates.tex). If the local first moment has no proof, every $1/B$ gained from a reciprocal below remains open.

The window is $H=j^{1/100}$, $r_i=\exp(j+iH)$, $r=r_0$, $j+300H\le T/2\le 2j$ as $j\to\infty$. A fixed $O(H)$ extension of the right edge is allowed. A star means the measure with constant terminal weight $1/\chi$ on **every** domain. A deterministic $Y$ has weight $\mathbf 1_Y/G(Y)$ with the full-lattice denominator at zero. The deterministic endpoints of the marked comparison satisfy $r_{20}\le |Y|\le t^{-1/2}j^{C_0}$ and $G(Y)\ge j^{-C_0}\langle Y\rangle^{-2}$, for fixed $C_0$, with $\langle u\rangle=1+|u|$. The usual shorter range in the paper follows from the coarse lower bound. In parts (i) and (ii) they have mutual distances at least $r_{20}$. If at least two are deterministic, every finite boundary radius of the mark region is at most $r_{10}$. No pairwise separation is needed for part (iii). Small errors $\mathcal E$ have absolute value $O_A(j^{-A})$ for each fixed $A$, uniformly in the indicated domains, radii with fixed positive log-gap constants, and terminals with fixed parameters. Constants may depend on these fixed parameters and on the bound on the number of radial ranges.

## 1. Finite identities and the distinction between a cluster and its paths

Write $W_D^{aX}$ for the unnormalised supplemented mass on **pairs of currents**, or its pushforward to the component $K$ of $a$ when only $K$ is read. Its mass is $G_D(a,h^X)$, including the full terminal weight. Each current has one factor $1/Z_D^\varnothing$. In a formula using $W_D$, a local component means the sites reached by paths inside the prescribed box in the actual sum of the two currents. Such data do not in general follow from the set $K$ alone. All formulas can first be applied with fixed endpoints before taking nonnegative weighted sums. A designated terminal in a deleted set contributes zero even when its source cancels mod two.

**Ordered response.** For $0\in P$ the response is the matrix difference
$G_{D_\beta(P_{<0})}-G_{(P_{<0}\cup\{0\})^c}$, where the second graph simply deletes zero. At $u=0$ the first graph has an isolated site with diagonal correlation one. The fundamental theorem of calculus and `eq:bondrule` give
\[
 C(P,0;f,g)=f(0)g(0)+
  \int_0^\beta\sum_{e\sim0}
  \big[J_{D_u(P_{<0})}(f,g;e)+J_{D_u(P_{<0})}(g,f;e)\big]\,du .
\]
Missing directions contribute zero. The diagonal is exactly $\chi^{-2}$ for two stars. The deletion bound gives $0\le C(P,0;f,g)\le G(0,f)G(0,g)$ for the nonnegative weights used here.

For the thermodynamic formula, work entry by entry in the response before summing against two constant weights. Each of the two unrestricted correlations summed separately would diverge in infinite volume. For each $e$, the differentiated terms are bounded by the two full products at $0,e$, integrable in $u$ and summable after the terminal weights. For a finite $P$, telescope in its given order. At fixed subcritical temperature the anchored components are finite almost surely by the path tails, so this also works with a random $P$. More explicitly,
\[
 g=\chi^{-4}\sum_{x,y,z}\sum_{K}W^{0x}(K)
                      \sum_{p\in K}C(K,p;y,z).
\]
Translate each term by $-p$. The new four endpoints $-p,x-p,y-p,z-p$ are summed freely. The first two give precisely
$\mu_0(K)=\chi^{-2}\mathbf 1_{\{0\in K\}}\sum_{a,b}W^{ab}(K)$ because the order is translation invariant. Its mass is one by a visit switch. This proves `eq:gw`. Replacing the response before the telescope by the upper bound from a hit of an independent supplemented component, and distributing a nonempty hit uniformly over all common sites, gives $g\le\mathbb E_{\mu_0\otimes\mu_0}(1/X)$ by the same change of variables. Here $X$ is the full number of common sites, always at least one under the resulting law. All rearrangements are nonnegative.

**Exposure at an inner box.** Let $a,b$ be the roots, and take any concentric boxes $I\subset I'$ containing both. Let $S_I$ denote the component of $a$ in the sum restricted to $I$. In the supplemented $aX$ pair let $U_I$ be the union of all *whole* single components of its second colour meeting $S_I$, including isolated vertices. There is an exact identity
\[
 \int W_D^{aX}\,G_{D-U_I}(b,h^Y)
 =
 \mathcal W_D^{a h^X,b h^Y}
 \big[\mathcal C_b^{(2)}\cap S_I=\varnothing\big].
 \tag{1}
\]
On the right $S_I$ is now computed on the two source currents. To see (1), fix the first colour, sum over deterministic candidates $S$ for $S_I$, and expose the union of the second components meeting $S$ together with their incident counts. Whether $S_I=S$ only requires the sum counts on edges in $I$ incident to $S$. Connectivity inside $S$ and absence of a path starting with an edge out of $S$ suffice. Thus that test is fixed. On the right, $b$ and the realised second endpoint must lie outside the exposed union, by source parity or the designation if they coincide. The exposed counts have empty boundary there. Across the exposed boundary all counts vanish. The ratio of the two remaining sums on the complement is $G_{D-U_I}(b,h^Y)$. This proves the identity with the original normalisers. In particular the right side is bounded by the mass of disconnection in $I$.

**An exact switch avoiding an adaptively exposed set.** There is a stronger identity. Work on any finite ferromagnetic graph, keeping $x,y$ fixed. For each pair of counts $(n_1,n_2)$ let $S=S(n_1,n_2)$ be a vertex set such that holding $n_1$ and all $n_2$ counts incident to $S$ fixed forces the same set $S$. A local component $S_I$ satisfies this condition. Let $f$ be a bounded test of $n_1$, $S$ and those incident counts. Put
\[
 R_S(n_2;b,y)=
 \mathbf1_{\{b,y\notin S\}}\,
 \mathbb P^{\varnothing}_{D-S}\!
 \left[b\leftrightarrow y\text{ in }n_2|_{D-S}+n_3\right],
\]
where the probability is over the third current $n_3$ and the expression is zero if either endpoint is absent. Then
\[
 \mathcal W_D^{a x,\varnothing}\!\left[f\,G_{D-S}(b,y)\right]
     = \mathcal W_D^{a x,b y}\!\left[f\,R_S(n_2;b,y)\right].
 \tag{1a}
\]
For the left side introduce a third current on $D-S$ with sources $by$. The product denominator is $(Z_D^\varnothing)^2 Z_{D-S}^\varnothing$. Fix $n_1$, $S$, all counts of $n_2$ on edges incident to $S$, and the labelled total of colours two and three on $D-S$. On the left every total has a path from $b$ to $y$ there by parity in the third colour. Choose a fixed path from the uncoloured total, with the empty path for $b=y$, and exchange one unit per path edge between the two colours. All toggled edges have identical couplings in both measures. The data determining $S$ and $f$ are unchanged. Thus the same operation is defined in reverse on the entire set of totals on the right admitting a path, and the denominator on both sides agrees. This proves (1a) term by term. The same proof applies to all nonnegative terminal weights by summing. No path is required to exist when a designated source was deleted, as that term is zero.

For $S=S_I$ the factor $R_S$ is one whenever the single component of $b$ misses $S$, since then a path from $b$ to $y$ already exists outside $S$. It is zero whenever $b\in S$. Hence
\[
 \mathcal W_D^{a h^X,b h^Y}
 \big[\mathcal C_b^{(2)}\cap S_I=\varnothing\big]
 \ \le\ \int W_D^{aX}G_{D-S_I}(b,h^Y)
 \ \le\ \mathcal W_D^{a h^X,b h^Y}\big[A_I\big]
 \tag{1b}
\]
exactly, where $A_I$ is disconnection in $I$. The upper bound also applies with the middle deletion enlarged by **any** extra vertices, by Griffiths. This is useful because a global component intersected with $I$ may depend on edges far outside $I$.

* Take $I=\Lambda_d$, $I'=\Lambda_a$ here with $a$ denoting a radius and the two roots at $0,e$ in either order. Since $S_I\subset S_{I'}$, (1b) gives
\[
 \int W_{D_0}^{p*}\,G_{D_0-S_{\Lambda_a}}(b,h^*)
        \le J_{D_0}^{d}(h^*,h^*;e),
 \qquad \{p,b\}=\{0,e\}.
 \tag{2}
\]
This sharpens `eq:survfactor`. The proof works for every $a\ge d$ and involves no crossing error. It keeps the lost domain through the integral.
* The same argument gives the exact upper inequality in `eq:sandwich` with $K_l=K\cap\Lambda_l$ because $S_{\Lambda_d}\subset K_l$ for $l\ge d$. For the lower inequality choose $l\ll_* l'\ll_*s$, say $l'=\sqrt{ls}$. On disconnection inside $\Lambda_s$, the second single source component misses $S_{\Lambda_{l'}}$ except for a return from beyond $s$, bounded by `cor:detnear` for that **single** current. Use (1b) and $K_l\subset S_{\Lambda_{l'}}$ except for a detour of the supplemented first pair. The norms of the unused full terminal factors are bounded. For weighted endpoints discard those inside $4s$ at cost $O(s^2/\chi)$, negligible since $s\ll_*\rho_2$. For fixed endpoints use their gap beyond $s$ and the gradient ratio in [gap](../proofs/gap.tex). This does not invoke a detour bound for the sum with two distinct roots.

Apply the sandwich at two cutoffs as in `eq:extendcost`. The difference is at most the hit mass of $L$ from $bY$ on **$D-K_{l_1}$** against $K\cap(\Lambda_{l_2}\setminus\Lambda_{l_1})$, integrated over $K$ from $pX$. For $l_2=\infty$ use exact disconnection at the larger cutoff. The deletion estimate is used before its last union bound. For `eq:addcost`, fix two disjoint sum components of the source roots that both avoid the new holes. Their internal weights are unchanged and the factor $(Z_{D-K-L}/Z_D)^2$ increases under deletion by Griffiths. The resulting deficit is bounded by a hit of the new holes by either component in the old graph. Exposing the marked component first leaves $G_{D-K}(b,h^Y)$ for the other one.

**A false shortcut.** $J_D$ need not be monotone under adding holes. On a tree put $u_f=\tanh J_f\in(0,1)$ and use distinct fixed terminals. For the path $x,a,z,b,y$, parity forces the two outer edges of the source currents, and a bridge with even counts in both colours is present in the sum with probability $u_f^2$, independently for the two middle edges. Thus $J_D(ax,by)=u_{ax}u_{by}(1-u_{az}^2u_{zb}^2)$. Deleting $z$ increases this to $u_{ax}u_{by}$. On the path $x,z,a,b,y$, the disconnection mass $u_{xz}u_{za}u_{by}(1-u_{ab}^2)$ drops to zero after the same deletion. Neither example deletes a terminal. Together they rule out either sign. Both satisfy the one-sided hit bound.

## 2. A remote test on two graph domains

The following is a finite-graph statement for a source pair entirely on one colour with its starting point far away. It replaces the part of the argument in `eq:Kapprox` concerning the switched $vX$ source. Here $a$ denotes a radius.

Take finite graphs $D,D_0$ on the same ambient vertices, with arbitrary nonnegative couplings that agree on all edges with both endpoints in $\Lambda_R$. Isolated vertices model deletions with the terminal convention above. Let $v\notin\Lambda_R$, $a<R$, $h\ge0$ a terminal weight, and $\gamma=\mathcal W_D^{v h}$, $\nu=\mathcal W_{D_0}^\varnothing$. Write $I$ for edges inside $\Lambda_a$ and $O$ for edges with both endpoints outside $\Lambda_R$. If $\mathcal B$ is the event that a component of the sum meets $\Lambda_a$ and the exterior of $\Lambda_R$, then
\[
 \big\|\gamma|_{I,O}-\nu|_I\otimes\gamma|_O\big\|_{\rm TV}
      \le 2(\gamma\otimes\nu)(\mathcal B).
 \tag{3}
\]
The norm is dual to tests with $|F|\le 1$.

Fix the terminal $x$ with its nonnegative weight, all other independent data, and the whole uncoloured labelled total. Swap all units of every sum component meeting the exterior. The toggle is specified before any colouring is counted. On an edge with $n$ total units and $k$ in colour one, the weight per labelled colouring is $J_1^kJ_2^{n-k}/n!$. All units on an edge where $J_1\ne J_2$ are swapped. Couplings on other edges agree. Thus, with the domains interchanged, every labelled weight agrees term by term, also at zero coupling. The denominator $Z_D^\varnothing Z_{D_0}^\varnothing$ is the same. The first source colour has its two odd vertices $v,x$ in the same sum component whenever they are distinct. Swapping sends the boundary to the second colour in all cases, including $v=x$. In reverse it comes back by exactly the same swap. Off $\mathcal B$, inner data in the first colour stay in place, while all its outer data move to the second colour. The original joint test $F(n_1|_I,n_1|_O)$ therefore equals $F(n_1'|_I,n_2'|_O)$. On $\mathcal B$ the two tests differ by at most two. This proves (3) without a choice made separately for each colouring. There is no assumption on the position of $x$ relative to the test regions.

For the Ising application with $R\ge 128a$ and $L(u)=\log^8(2+u)$,
\[
 (\gamma\otimes\nu)(\mathcal B)
 \le \gamma[\mathcal C_v^{(1)}\cap\Lambda_{R/2}\ne\varnothing]
       +C L(a)L(R)(a/R)^2 G_D(v,h).
 \tag{4}
\]
Indeed if the single component of $v$ misses $\Lambda_{R/2}$, the bad path forces a local sum crossing in the annulus with radii $a,R/2$ disjoint from all designated source components. Apply `lem:neutral`, multiplying by each source mass before summing. Alternatively take $D_0=D$ in (3), apply (4) using only equal graphs, then bound the inner sourceless law by that on the graph with the remote defects removed via `eq:sgdom` and `lem:partgap`. This last argument only requires a one-sided comparison.

Here $j'=j-70H$, $H'=(j')^{1/100}$, $r'=e^{j'}$, $d=r'e^{-4H'}$, $a=r'e^{-2H'}$, and $R=r'/2$. For a fixed $P$, $D=D_u(P_{<0}\cap E)$ where $E$ contains $\Lambda_{r_{-40}}$, and $D_0=D_u(P_{<0}\cap\Lambda_{r'})$. They agree inside $\Lambda_R$. The mark has $|v|\ge r_{-20}$. For $h=h^*$ the hit term in (4) is at most $C R^2L(R)\langle v\rangle^{-2}$. For deterministic $X$, `eq:hitbox` gives $C R^2 L(R)/(\langle v\rangle^2\langle X\rangle^2G(X))$. On the retained leg $G(v,X)\ge j^{-M}\langle v-X\rangle^{-2}$ this is bounded by
\[
 G(v,h^X)\, C j^M R^2 L(R)
       \big(\langle v\rangle^{-2}+\langle X\rangle^{-2}\big).
\]
Thus (3) has error $\mathcal E G(v,h^X)$ uniformly in the entire inner deletion, the exterior deletion and $u$. The expression uses the **full** mass $G(v,h^X)$ even when the reduced mass vanishes. At fixed subcritical temperature one may pass from boxes by local convergence and source tails. For arbitrary exterior tests use uniform cylinder bounds on all finite sets of outer edges and finite-measure approximation. Here the needed exterior test in (3) reads only a finite box about $v$.

## 3. A joint domination with the surviving domain retained

The reason a local disconnection is worth keeping is that it can be rare. Multiplying the cost of a remote hit by the earlier surviving mass makes the loss small relative to that mass. Uniformly small absolute errors for events of probability tending to zero need further quantitative control.

Fix a direction $e$, the integration parameter $u\in[0,\beta]$, and the actual pair of currents making $P$, held fixed throughout this section. Write $(p,b)=(0,e)$ or $(e,0)$, assign terminals $X,Y$ in that order, and put
\[
 k_{pX}=G(p,v)G(v,h^X),\qquad k_{bY}=G(b,v)G(v,h^Y).
\]
Each is bounded by a constant times the corresponding weight $k_X(v)$ or $k_Y(v)$ from zero by Griffiths. Use $|v|\ge r_{-20}$ and the retained leg and strip conditions in §4 below. The reductions of $D$ stay outside $v+\Lambda_{m^2/2}$. In (i) so do the reductions from $K_{l_1}$. Let $S$ be the component of $p$ reached inside $\Lambda_a$ in the first supplemented pair. Let $H_K,H_L$ be the components at $v$ reached inside $v+\Lambda_m$ in the respective pairs. Denote by $\lambda$ the **mass** of $S$ under $W_{D_0}^{p*}$ and by $\nu_v$ the probability law of the local component reached from $v$ in two independent full weighted arms from $v$. Put $M(S)=G_{D_0-S}(b,h^*)$.

For every measurable $0\le F\le1$ of the indicated arguments, allowing arbitrary dependence on the fixed parameters, the comparison needed in (i) is
\[
\begin{aligned}
 &\int W_D^{pX}(dK)\,\mathbf1_{v\in K}
       \int W_{D-K_{l_1}}^{bY}(dL)\,\mathbf1_{v\in L}
                  F(S,H_K,H_L)\\
 &\qquad\le k_{pX}k_{bY}
   \left[\int M(S) F(S,H,H')\,
       \lambda(dS)\nu_v(dH)\nu_v(dH')+\mathcal E\right].
\end{aligned}
\tag{5}
\]
In (ii) the corresponding comparison is
\[
 \int W_D^{pX}(dK)\,\mathbf1_{v\in K}\,G_{D-K}(b,h^Y)F(S,H_K)
 \le k_{pX}\left[\int M(S) F(S,H)\,
                   \lambda(dS)\nu_v(dH)+\mathcal E\right].
 \tag{6}
\]
This notation abbreviates the integrals over the generating currents. The surviving kernel depends on $S$ in both formulas. The argument gives a one-sided bound for positive tests of the stated data. It says nothing about a conditional probability given $S$ or a bound for arbitrary functions of the full $K$.

### Proof of (5) and (6)

1. Mark $v\in K$. Switching the two currents in the supplemented mass from boundaries $(p x,\varnothing)$ to $(p v,v x)$ preserves their sum and hence $S$ and $H_K$. When a toggle is needed, every total counted on either side allows it by the visit or the two connections. Choose a path from $v$ to $x$ by a fixed order on the uncoloured labelled total. The resulting two currents are independent in mass. The product of their full masses is $k_{pX}$.
2. For the $p v$ current remove all reductions outside the graph $D_0$ in the sense of restoring $D$ to $D_0$. The test reads $\Lambda_a$ and $v+\Lambda_m$. Apply `eq:sgdom` to their union and telescope the two partition ratios on successive intermediate graphs. The changed edges are separated from the first test by $r'/2$ and from the second by $m^2/2$. Hence the logarithmic cost is at most
   \[
       C L(a)L(r')(a/r')^2 + C L(m)L(m^2)m^{-2}
       =\mathcal E .
   \]
   This use requires bounded nonnegative tests. Apply `thm:gap` to the restored graph at radius $n=r'+2$ and $N=r_{-40}$. Its inner factor is the $D_0$ weighted current from $p$, its exterior factor is the full $0v$ source law. The weighting is $1/G(v)$ here, and $G(p,v)/G(v)=1+\mathcal E$ by the retained leg and the gradient estimate. On reversing the latter pair at $v$ use `eq:betterend` there with $n=m$, $N=r^{1/5}$ to obtain a weighted arm from $v$.
3. For the $vX$ current use (3)–(4). Its inner factor is sourceless on $D_0$. In the outer factor use `eq:sgdom` with `lem:partgap` on $v+\Lambda_m$ to remove all reductions. After taking out $G(v,h^X)$, change to a weighted arm from $v$ by `eq:betterend` with the same radii. For a deterministic $X$ its retained leg is of length at least $r^{1/4}$ with $G(v,X)\ge j^{-M}\langle v-X\rangle^{-2}$. This implies the required logarithmic lower bound with fixed constants because $\log|v-X|\ge j/4$. The weighted case already has the desired terminal. Together steps 2 and 3 give
   \[
     \int W_D^{pX}\mathbf1_{v\in K} f(S,H_K)
       \le k_{pX}
       \left[\int f(S,H)\,\lambda(dS)\nu_v(dH)+\mathcal E\right]
       \quad(0\le f\le1).
       \tag{7}
   \]
   For clarity, if for each of two positive measures $\mu_i,\mu_i'$ of masses at most $C$ we have $\mu_i(f)\le\mu_i'(f)+\epsilon$ for every $0\le f\le1$, then $\mu_1\otimes\mu_2(F)\le\mu_1'\otimes\mu_2'(F)+2C\epsilon$ for every $0\le F\le1$. Freeze one argument, apply its comparison, integrate, and repeat. Apply this after taking out the full masses. The measurable map to the two local components is defined by the **sums** of the corresponding colours. This is why (7) applies to general joint tests.
4. For (5), fix $K$ with its generating data and switch on $v\in L$ on $D-K_{l_1}$. All comparisons in this step are upper bounds for the *unnormalised* integral over $L$. Since $S\subset K_{l_1}$ and $D\subset D_0$ in the sense of couplings, the graph of the second pair lies inside $D_0-S$. For the resulting $b v$ current restore just to $D_0-S$ by `eq:sgdom` on the box at $v$. The graph change is far from that box. Apply `thm:gap` there in the original coordinates with $n=r'+2,N=r_{-40}$, with no inner test. The **total inner factor is $M(S)$**. Reverse and use `eq:betterend` at $v$ for the exterior current. For $vY$ restore the full graph directly at $v$ and use the same endpoint comparison. The resulting upper bound for the inner integral of (5) is
   \[
     k_{bY}\left[M(S)\int F(S,H_K,H')\,\nu_v(dH')+\mathcal E\right].
   \]
   If $b$ was removed from $D_0-S$ the original integral vanishes. The error is absolute after taking out $k_{bY}$, uniformly in $K$. Its integral against the first marked pair is at most $\mathcal E k_{pX}k_{bY}$ by one visit. Apply (7) to $M(S)\int F(S,H_K,H')\,d\nu_v(H')$, bounded by one. This proves (5). No reciprocal of $M(S)$ appears.
5. For (6), $G_{D-K}(b,h^Y)\le G_{D_0-S}(b,h^Y)\le M(S)+\mathcal E$ by Griffiths and `thm:gap` at the same radii. The exterior factor has full mass one with the zero-based normalisation. Apply (7) to $M(S)F(S,H_K)$. This proves (6).

**Where the survival factor enters.** In (5) take $F=1/|H_K\cap H_L|$. The integral on the right is a product of $\int M\,d\lambda$ and the mean of the local reciprocal under the two independent full local laws. The first is bounded by (2), the second by $C/B$. In (6) use $F=1/|H_K\cap H_P|$ with $H_P$ the local component at the marked site in the held-fixed currents defining $P$. The corresponding expression is bounded by
\[
 \big(J_{D_0}^d(h^*,h^*;e)+\mathcal E\big)
        F_v(P),\qquad
 F_v(P)=\int\frac{\nu_v(dH)}{|H\cap H_P|}.
\]
The expectation of $F_v(P)$ under the actual occurrence of $v\in P$ is still to be estimated. A pointwise $C/B$ bound in $P$ has no justification.

## 4. Summing errors and the random marked row

Here $P$ is made from independent full arms at zero with terminals $A,A'$. The notation $\mathbb E_P$ also integrates the currents generating $P$ whenever a local path test is present. Define
\[
 k_*(v)=G(v),\quad k_Y(v)=\frac{G(v)G(v,Y)}{G(Y)},\qquad
 D_{\rm cut}=t^{-1/2}T^{100}.
\]
For a deterministic terminal at least one of $|v|,|v-Y|$ is at least $|Y|/2$. Infrared decay on that leg gives $k_Y(v)\le C j^{C_0}(G(v)+G(v,Y))$. Thus all pair products of these weights have polynomial sum by Cauchy–Schwarz. On the truncated range the squared sum of each inverse-square envelope $p_z(v)=\langle v-z\rangle^{-2}$ is $O(T)$, uniformly in $z$, by shell counting. The following steps make the negligible estimates uniform when multiplied by the number of marks.

1. Before invoking any comparison, the fixed marked masses in (i) are bounded by $C k_X(v)k_Y(v)$ by one visit first on the second graph and then on the first. In (ii) the corresponding bound after averaging is $C k_X(v)(k_A(v)+k_{A'}(v))$ for the first assignment and the analogous one with $Y$ for the exchange. This uses the constant case of the remote identity below. For each realised nonempty intersection divide the weight among its **entire** collection of marks in $\mathcal V$. In (ii) first enlarge the hit to all $P\cap\mathcal V$, dropping the order restriction. Discarding terms in the subsequent sum always keeps the original denominator. For a retained mark off the strips the local intersection is contained in that collection since $v+\Lambda_m\subset\mathcal V$. Its reciprocal bounds the required reciprocal from above.
2. Beyond $D_{\rm cut}$ every fixed original terminal satisfying its polynomial lower bound has distance at least $|v|/2$ from $v$ for all sufficiently large $j$. Indeed $|Y|\ge D_{\rm cut}/2$ would contradict sharp decay and $L_*\le C t^{-1/2}T$. Hence all $k_Y(v)\le C j^{C_0}G(v)$ in this tail. Shell counting with the exponential decay gives a negligible sum of products. On the remaining finite range, a leg below $j^{-M}\langle\cdot\rangle^{-2}$ gives a factor bounded by $C j^{C_0-M}(p_0+p_Y)$ in its visit weight by the triangle inequality for distances. First choose $M$ to control this error against every original product for the requested power of $j$. Constants in later comparisons may then depend on $M$. For $A,A'$ the split is made **after** the row estimate below. A bad leg to one terminal only removes the term involving that terminal.
3. Within $r^{1/4}$ of a deterministic terminal the other factor of any product is bounded by $Cj^C r_{20}^{-2}$ by separation. Summing the singular envelope in the small ball costs $C r^{1/2}$. Exclude strips of width $u^{9/10}$ at each finite radial boundary $u\ge r_{-20}$ of $\mathcal V$. On such a strip at least one envelope is $O(u^{-2})$ because one pole is zero or both deterministic poles have radius at least $r_{20}$ with $u\le r_{10}$. The volume is $O(u^{3.9})$, and the other envelope sums to $O(u^{1.95})$ by radial rearrangement. The cost $Cj^C u^{-1/20}$ per strip is negligible. If a boundary is beyond the truncated range this bound is still valid.
4. In (i) require $P\cap(v+\Lambda_{m^2})=\varnothing$. By the remote constant-test estimate and the preceding exclusions the failure probability for each retained $v$ is at most $C j^C m^8 r^{-1/2}$. The cost given $P$ is at most $Ck_X k_Y$, so summation is harmless. In (ii) no such requirement is imposed on $P$. The radial region permitting the old holes is disjoint from $\mathcal V$ and the distance of $v$ to its complement is at least $c|v|^{9/10}$ off the strips. The same strip estimate in (i) keeps the whole $K_{l_1}$ away from $v$. In all cases this leaves the larger ball of radius $m^2/2$ free for the one-sided comparisons.

### A tested visit in the unmodified cluster $P$

For any two prescribed source pairs on a common graph, write $\sigma_i$ for their normalised single-current probabilities and $\sigma_o$ for the sourceless law. Assume positive source masses, or omit the term with zero full weight before normalisation. Let $U$ be the union of their designated components in the sum, and $U_i$ the corresponding single-pair component in a supplemented law. Let $F\in[0,1]$ depend only on the component reached from $v$ inside $v+\Lambda_m$. For the full sum component $C_v$ define $r_i$ to be the $i$th correlation on its complement divided by the original correlation, with zero if a designated endpoint has been removed. Exposure on the event $v\notin U$ gives the identity
\[
 \mathbb E^{1,2}\mathbf1_{\{v\in U\}}F
 -\mathbb E^{1,o}\mathbf1_{\{v\in U_1\}}F
 -\mathbb E^{o,2}\mathbf1_{\{v\in U_2\}}F
 =
 [(\sigma_1-\sigma_o)\otimes(\sigma_2-\sigma_o)]F
 -\mathbb E^{o,o}[(1-r_1)(1-r_2)F].
 \tag{8}
\]
Indeed the three complementary terms with $F$ are the sourceless integrals of $r_1r_2 F,r_1 F,r_2 F$ respectively, because the counts of $C_v$ are fixed. For a repeated pair $xx$, $\sigma_i=\sigma_o$, $r_i=\mathbf1_{\{x\notin C_v\}}$ and $x$ is still designated. The last term has nonpositive sign by Griffiths. The signed product vanishes for constant $F$. This gives the one-site bound above.

For general $F$ the signed product costs at most four times the product of the probabilities that the **single** source components hit $v+\Lambda_m$. In fact the part avoiding this ball is dominated on its edges by the sourceless law by `lem:peel`. The positive variation is bounded by the hit probability and the dual variation norm is twice that. For weighted terminals average over the actual independent full endpoint laws, using the same argument termwise. Each hit probability is bounded by summing the supplemented one-visit weight over the ball, at most $Cj^C m^4(p_0(v)+p_A(v))$ for the first arm, omitting the second pole for stars. All pole distances are at least $r^{1/4}$, so the product error is at most $Cj^C r^{-1/3}$ times the sum of the envelopes. Its sum against another visit weight is negligible. This bound does not require a lower bound on an intermediate leg.

Switch the two positive supplemented terms of (8) at $v$ and apply `eq:betterend` at $v$ for each good leg. The remaining weighted law at $v$ is $\nu_v$. Thus, on taking $F=F_v(P)$, integrating first the independent extra cluster in its definition, and using the local inverse moment,
\[
 \sum_{v\ {\rm retained}} k_X(v)\,
     \mathbb E_P[\mathbf 1_{\{v\in P\}}F_v(P)]
 \le \frac{C}{B}\sum_{v\in\mathcal V}
            k_X(v)(k_A(v)+k_{A'}(v))+\mathcal E .
 \tag{9}
\]
No measure conditioned on $v\in P$ is used.

### Separating the earlier response from this row

After (6) and (2), the averaged quantity to control is $\mathbb E_P[U_{j'}(P)Y(P)]$ with
\[
 Y(P)=\sum_{v\ {\rm retained}} k_X(v)\mathbf1_{\{v\in P\}}F_v(P).
\]
Here a site is retained subject to the geometric exclusions and the good legs in $k_X$. The separate good-leg exclusions for $A,A'$ used to prove (9) do not belong to this sum.

For every fixed integer $k$ the random variable $\sum_{v\in P}G(v,z)$ has $k$th moment at most $C_k j^{2C_0} B^k$, uniformly in $z$, up to a constant depending on the deterministic terminal parameters. To verify this, switch the two arms to a supplemented $AA'$ pair marked at zero, with the original terminal weights retained. Expand the $k$th power with distinct **labels**, allowing coincident locations. Apply `eq:manyvisit` with the additional visit at zero. A deterministic endpoint costs at most $C_k j^{C_0}$ after deleting one longest leg on its side of the chain to zero. A weighted endpoint instead has its incident leg summed at cost one. The remaining $k$ edges form rooted trees on the labelled variables with a fixed site at each root, including repeated fixed sites if necessary. Sum each leaf next to its factor $G(v,z)$ by Cauchy–Schwarz at cost $B$. The same argument for a single supplemented arm omits the extra mark. Replacing the leaf factor by a box indicator costs $C d^2$ per leaf for a box of radius $d$ at any centre. This proves the required versions of `eq:Pmoms`. In particular $\mathbb E Y^k\le C_k j^{c_1 k+c_2}$ for constants $c_1,c_2$ independent of $k$ by the envelope bound for $k_X$ and $B\le CT$.

Cap $Y$ at $j^L$ with fixed $L>c_1+1$. The error in the original mean is at most $C_k j^{c_1 k+c_2-L(k-1)}$, negligible by choosing $k$ large for each requested accuracy. Localise $U_{j'}$ to paths in $\Lambda_{r_{-60}}$. Compute membership for all retained $v$ instead by a connection to the boundary of radius $r_{-35}$ staying at radii at least that large. Every true visit satisfies this test. A false visit forces a crossing off the rooted component between $r_{-35}$ and $r_{-20}$, controlled by `lem:neutral` on its complement. The local boxes at $v$ also lie outside $\Lambda_{r_{-40}}$. The total error costs at most $C j^L\mathcal E$ for either localisation. Apply `eq:bettercov` to the two original independent currents generating $P$ between $r_{-60}$ and $r_{-40}$, with the same cap. Restore true membership in the exterior marginal while still capped. Only then remove the cap using the original moment bound. This proves
\[
 \mathbb E_P[U_{j'}Y]=w'\,\mathbb E_P Y+\mathcal E ,
 \tag{10}
\]
where $w'=w_{j'}(t)$ because the mean of the earlier bounded test transfers to weighted arms by `eq:betterend`. A moment bound for the displaced test was never needed.

## 5. Assembling the price estimates

Let $J_D^s$ refer to the inner disconnection mass at $0,e$ with the specified terminals, $J_D=J_D^\infty$. Let $\int_{\rm bond}$ sum over the eight choices of $e$ and the two terminal assignments and integrate $u$ from zero to $\beta$. The total size of this operation is at most $16\beta_c$. The graph in parts (i) and (ii) is $D=D_u(P_{<0}\cap E)$ for a deterministic union of a bounded number of concentric radial ranges containing $\Lambda_{r_{-40}}$.

* In (i) take $r_{-20}\le l_1\ll_*s_1\ll_*s_2\ll_*l_2$ with $l_2$ below $\rho_2$ and the deterministic terminals by gaps, or $s_2=l_2=\infty$. Take $\mathcal V=\Lambda_{l_2}\setminus\Lambda_{l_1}$. Apply the upper bound in (5) with the local reciprocal and use (2). The factor after bond integration is $\mathbb E_P U_{j'}(P)=w'+\mathcal E$. Therefore
  \[
   0\le\mathbb E_P\int_{\rm bond}(J_D^{s_1}-J_D^{s_2})
     \le\frac{Cw'}{B}\sum_{\mathcal V}k_X k_Y+\mathcal E.
  \]
  With no holes or bond integration, both terminals weighted and $D$ full, (2) is instead bounded by $q_d+\mathcal E$. This gives the same bound for $q_{s_1}-q_{s_2}$ with $q_d$ in place of $w'$ and $G^2$ in the sum.
* In (ii) let $\mathcal V$ be a bounded union of radial ranges outside $\Lambda_{r_{-20}}$ disjoint from $E$ and let $V=P_{<0}\cap\mathcal V$. Combine (6), (2), (10), (9), then exchange $p,b$ as well. With the same centre for all the boxes, $J_{D_0}^d(h^*,h^*;e)$ is unchanged under interchanging the two current labels. Hence
  \[
   \mathbb E_P\int_{\rm bond}(J_D-J_{D-V})
    \le\frac{Cw'}{B}\sum_{\mathcal V}(k_X+k_Y)(k_A+k_{A'})+\mathcal E .
  \]
  This implies the stated bound with the extra nonnegative summand $k_X k_Y$. The sign of the left side is unrestricted.
* In (iii) take any $E\supset\Lambda_r$. For every fixed $P$ the global $J_D$ is at most the local mass at $r_{-4}$. Restore the graph up to just the inner holes in $\Lambda_r$ using `eq:sgdom` and `lem:partgap` on each of the two colours. Use `thm:gap` to replace both contact terminal weights by stars, keeping the joint disconnection test. This gives $\int_{\rm bond}J_D\le U_j(P)+\mathcal E$ uniformly in $P$. It survives multiplication by any $0\le f(P)\le Cj^L$ for fixed $L$. Only for the unweighted mean may one directly substitute $w_j(t)$ by localising $P$ in $\Lambda_{r_2}$ and changing its two terminals with `eq:betterend`. For a whole-cluster multiplier the right side remains $\mathbb E_P f(P)U_j(P)+\mathcal E$.

These are the three claims of `prop:price`, conditional on the inputs listed above. Arbitrary critical tilts are absent from sections 10–12. A real exponential tilt would need a separate verification of the new visit envelopes, discarded tails and all full normalisers.

## 6. Transfer to criticality, then the finite backward substitutions

Let $y_j=\lfloor r_{10}\rfloor e$, $d_0=r_{-4}$, and let $w(j)$ be exactly the critical finite test of [narrow](../proofs/narrow.tex), with all four terminals at $y_j$, localising $P$ in $\Lambda_{r_2}$ and retaining only earlier holes in $\Lambda_r$. Put $q(j)=q_{d_0}^\circ$ for the two independent critical arms to infinity and $b_j=B_r^\circ$. Then in the full window
\[
 |B_r-b_j|+|q_{d_0}(t)-q(j)|+|w_j(t)-w(j)|=\mathcal E .
 \tag{11}
\]

Indeed $(G^\circ)^2-G^2\le C t(1+T)G^\circ$ gives $O(tTr^2)$ after summation. For $w_j(t)$ first localise $P$ in $\Lambda_{r_2}$. Keep the resulting holes fixed and use `thm:gap` for each contact current with $n=r+2,\ N=r_6$ to replace a star by the endpoint $y_j$ with weight $1/G(y_j)$. With no exterior reductions the integrated exterior factor is one. Both contacts may end at the same site since disconnection is tested only inside $\Lambda_{d_0}$. For the currents defining $P$ use `eq:betterend` up to $r_2$ against the bounded modified functional. All total masses are bounded by a constant by Griffiths. Apply `lem:tempTV` at $N=2r_{10}$, with $u/\beta$ held fixed, to each of the four single-current measures. For the contact pair this is uniform in the realised holes and in $u/\beta$. The prefactor $\beta$ in integration, and the ratios between the subcritical and critical full correlations at $y_j$, change the answer negligibly since $t(1+T)r_{10}^2\log r_{10}=\mathcal E$. The shifted root $e$ uses the gradient ratio to convert from $G^\circ(e,y_j)$ to $G^\circ(y_j)$. For $q$ follow the two-arm version without holes, then compare the two critical finite arms to the local critical infinite arms. One way to justify the last step is to compare at fixed $j$ two deterministic endpoints beyond $r_6$ to a common weighted law at a new subcritical temperature tending to criticality. Take the temperature limit first at fixed endpoints. The constants are uniform by the critical lower bound and monotonic convergence for each fixed pair. Then send the second endpoint to infinity using consistency of the local limits.

Define $\eta=H/T$ and $\theta_j=(B-B_r)/B+\eta$. For any fixed $i$ and $d_i=r_i$, the sliding-shell comparison gives
\[
 B-B_{d_i}\le C_i B\theta_j,\qquad
 S_{d_i}\le C_i \sqrt{B/T}\,d_i^2,\qquad
 \sup_{|x|\ge d_i}G(x)\le C_i \sqrt{B/T}\,d_i^{-2}.
\]
For the middle inequality, the comparison with the decreasing function $U(s)$ in `eq:slidU` and the squared dyadic sum up to $d_i$ give $U(d_i)^2 \log d_i\le C B$. For the last inequality use the axial comparison and the sum on the inner quarter box. The integral $\sum_{|v|\ge d_i}G(v)G(v-z)$ costs $C_i B\theta_j$ uniformly in $z$. Use the last two estimates on $|v-z|\le d_i$, and Cauchy–Schwarz on the remaining two tails. A change of one in a rounded radius can be absorbed by using $d_i/2$. When $|z|\ge 2d_i$ the unrestricted convolution has the same bound by swapping the two legs. In a narrow window $j+300H\le T/2\le j+C_1H$ with fixed $C_1\ge300$, the dyadic shells from $r$ to $t^{-1/2}T^2$ cost $O_{C_1}(HB/T)$ and the remaining tail is at most $C\chi t/T^4=O(T^{-3})$. Hence $\theta_j\lesssim_{C_1}\eta$, using no sharp spatial amplitude.

Part (i) at $s_1=r_{-4}$, $l_1=r_{-8}$, $s_2=l_2=\infty$ in the graph with earlier holes up to $r$ extends the test to global disconnection. Part (ii) then adds all other earlier holes, and (iii) bounds the result from the opposite side. With four stars and the diagonal $\chi^{-2}$ accounted for, this proves
\[
 g\le w_j(t)+\mathcal E,\qquad
 w_j(t)\le g+C\theta_j w_{j'}(t)+\mathcal E.
\]
The no-hole version gives $0\le q_{d_0}(t)-q(t)\le C\theta_j q_d(t)+\mathcal E$. Set $j_0=j$ and $j_{i+1}=j_i-70j_i^{1/100}$ for $i=0,1,2$. At the **same** temperature each $j_i$ remains narrow after increasing $C_1$ to, for example, $C_1+300$. Write $w_i=w_{j_i}(t)$ and $Q_i=q_{\exp(j_i-4j_i^{1/100})}(t)$. The estimates become
\[
 w_i\le g+C'\eta w_{i+1}+\mathcal E,\qquad
 Q_i\le q+C'\eta Q_{i+1}+\mathcal E,\qquad i=0,1,2 .
\]
Here $w_3\le16\beta_c$ and $Q_3\le1$. With $a_0=C'\eta$,
\[
 w_1\le (1+a_0)g+16\beta_c a_0^2+\mathcal E,\quad
 Q_0-q\le (a_0+a_0^2)q+a_0^3+\mathcal E .
\]
Since $g\le C/B$, $q\ge c/B$, $B\le CT$ and $\eta^2=O(T^{-1.98})$, these imply $w_1\le C/B$, $|w_0-g|\le C\eta/B$ and $Q_0=q(1+O(\eta))$. In particular $\mathcal E/q\le CT\mathcal E$ is still negligible. There is no division by $w_i$.

At the auxiliary temperature $T/2=j+400H$, transfer these statements by (11) to get $w(j)\le C/b_j$ and $q(j)\ge c/b_j$. Since $B\asymp b_j$ in the whole window, (11) gives $w_j(t)\lesssim1/B$ there as well. More generally for any fixed $C_2$, if $|k-j|\le C_2 H$, choose the single auxiliary temperature $\widetilde T/2=j+(400+2C_2)H$ for both indices. They are simultaneously narrow for a fixed enlarged upper constant, so
\[
 |w(k)-w(j)|\lesssim_{C_2}\frac{H}{j b_j},
 \qquad
 \frac{q(k)}{q(j)}=1+O_{C_2}(H/j).
 \tag{12}
\]
This explicit consequence supplies $q_d(t)\lesssim q(j)$ in `eq:qshort` after applying (11) at $j'$ at the actual temperature. It is an absolute local comparison for $w$.

## 7. Use-site ledger and failure propagation

In this table all restrictions on decrements, domains, endpoints, omitted legs and marked weights are as above. One-step enlargements preserve each gap. For every application of `thm:gap` or its full-graph consequences take the fixed exponent $1/100$ and a sufficiently small fixed gap coefficient. With $\log N\asymp j$ and $\log(N/n)\ge c H$ the error is bounded by $C\exp(-c' j^{1/400})$. Here and below a factor $j^L$ means a fixed power, including any moment cap.

| Operation | Supports and comparison radii | Graph and normalisation | Error budget |
|---|---|---|---|
| Upper sandwich, (2) | Any $d\le a$ or $d\le l$ | Third source current on $D-S_{\Lambda_d}$, two stars in (2) | Exact by (1a)–(1b) |
| Lower sandwich | $l$ to $l'=\sqrt{ls}$ to $s$, each gap at least half the original | Arbitrary allowed $D$, two normalised terminals, single source or supplemented pair as appropriate | Two detour bounds, $O(s^2/\chi)$ for omitted star endpoints |
| First bridge in (7) | Inner $\Lambda_a$, outer $v+\Lambda_m$, remove reductions beyond $r'/2$ and $m^2/2$, then $n=r'+2$, $N=r_{-40}$ | $D$ restored to $D_0$, $p v$ divided by $G(v)$, exterior root zero | Test $\le1$, error $\mathcal E G(v)$ before multiplying the other leg |
| Outer source in (7) | (3) with $a,R=r'/2$ in the roles of the two radii, then test $v+\Lambda_m$ | $D$ with sourceless copy on $D_0$, exterior on $D$, then full | (4) costs $\mathcal E G(v,h^X)$ even for joint tests |
| Second bridge in (5) | Only at $v$, then $n=r'+2$, $N=r_{-40}$ | $D-K_{l_1}$ restored to $D_0-S$ for $b v$, full for $vY$ | Error $\mathcal E k_{bY}$ integrated against at most $k_{pX}$ |
| Remaining kernel in (6) | No count test, $n=r'+2$, $N=r_{-40}$ | $D_0-S$ with $b h^Y$, $b\in\{0,e\}$ | Absolute $\mathcal E$ times first visit, then averaged with the $P$ visit |
| All local endpoint changes at a mark | Centred at $v$, $n=m$, $N=r^{1/5}$ | Full graph only, $*$ or retained displacement at least $r^{1/4}$ normalised at $v$ | Fixed number of comparisons multiplied by full visit products, with polynomial total sum |
| Earlier response and exterior row (10) | Localise $r'$ to $r_{-60}$, measure exterior by paths to $r_{-35}$, use $n=r_{-60}, N=r_{-40}$ | Two independent full $P$ currents with the stated endpoints | $Cj^L\mathcal E$ after capping, with tails controlled before displacement and after restoration |
| Part (iii) | Test $r_{-4}$, changes beyond $r/2$, then $n=r+2$, $N=r_6$ | Fixed $D$, restore to $D_u(P_{<0}\cap\Lambda_r)$, both terminals divided at zero | Pointwise $\mathcal E$, multiplied by $\le Cj^L$ if tested |
| Mean of the local functional | Localise $r$ to $r_2$, then $n=r_2$, $N=r_6$ | Full $P$ law, deterministic or star | Bounded functional, no mark sum unless separately estimated |
| Temperature transfer (11) | Contact test $r_{-4}$, $P$ test $r_2$, $N=2r_{10}\ll_*t^{-1/2}$ | Uniform fixed holes and $u/\beta$ for contacts. Full graph for $P$. Divide the mass differences by full critical pair correlations | Four bounded factors, no sum over hole sets with counting measure |
| Critical $q(j)$ | $n=r_{-4}$, $N=r_6$, after temperature transfer | Full, two deterministic terminals then limits, with the full endpoint probabilities | Bounded indicator. Divide by $q$ only after $q\ge c/B$ |

The resulting estimates are used on the following specific configurations.

* [Endpoint](../proofs/endpoint.tex), `eq:commonshift` uses part (iii) for up to four finite legs centred at $z$, allowing collisions among the terminals. For `eq:Pratez` there are just two finite terminals with separation $\ge r_{30}$. Parts (i) and (ii) use the same $r_{-8},r_{-4},r$ and infinite outer radii as in §6. Neither finite boundary exceeds $r_{10}$. In the outer sum the additive error is multiplied by $\sum_z G(a,z)G(b,z)\le B$. The cost term has prefactor $Cw'/B\le C/B^2$. With displacement $v-z$ fixed, at most one factor per finite terminal changes from $G(a,z)$ to $G(a,v)$ or from $G(b,z)$ to $G(b,v)$. If both change, their poles remain separated. If either stays at $z$, that distance is at least $r_{20}$. The convolution costs at most $CB\theta_j$ either way. Summing $G(v-z)^2$ for $|v-z|>r_{-8}$ costs another $CB\theta_j$. This is the $O(\theta_j^2)$ loss in **mass** used alongside the independent upper bound for tests of $X-Y$.
* [Rates](../proofs/rates.tex), `eq:halfpriceupper` uses the pointwise (iii) with a retained leg at least $r_{20}$, then powers of the random sum of $G(a,z)\mathbf1_{\{-z\in P\}}$. Use inner localisation $r_2$, exterior paths to $r_{20}$ for $|z|\ge r_{90}$ and to $r_{10}$ for $|z|\ge r_{20}$ in the omitted range. The covariance estimate can use half the respective exterior path radius. The same cap as in (10) is valid with the uniform shifted moment estimate. The passage to (8) in `eq:invM` needs the higher inverse bound because the test there is $Z_v^{1+\kappa}$. The first-moment simplification above has no implication for that stronger input.
* [Flow](../proofs/flow.tex), `eq:extshift` uses (1) with roots at $\pm\lfloor r_{50}\rfloor e_2$, inner cutoff $r_{95}$ and enlarged box $r_{100}$. The upper sandwich requires only the two roots inside the smaller box. In `eq:qshort` and `eq:gest` take $s_1=r_{-4}$, $s_2=r_{95}$, $l_1=r_{-8}$, $l_2=r_{100}$ and only stars. The graph for `eq:gest` has the inner earlier holes up to $r$ and exterior earlier holes beyond $r_{70}$. The additional region $(r,r_{70}]$ in (ii) is disjoint from these. The squared-weight sum is $O(H)$ by the shell estimate, hence the two errors are $O(q(j)H/B)$ using (12) and $O(H/B^2)$ respectively.

If the joint comparison in (7) or the retained domain in (5) fails, summing a reciprocal at best gives an absolute price of order $\sum k_X k_Y/B$ along this route. That lacks the factor $q_d$ or $w'$. Even on the last $O(H)$ shells it would leave an $O(H/T)$ absolute loss, too large to infer the relative $q$ estimate or the $O(\eta/B)$ matching of $w$ with $g$. If only temperature transfer fails, the finite-temperature comparison and matching up to (11) can still be read with the actual $w_j(t)$ and $q_{r_{-4}}(t)$. Neither that comparison nor the finite exchange proves the critical amplitude or the coefficient three.

## 8. Finite reproducibility and the role of the exceptions

Run from the repository root with Python 3.10 or newer and assertions enabled.

```sh
(cd Ising4D/checks && python3 -B survival_exchange.py)
```

[The test](../checks/survival_exchange.py) uses `Experiment` from [marked_currents.py](../checks/marked_currents.py). It includes all current multiplicities, grouping each edge count into zero, positive even and odd. For rational $\exp J=m/k$, their weights are proportional to $2mk,(m-k)^2,m^2-k^2$. Empty or deleted endpoint responses are computed with the designated-site rule by an independent spin sum. The graphs are six-cycles with two inner sites, two collar sites and two exterior sites. The four coupling arrays include zero edges. For the exchange, each ordered pair of distinct arrays is compared.

The run at this audit returned exit status 0. Of 288 terminal configurations for (1), (1a) and the nested survival inequalities, 88 had at least one pair of equal labels. The joint histograms retained 144,468 exposure data combinations and 42,672 adaptive-switch combinations, including some zero-weight bins. For the latter the data are the full first support, the inner cluster $S$ and the incident second support. The conditional probability $R_S$ was evaluated directly from the third measure with zero counts on edges incident to $S$. The comparison of the middle quantity in (1b) with local disconnection was strict in 24 configurations. In 96 configurations replacing the enlarged local cluster by $U_I$ in an upper bound without a crossing cost would underestimate the mass. This illustrates why the new exact argument needs the third current on $D-S$.

The test of (3) compared 113,628 pairs of count-class words. The same total support fixes the swap, including on exceptional totals. All 144 joint variation bounds held, with 66 cases of nonzero joint variation and positive nonexceptional mass. These checks concern projected finite measures. The all-count pathwise arguments in §§1–2 handle arbitrary bounded tests. The computations give no large-gap decay or inverse-moment estimate.
