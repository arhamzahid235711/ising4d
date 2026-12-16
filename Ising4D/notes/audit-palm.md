# Audit of common-root intersections

This note checks [proofs/palm.tex](../proofs/palm.tex) at `b8b55c9` and the local reciprocal used in Sections 10–15. Sections 3–4 of this note cover the original merger argument. Section 7 checks the new [Laplace proof](../proofs/laplace.tex) and [lower-tail proof](../proofs/inverse.tex), including a further rate estimate derived after the initial recursion. [The additional corollary](../proofs/moments.tex) gives the sharp range of rescaled moments. Section 1 records the Lean proof through the actual common-root Gamma law, reciprocal, annular estimates and lower tail. The remaining analytical arguments are internal derivations without independent specialist certification.

## Scope and conclusions

The model is the infinite-volume free, unit, nearest-neighbour Ising model on $\mathbb Z^4$ in zero field, $\beta=\beta_c-t$, $t>0$ sufficiently small. All radii are floored and $|x|$ denotes the maximum norm. Currents with separate terminal choices are independent unless the relevant mass explicitly tests a joint event. Weight $h^*=1/\chi$ always uses the full-lattice susceptibility. For the infinite-volume passages one first fixes $t>0$, truncates the endpoints and passes from free boxes, then removes the truncation by the one-visit identity and $G_\Lambda\le G$. In particular the tested clusters with fixed endpoints are finite almost surely by the exponential connection bound in Section 3. A mixture over the countably many endpoint choices preserves this property.

The following conclusions survive the recheck under the indicated inputs.

| Claim | Inputs, quantifiers and status |
|---|---|
| `eq:meanmeet`, `eq:palmpair` | Exact visit identities from same-graph switching and component exposure. They hold at each fixed subcritical temperature. |
| `eq:pathmu`, `eq:roughXs` | Every fixed integer order, with order-dependent constants. They use the chain bound `eq:manyvisit`, without requiring its constant to be one. |
| `prop:annular` | Uniform over $0\le r<R\le\rho=t^{-1/2}T^{-100}$ as $R\to\infty$ for fixed nonnegative Laplace parameter. The proof below uses the spin bounds in Sections 2–3, the equal-domain crossing estimates in Section 5, and fixed-power full-lattice mixing. No sharp bubble equivalent enters. |
| `thm:intersections`, `eq:inverseUI` | The distributional conclusion and inverse-moment conclusion require distinct arguments. The tail bound holds with any fixed exponent $d\in(1,2)$, with a constant depending on $d$. The upper bound on $g$ uses an inequality of masses. |
| `lem:invlocal`, new `cor:palmrange` | Four independent full-lattice currents with root $p$, terminal assumptions centred at $p$, and local restriction $p+\Lambda_{\lfloor s^\delta\rfloor}$ for fixed $0<\delta<1$ and $s\le\rho$. All rescaled moments of order $a>-2$ converge. For $a\le-2$ they diverge. The analogue for arbitrary normalized currents on depleted domains is false, as shown below. |
| Revised `prop:laplace`, `eq:inverserate` | The first proof gives a uniform compact-transform rate and a reciprocal rate of every exponent below $1/4$. Section 7 below gives a separate refinement to every exponent below $1$ after the tail iteration. |
| Alternative `prop:palmminimal` | [A second-moment proof](minimal-inverse.tex) gives an inverse exponent strictly above one without the Gamma law, annular asymptotics or merger counting. |
| New `prop:visitcompare` | [Two independent applications of the marked estimate](visit-comparison.tex) give a summable spin-weighted visit deficit and a uniform rate of convergence of $B_R-\overline B_R$ before spatial asymptotics. The sharp correction from the supplement remains separate. |
| New (6) below | For mutually separated roots the simultaneous hit bounds in `eq:twoloss` and `eq:lossconn` hold with the quadratic power. The proof retains an exterior test through a switch and uses just a first local reciprocal. |
| `eq:invpower`, `eq:invM` | The passage to these estimates requires marking before normalization and preserving local tests. Application details below distinguish the equal-domain Palm estimate from the additional comparisons needed to retain an earlier surviving factor. |

The argument below derives a restricted mixing estimate from the marker construction on the **full** lattice. The fixed-fraction gaps in Section 2 of this note suffice for the inverse-only method. The rate in `prop:laplace` uses the stronger fixed-power gap of the manuscript. This isolates Section 8 from any pending checks specific to unequal graphs in `lem:partgap`, reduced laws in `thm:gap` or temperature comparison in `lem:tempTV`. Those checks remain essential elsewhere. All estimates in this note using `lem:hitexit`, `lem:neutral` or `cor:detnear` are conditional on their stated versions on equal graphs, including induced complements and graphs with trail edges removed. Neither the susceptibility equivalent nor a visit correction from an appendix is an input.

## 1. Which measure is being sampled?

For an edge $f$, the current weight is $J_f^{n_f}/n_f!$. The mass $\mathcal W^{xy,\varnothing}$ is the product of two weights divided by $(Z^\varnothing)^2$ and restricted to the indicated odd sets. Its mass is $G(x,y)$. The mass $W^{xy}(K)$ specifies the component of $x$ in the sum. For $x=y$ this is the component of a designated vertex in two sourceless currents, including a possible singleton. Erasing that designation would change the identities.

At fixed total with $n_f$ labelled units on each edge, summing the ordered colourings gives the factorial weights since $\binom{n_f}{a_f}/n_f!=1/(a_f!(n_f-a_f)!)$. On a visit to $p$ one may toggle an uncoloured path from $p$ to $y$ and obtain boundaries $xp,py$. Conversely each colour then connects its endpoints, interpreting coincidences by a trivial path. The total is unchanged. This proves for any bounded test $H$ of the component
\[
 \sum_K h^*(x)h^*(y)W^{xy}(K){\bf1}_{p\in K}H(K)
 =h^*(x)h^*(y)\mathcal W^{px,py}[H(C_p)].
\]
All source strings denote symmetric differences. Summing in $x,y$ gives a probability $\mu_p$, equal to the law of $C_p$ under two independent weighted currents at $p$. The underlying $\mu=\sum_{x,y}h^*(x)h^*(y) W^{xy}$ is translation invariant but has infinite total mass, so it cannot be sampled directly.

For a double sourceless current let $C_v$ be its component of $v$ and $d=1-G_{C_v^c}(0,h^*)$. As always a deleted endpoint has mass zero even if both endpoints coincide. Exposing $C_v$ and summing off it gives
\[
 \mathbb E(1-d)=\sum_{K:v\notin K}W^{0h^*}(K)=1-G(v),
 \qquad
 \mathbb E(1-d)^2=\mu_0(v\notin K).
\]
The first equality uses a single endpoint sum and the second uses two independent sums on the same complement. This direct proof of `eq:palmpair` needs no clock dynamics. Griffiths gives $0\le d\le1$, hence
\[
 m(v)=2G(v)-\mathbb E d^2,\qquad
 G(v)\le m(v)\le 2G(v),\qquad
 \tfrac14 (B_R-B_l)\le\overline B_R-\overline B_l\le B_R-B_l
\]
for $0\le l\le R$. Also $\overline B_0=1/4$. In particular $\mathbb E X_R=4\overline B_R$ for two independent Palm components. The bar is needed throughout the merger argument.

### Chain input

For a fixed $k$, `eq:manyvisit` with the $k+1$ labelled points, followed by summation over the two terminals, gives `eq:pathmu`. The order shift from $k$ to $k+1$ only affects the constant. A check of the underlying combinatorics is useful. Spin duplication gives `eq:cjn` by counting, on a connected component containing the two labelled sites, $2^{m-|K|+1}$ colourings of its $m$ units with prescribed first boundary and hence prescribed second boundary. This remains one on an isolated singleton. The derivative identity `eq:cjnH` follows by computing $\Phi_{,uvw}$ from `eq:cjn` for $uw$ and $vw$ separately and averaging. The induction on even coefficient degree in Section 4 therefore shows that every term kept by the paired differentiation is nonnegative. Each prescribed pair of derivatives at a visited site supplies a factor two. Repetitions are differentiated as distinct labels. For the split `eq:splitphi` at coincident $u=v$ use $\Phi_{,uu}=1+\Phi_{,u}^2$.

The exterior arc of an Euler tour from a departure to the next arrival at the vertex being split has no internal visit to that vertex. The two selected legs thus stay joined through that arc after the split, including the case of a loop. All other vertices stay connected to one of the two new vertices, which are connected to each other. Every surviving factor has even positive degree. Continuing produces one cycle, and removing the distinguished $xy$ link yields the required path. This proves the fixed-order bound used here, without sharp multiplicities or any estimate uniform in the order.

### Three visits with coefficient one

There is a direct finite proof of the exact bound `eq:threevisit` in [the accompanying proof](../proofs/three-visit.tex), with both terminals and the three marks allowed to coincide. It uses the fourth cumulant but no higher cumulant. [ThreeVisit.lean](../formal/ThreeVisit.lean) checks the following steps, under the sole coupling condition $J_e\ge0$ on each edge of the finite graph.

* In `three_mark_decompose` use boundaries $xijk$ and $yijk$. In the component $K$ of $x$ the first colour forces either one or three labels among $i,j,k$. With all three present switch $y,i$ followed by $j,k$. With only $i$ present switch $y,i$ and expose both outside currents. Thus `three_visit_identity` gives $H_xH_y=T+\sum_i D_i$ where $H_x=\langle\sigma_x\sigma_i\sigma_j\sigma_k\rangle$, $T$ is the three-visit mass, and $D_i=\sum_{K\ni i}W^{xy}(K)G_{D-K}(j,k)^2$. This counts distinct labels, including for $j=k$.
* Put $a_i=G(x,i)G(j,k)$ and $p_i=G(y,i)G(j,k)$. Then $d=\sum_i a_i-H_x=2I(x,i;j,k)$ and $e=\sum_i p_i-H_y=2I(y,i;j,k)$ are independent of the distinguished label. In `marked_survival_lower` expose the $jk$ component before the marked visit. The product of losses relative to $G(x,i)G(y,i)$ is nonnegative in each resulting domain. Thus for $P=a_i p_i$, $b=d p_i+e a_i$, $U=G(j,k)\sum_{K\ni i}W^{xy}(K)G_{D-K}(j,k)$ one has $2U\ge2P-b$.
* The Cauchy–Schwarz step $U^2\le P D_i$ gives $D_i-P+b\ge b^2/(4P)\ge de$ when $b<2P$. If $b\ge2P$, then $D_i-P+b\ge b/2\ge de/2$ by $d\le2a_i$, $e\le2p_i$. This covers $P=0$. Summing `three_diagonal_lower` over all three labels yields $T\le\sum_{i\ne j}a_i p_j-de/2$. Discarding the last correction gives `three_visit_upper` and the exact event form `three_visit` with six chains of coefficient one.
* In [Palm.lean](../formal/Palm.lean), `marked_pair_sq` gives `eq:palmsecondpath` with coefficient $12$ on each squared product when $G_Dh\le1$. The product law corresponds to two independent components with the original terminal weights. In `embedded_moments` an injective embedding of the sites, a summable nonnegative majorant $g$ of the spin correlation on differences, $\chi=\sum g>0$ and the presence of the tested box suffice for both finite second-moment bounds with constant $36$. In `eq:farcommon` all three differences avoid the smaller box. Dropping any of the three constraints before the change of coordinates need not give the squared bubble increment.

### From finite volumes to a law of finite subsets of the actual lattice

[The finite first-moment calculation](../formal/PalmLattice.lean) uses the two row masses $r_D(a)=\sum_x G_D(a,x)/\chi$. For $P$ sampled with the finite marked mass at $o$, write $d_C=r_D(o)-r_{D-C}(o)$ where $C$ is the double-sourceless component of $v$. Every row uses the full $\chi$. Then `visit_identity` and `visit_bounds` give
\[
 m_D(o,v)=2r_D(o)G_D(o,v)r_D(v)-\mathbb E d_C^2,\qquad
 r_D(o)G_D(o,v)r_D(v)\le m_D(o,v)\le 2r_D(o)G_D(o,v)r_D(v).
\]
For this identity use $\mathbb E d_C=G_D(o,v)r_D(v)$ and $0\le d_C\le r_D(o)$. The inequality passes to the limit without any convergence assertion about the entire pair of currents. The row limit follows by dominated convergence with $G_D(o,v)\le G(v-o)$ and $\sum G=\chi<\infty$. These are the actual free nearest-neighbour spin correlations defined by [FreeGraph](../formal/FreeGraph.lean) and [FreeLimit](../formal/FreeLimit.lean).

For the stronger convergence statement use the countable state space of finite subsets. The finite mass of a prescribed $K$ is
\[
 w_D(K)=\mathbf 1_{\{o\in K\subset D\}}\chi^{-2}
           \sum_{x,y\in K} W_D^{xy}(K).
\]
At a fixed $K$ this is decreasing for $D$ containing $K$. Indeed, by [ClusterExchange](../formal/ClusterExchange.lean) the raw contribution inside $K$ depends only on its internal bonds. The remaining factor is $(Z_{D-K}^{\varnothing}/Z_D^{\varnothing})^2$. This ratio decreases with each increase of the couplings. First increase only the deleted couplings, keeping the numerator fixed. Then increase the others and use `partition_ratio_le_one`. [ClusterInclusion](../formal/ClusterInclusion.lean) gives the comparison after common zero extension, including preservation of the precise component under embedding. [PalmVolume](../formal/PalmVolume.lean) gives the change of coordinates and $\mu_o(K)=\inf_{D\supset K}w_D(K)$ as the directed pointwise limit. No monotonicity of a visit event is inferred from the comparison for a prescribed set.

In [PalmLimit](../formal/PalmLimit.lean), `finitePalm_escape` uses for $S\subset D$
\[
 \sum_{K\not\subset S} w_D(K)
       \le \sum_{v\in D\setminus S}m_D(o,v)
       \le 2\sum_{v\in D\setminus S}G(v-o).
\]
Let $D$ increase to the lattice at fixed $S$. Since $\sum_K w_D(K)=r_D(o)^2\to1$ and the terms for $K\subset S$ are finite in number, this proves
\[
 1-\sum_{K\subset S}\mu_o(K)\le 2\left(\chi-\sum_{v\in S}G(v-o)\right).
\]
All finite sums of $\mu_o$ are at most one by the prescribed-component comparison. Let $S$ increase to obtain unit mass. The smaller of $w_S(K)$ and $\mu_o(K)$ is exactly $\mu_o(K)\mathbf 1_{\{K\subset S\}}$, so
\[
 \sum_K|w_S(K)-\mu_o(K)|\le
        4\left(\chi-\sum_{v\in S}G(v-o)\right).
\]
This is the unhalved variation norm of `finitePalm_tv`. In particular the limit exists for **every** bounded function of the entire finite component. The argument requires only $0\le\beta$ and summability of the actual two-point function. Summability at a particular temperature has to be supplied separately.

[Translation and mark transport](../formal/PalmTransport.lean) give a probability on ordered pairs of independent components. In `common_transport`, for any summable tested mass the two integrals
\[
 \mathbb E_{\mu_0\otimes\mu_0}\!\left[
 \mathbf 1_{\{p\in H\}}f(K-p,K'-p)\right],\qquad
 \mathbb E_{\mu_0\otimes\mu_0}\!\left[
 \mathbf 1_{\{-p\in H\}}f(K,K')\right]
\]
agree. Translation of the whole volume, including each terminal, and $\mu_p(K)=\mu_0(K)$ for $0,p\in K$ suffice. The finite symmetric sum is `common_annulus_transport`. Theorems `common_box_mean`, `common_second_moment`, `common_far_moment` now use the full lattice probability and give the exact clock $4\overline B_R$ and the bounds $36 B_{2R}^2$, $36(B_{2R}-B_L)^2$.

### Exact current representation and the cost of localisation

The connection to observed counts now has a separate proof. For a finite set $K$ and any finite volume $D$ containing $K$ and its nearest neighbours, the equality $C_o=K$ is determined by the bonds with both ends in $D$. Indeed a component equal to $K$ after restriction is closed for the full counts too, as all bonds incident to $K$ were retained. Conversely if the component is $K$ before restriction, the restricted component is a subset of $K$ and is therefore closed under every edge of the original counts. [PalmCylinder](../formal/PalmCylinder.lean) applies this fact in arbitrary finite ambient volumes and switches $xy,\varnothing$ to $ox,oy$. The latter event vanishes unless both terminals lie in $K$. Its free limit is exactly
\[
  \mu_o(K)=\frac{1}{\chi^2}\sum_{x,y\in K}
       \mathcal W^{ox,oy}\{C_o^{D}=K\}.
\]
Here the superscript $D$ restricts the **observation**, leaving the infinite-volume free current weights in force.

[The starred law](../formal/StarLaw.lean) on all lattice edges draws a terminal with mass $G(x-o)/\chi$ and the corresponding current. [PalmGlobal](../formal/PalmGlobal.lean) proves that two independent draws give exactly $\mu_o(K)$ for the probability of the prescribed component. Since $\sum_K\mu_o(K)=1$, the component is finite almost surely. `star_common_family` gives the arbitrary joint event on two such components under four independent starred currents, with mass $\sum_{(K,K')\in U}\mu_o(K)\mu_o(K')$. This identification needs neither a crossing bound nor a separately postulated infinite-current cluster law.

[The window construction](../formal/PalmArms.lean) keeps the terminal label, even when outside the observation window. One arm on the bonds of $D$ has point mass $\chi^{-1}\mathcal W^{ox}\{n|_{E(D)}=q\}$ at $(x,q)$. For two independent arms the probability of each fixed component already equals its limiting value when $D$ contains its collar. [PalmWeights](../formal/PalmWeights.lean) proves convergence against any bounded signed test from this eventual equality and the unit mass of the limiting distribution. For a lower bound use finite subsums against $1+f$ and for the upper bound against $1-f$. The same reasoning applies to two independent copies.

For the one-step argument let $A=\Lambda_L$, $B=\Lambda_l$, $C=\Lambda_m$, $R=\Lambda_U\setminus\Lambda_r$. Use one-arm joint variation $\delta$ for the counts in $E(B)$ and those outside $E(C)$, with the terminal integrated out. The observation window $D$ is otherwise arbitrary. For one pair of arms use error budgets
\[
\begin{aligned}
 \epsilon &\ge \Pr\{\exists z\in A:
       0\leftrightarrow_D z,\ 0\not\leftrightarrow_B z\},\\
 \eta &\ge \Pr\{\exists z\in R:\
      0\not\leftrightarrow_D z,\ z\leftrightarrow_D C\}.
\end{aligned}
\]
These are required for all sufficiently large $D$ at each fixed $\beta$ and choice of radii. The outer detector tests contact with $C$ using only edges outside $E(C)$. Edges wholly inside $C$ cannot affect contact with $C$. In particular the detector has no false negatives, and every false positive has a path in the complement of the root component. The inner detector can only miss vertices. [PalmDetector](../formal/PalmDetector.lean) proves the path statements by closure under positive bonds.

[The joint test comparison](../formal/PalmSplit.lean) tensors the one-arm bounds for two independent arms. When freezing a colour the test of the other colour is still a joint test of its inside and outside. The two-arm detector variation is at most $2\delta$. Replacing a detector by the actual set costs $2(\epsilon+\eta)$ in the joint expectation and again in the product expectation. This gives the estimate for the pair of entire subsets $K\cap A, K\cap R$ of a single component after the volume limit. Tensor two independent components and take the cardinalities of the intersections. Thus `countTV_detectors` gives unhalved joint variation at most $4\delta+8(\epsilon+\eta)$ for the two counts. The result still needs quantitative one-arm mixing and the upper bounds on the two detector probabilities. Separate marginal estimates cannot enter as substitutes.

[PalmErrors](../formal/PalmErrors.lean) extends the comparison to the actual infinite product in `countTV_global`. For every one-arm or two-arm cylinder the probabilities in the infinite product equal those used in `ArmTV` or in the detector error. For the inner error the observed event is contained in the global one as soon as $D\supset B$. For the outer error this implication alone would be false. A vertex joined to zero outside $D$ can appear in a separate component of the observed graph. Choose finitely many possible root components of total probability at least $1-\kappa$ and take $D$ containing all their collars. On these events the entire observed root component equals the actual one. Hence the observed outer error is at most its global analogue plus $\kappa$. Take the volume limit at fixed parameters, then let $\kappa$ decrease to zero. The resulting $4\delta+8(\epsilon+\eta)$ is unchanged. This proof only requires an eventual estimate on the one-arm variation for growing windows, and no uniformity of the tightness argument in $\beta$.

### One step of the Laplace recursion

The formal result here uses actual lattice components with $0\le\beta$ and $\sum G<\infty$. Assume integers $0\le L\le r\le U$. Put $A=\Lambda_U\setminus\Lambda_r$, $Z=|H\cap A|$, $D=\{p\in A:p+\Lambda_L\not\subset A\}$ and $w(S)=\sum_{p\in S}m(p)^2$. For $s\ge0$ let $P_r(s)=\mathbb E e^{-sX_r}$. In [PalmStrip](../formal/PalmStrip.lean) removal of marks in $D$ costs their count. For each remaining mark $p$, replacing $Z$ by $X_L(p)$ inside the exponential costs at most $s$ times the number of other marks $q$ with $|p-q|>L$. Every resulting ordered pair is counted in `eq:farcommon`. For the adjacent product $(e^{-sX_L}-e^{-sX_r})(1-e^{-sZ})$ remove $D$ in the second factor at cost $s|H\cap D|$. The rest costs at most $s^2$ times the same number of ordered far pairs, since the second mark lies in $\Lambda_r\setminus\Lambda_L$ and a retained first mark is more than $L$ away. These are deterministic inequalities, without conditioning on any mark. In [PalmEstimate](../formal/PalmEstimate.lean), averaging and transport give the corresponding errors $w(D)+36s(B_{2U}-B_L)^2$ and $s w(D)+36s^2(B_{2U}-B_L)^2$. The first compares $\mathbb E[Ze^{-sZ}]$ with $\mathbb E[Ze^{-sX_L}]$. If $r>0$, $r+L\le U$ and $G(p)\le C/n^2$ for all $n>0$, $p\notin\Lambda_n$, the two boundary strips give $w(D)\le8000 C^2 L/r$.

[Palms and separated tests](../formal/PalmStep.lean) uses `CountTV`, the unhalved norm in `eq:laplaceTV`. For each real $F$ bounded by one on the nonnegative quadrant the difference between its expectations at $(X_L,Z)$ and at independent copies of the two counts is at most $\delta$. For the marked expectation one caps $Z/a$ at $M>0$ before applying this estimate. Each cap error is at most $\mathbb E Z^2/(a^2 M)$.

More precisely `normalized_step` assumes $w(\Lambda_U)\le a$, $a>0$, $w(\Lambda_{2U}\setminus\Lambda_U)\le d\le a$ and the two successive mean increments between $L,r,U$ at most $2d$ each. Thus $B_{2U}\le 2a$ and $B_{2U}-B_L\le5d$. With any $u\ge0$, $s=u/a$, the Lean conclusions are
\[
\begin{aligned}
 |P_r(s)-P_U(s)-P_r(s)(1-\mathbb E e^{-sZ})|
   &\le s w(D)+\delta+904u^2(d/a)^2,\\
 |a^{-1}\mathbb E[Z e^{-sZ}]-(w(A)/a)P_r(s)|
   &\le w(D)/a+M\delta+288/M+904u(d/a)^2 .
\end{aligned}
\]
The $904$ includes $36\cdot5^2$ from the far pairs and $2^2$ from replacing $P_L$ by $P_r$ in the independent product. Choosing a polynomial cap and paying a superpolynomial mixing error would make the last two cap terms negligible. Verification of the actual mixing and mesh hypotheses remains separate from the one-step calculation.

### The discrete evolution and arbitrary inner cutoff in Lean

Consider a fixed finite terminal radius $U$, with $a=w(\Lambda_U)>0$. Write $P_r(s)=\mathbb E e^{-s X_r/a}$ in this paragraph, $Q_r(s)=\int_0^s P_r(u)\,du$, and $v_r=w(\Lambda_r)/a$. For each fixed finite observation $A$ the random count lies in $\{0,\ldots,|A|\}$. [PalmCalculus](../formal/PalmCalculus.lean) groups the countable component expectation into this finite sum before differentiating. A primitive of $e^{-sx/a}$ is $a(1-e^{-sx/a})/x$ when $x>0$ and $s$ at $x=0$. Integrating an error uses the mean value theorem, including at $s=0$.

With $z$ the next radius after $r$, $\Delta=v_z-v_r$, and the previous one-step conventions, [PalmEvolution](../formal/PalmEvolution.lean) gives the simultaneous bounds
\[
\begin{aligned}
 |P_r-P_z-P_r\Delta Q_r|&\le b(1+s)^2,\\
 |Q_r-Q_z-\Delta Q_r^2/2|&\le b(1+s)^3,\qquad
 b=2w(D)/a+\delta+M\delta+288/M+1808(d/a)^2 .
\end{aligned}
\]
The first uses the integral of the marked estimate. The second integrates the first by $(Q_r^2/2)'=Q_r P_r$.

The comparison curves are $p(v,s)=(1+vs/2)^{-2}$ and $q(v,s)=s/(1+vs/2)$. [PalmCurve](../formal/PalmCurve.lean) uses $h=\Delta q(v,s)/2$. The next curve values are $p/(1+h)^2$ and $q/(1+h)$, giving the same bounds with $b=\Delta^2$. If $\Delta s\le1$ the primitive update contracts on $[0,s]$. The mixed term in the first comparison is controlled by telescoping with $\phi(v)=v/(1+vs/2)$,
\[
 \Delta p(v,s)=(1+h)(\phi(v+\Delta)-\phi(v))
                   \le 2(\phi(v+\Delta)-\phi(v)).
\]
Thus [PalmStability](../formal/PalmStability.lean) propagates
\[
 |Q_r-q(v_r,s)|\le e(1+s)^3,\qquad
 |P_r-p(v_r,s)|\le e[(1+s)^2+2\phi(v_r)(1+s)^3]
\]
by increasing $e$ by $b+\Delta^2$. The bracket is at most $5(1+s)^2$ when $v_r\le1$. At the starting radius one may set $e=v_r$. Indeed both transforms lie between $1-v_rs$ and one, and their primitives between $s-v_rs^2$ and $s$. This avoids the second-order Taylor estimate at the first two positive clock thresholds. The second moment for the marked comparison is still needed.

Here are all mesh conditions in [PalmMesh](../formal/PalmMesh.lean). Use a nondecreasing sequence of radii $R_0,\ldots,R_{n+1}=U$ with a constant extension allowed beyond $n+1$. In the paper these are $r_1,\ldots,r_N$ with $n=N-2$. For $0<d\le a$, $nd\le a$, write $\tau=d/a$, and require $w(\Lambda_{R_1})\le3d$. At each triple $L,r,z=R_i,R_{i+1},R_{i+2}$ with $0\le i<n$ require the two consecutive mean increments at most $2d$, the next doubling increment $w(\Lambda_{2z}\setminus\Lambda_z)\le d$, $w(D)\le a\tau^2$, and joint count variation at most $\tau^4$. Take $M=\tau^{-2}$, so that $b\le2100\tau^2$. Each step increases $e$ by at most $2104\tau^2$. Up to the endpoint $e\le 2107\tau$ for $2s\tau\le1$. For larger $s$ the trivial bound by one suffices. This proves for every $s\ge0$, $1\le j\le n+1$,
\[
     |P_{R_j}(s)-p(v_{R_j},s)|\le10535\tau(1+s)^2.
\]
In particular the last radius has $v_U=1$. The named premise `Mesh` contains the five inequalities on each consecutive triple. It cannot be inferred from the lattice definitions alone.

[The annulus result](../formal/PalmAnnulus.lean) adds one whole-exterior comparison of joint count variation at most $\tau$ for $R_i,R_{i+1},U$ at each $i<n$. With $Z=X_U-X_{R_{i+1}}$ this gives $|P_{R_{i+1}}\mathbb E e^{-sZ/a}-P_U|\le4s\tau+\tau$ by replacing the inner observation by the previous one and then restoring it. Divide the difference by the **deterministic** $p(v_{R_{i+1}},s)$ after substitution. This costs at most $(1+s)^2$. Between mesh points the transform and its reference curve each change by at most $s$ times the change in mean fraction. For $r\le R_1$ omit the entire inner part at cost at most $3s\tau$. In the convention of `eq:annular`, `mesh_annular_visits` concludes for every $r\le U$ and $u\ge0$,
\[
 \left|\mathbb E e^{-u(X_U-X_r)/(2\overline B_U)}
       -\left(\frac{1+u\overline B_r/\overline B_U}{1+u}\right)^2\right|
       \le 21100\tau(1+2u)^4 .
\]
These finite-radius conclusions are conditional on the stated mesh estimates. No critical equivalent for either bubble is assumed. The choice of the mesh, the spin inputs used to bound its spacings and the quantitative current comparison remain separate analytic obligations.

### From the annulus transform to the reciprocal

[PalmTail](../formal/PalmTail.lean) and [PalmIteration](../formal/PalmIteration.lean) use a second, much coarser set of radii. For $0\le\sigma<2$ choose $D>4$ with $120D^\sigma\le D^2$. At levels $w_i=bD^i$ choose $R_i\le r_i\le R_{i+1}$ and put $a'=a_{R_{i+1}}$. The other four premises of `TailMesh` at each $i<n$ are
\[
 a'\ge w_{i+1},\qquad
 4D a_{r_i}\le9a',\qquad
 |\mathbb E e^{-DZ_i/a'}-p_{\rm ann}(a_{r_i}/a',D)|\le D^{-2},\qquad
 \mathrm{TV}(X_{R_i},Z_i)\le c/w_{i+1}^2,
\]
where $Z_i=X_{R_{i+1}}-X_{r_i}$, $p_{\rm ann}(v,s)=((1+vs/2)/(1+s/2))^2$, and TV again means the distance between the joint law and the product of its own marginals. For $1\le u\le w_i$ the exponential test gives $\mathbb P(Z_i\le u)\le3(19+1)/D^2$. For the induction bound $C(u/w_{i+1})^\sigma$, the previous probability times $60/D^2$ costs half that bound. The additive error costs at most the other half provided $2c\le C$. The initial step and $u>w_i$ need $b^\sigma,D^\sigma\le C$. When $R_n\le U$ and $0<a\le D w_n$, the resulting bound is $C D^\sigma (u/a)^\sigma$ for $X_U$ at every $u>0$, including $u<1$ by the common root.

[PalmMoment](../formal/PalmMoment.lean) works on any countable probability space with $X\ge1$ on the support. From $\mathbb P(X\le u)\le C'(u/a)^\sigma$ one obtains
\[
 \mathbb E (a/X)^p\le 1+\frac{C'2^p}{1-2^{p-\sigma}}
 \qquad(0\le p<\sigma)
\]
by a finite dyadic sum ending beyond $a$. The bound transfers to another positive count $Y$ if the small-count probabilities for $u\ge1$ increase by at most $\delta a^{-\sigma}$, replacing $C'$ by $C'+\delta$. Applications to other laws must still establish this error. Conditioning on a rare event does not preserve this premise automatically.

[PalmReciprocal](../formal/PalmReciprocal.lean) uses the primitive directly. At $a=a_U\ge1$ and $s=a^{1/4}$ the excess of $\mathbb E[a/X_U]$ over $Q_U(s)$ is at most $s^{1-p}B$ for $1\le p\le2$ with $\mathbb E[(a/X_U)^p]\le B$. Here $B$ denotes the moment bound only. The mesh primitive error is at most $2107\tau(1+s)^3$ and $2-s/(1+s/2)\le4/s$. If $\epsilon\ge0$, $p\ge2-4\epsilon$ and $\tau\le H a^{-1+\epsilon}$, the error of $2\overline B_U\mathbb E[1/X_U]$ from one is bounded by $(B+16856H+4)a^{-1/4+\epsilon}/2$.

[PalmFull](../formal/PalmFull.lean) and [PalmInfinity](../formal/PalmInfinity.lean) keep the same probability law. Let $T=B_\infty-B_U$ now denote the ordinary spin bubble tail. Then $a_\infty-a\le4T$. Switching the transform to the full count and full clock costs at most $8sT/a$ in addition to the finite bound. The annular analogue costs at most $12sT/a_\infty$, uniformly in the inner cutoff, by truncating that cutoff to $\min(r,U)$. For the reciprocal, a first moment alone does not suffice after multiplication by $a$. Compare the two primitives first at the common clock $a$, paying at most $s^2(a_\infty-a)/a$. The two discarded tails cost at most $2s^{1-p}B$ since $X_\infty\ge X_U$. Under $4T\le a$ and $4T/a\le H a^{-1+\epsilon}$, `full_reciprocal_rate` gives
\[
 \left|2\overline B_\infty\,\mathbb E[1/X_\infty]-1\right|
 \le (3B+16858H+4)a^{-1/4+\epsilon}.
\]
These are finite-parameter inequalities. Their uniform use near criticality requires the declared error budgets and a mesh satisfying the geometric premises.

### Deriving the two meshes on the actual lattice

The extra modules now supply the two mesh constructions above. They do not assume the mean increment or annular transform at any chosen radius. Fix $0<\epsilon<1$, let $A$ be the pointwise infrared constant and $C$ the constant in the ordinary slide
\[
 (B_r-B_L)\log L\le C B_L(\log r-\log L),\qquad 2\le L\le r/2.
\]
Use $a_r=4\overline B_r$ throughout. [PalmGrowth](../formal/PalmGrowth.lean) proves that with
$K=\max(324,2500A^2,(2/\log 2)2500A^2,4C)$
one has $a_1\le K$, $a_{2r}-a_r\le K$ for $r\ge1$, and both
\[
 a_r-a_L\le K\log(r/L), \qquad (a_r-a_L)\log L\le K a_L\log(r/L)
\]
in the range of the slide. [PalmClock](../formal/PalmClock.lean) takes the first integer satisfying the threshold or reaching $U$. At every threshold $x\in(K,a_U]$ the mass lies in $[x,x+K]$. On the fine mesh the final radius is exactly $U$. For $N=\lfloor a_U^{1-\epsilon}\rfloor\ge2$ use $n=N-2$, $d=a_U/N\ge a_U^\epsilon$, $d/a_U\le2a_U^{-1+\epsilon}$. If $4K\le d$, successive mean jumps are between $d/2$ and $2d$, forcing more than a doubling.

In [PalmGap](../formal/PalmGap.lean), $J=\log r$, $D=\min(\log(r/L),J/2)$, $G_0=2+8K$. Suppose $a_L\le2a$, $a^\epsilon\le d\le a$ and $a_r-a_L\ge d/2$. Then $a^\epsilon\le G_0 D$ and $a^\epsilon J\le a G_0 D$. This gives $J^\epsilon\le G_0D$ by splitting at $J=a$. The sole joint count discrepancy assumed in `PowerMix` is
\[
 \mathrm{TV}(X_L,X_z-X_r)\le (G_0 J)^{-4/\epsilon}
\]
for all $2\le L$, $2L\le r\le z\le U$ with $J\ge M$ and $J^\epsilon\le G_0 D$. Here $M$ is fixed uniformly in temperature. The displayed error costs at most $a^{-4}$. The explicit lower restrictions on $a$ in [PalmWidth](../formal/PalmWidth.lean) are
\[
 \max(1,8000 A^2)\le a,\qquad
 \max(4K,G_0M)\le a^\epsilon,\qquad
 4G_0/\epsilon\le a^{\epsilon/2},\qquad 2\le a^{1-\epsilon}.
\]
These hold eventually. The log inequality $\log a\le a^{\epsilon/2}/(\epsilon/2)$ gives $a^2L\le r$, hence the strip cost at most $1/a$. [PalmGrid](../formal/PalmGrid.lean) applies these estimates at $a=a_U$ for both a single shell and the whole exterior. The transform and arbitrary-inner-cutoff errors are at most $21070 a^{-1+\epsilon}(1+s)^2$ and $42200 a^{-1+\epsilon}(1+s)^4$ respectively.

For the coarse ladder use ratio $D_0>4$ and level $v=bD_0^i$. [PalmLadder](../formal/PalmLadder.lean) takes the first passages of $v,2v,D_0v$. The same gap proof applies with $a=d=v$, giving variation $v^{-4}\le D_0^2/(D_0v)^2$. The first level $b$ must satisfy the previous lower restrictions and $42200(1+D_0)^4D_0^2\le b^{1-\epsilon}$. This gives the required annular error at $s=D_0$ for all steps. Below level $b$ an empty ladder and the trivial probability bound work. In [PalmPower](../formal/PalmPower.lean) the constants in the uniform tail, moment and reciprocal theorems precede temperature and final cutoff in the quantifiers. The full reciprocal additionally requires the two explicit tail inequalities above. No extra change-of-law estimate is built into any ladder.

### Reducing joint count variation to the geometric inputs

The following are all the current comparisons at the point of use. Write $U^2\le H\chi$, $H>0$, with $U\le\rho$ in the manuscript. Fix $p\ge0$, a log threshold $B$ and $c>0$. All observations and finite windows are under the actual free infinite current. A finite window here does not impose a free boundary on the observed counts.

* On two starred arms from the origin, charge any missed member of $\Lambda_L$ when paths are required to stay inside $\Lambda_l$. The required probability for $2\le L<l\le U$ is at most $H(\log l)^p(L/l)^{1/2}+Hl^2/\chi$. This is the use of `cor:detnear` with both terminals outside $\Lambda_{4l}$, plus the cost of discarding near terminals.
* Charge any exterior site in $\Lambda_z\setminus\Lambda_r$ off the root component but connected to $\Lambda_m$. For $m\ge1$, $\log m\ge B$ and $32m\le r\le z\le U$ the bound needed is $H(\log r)^p(m/r)^2$. This is the use of `lem:neutral` in the complement.
* For one weighted arm with root zero and $2\le l<N\le U$, $\log N\ge B$, $D'=\min(\log(N/l),(\log N)/2)$ and $(\log N)^\epsilon\le5G_0D'$, require $H\exp(-c(D')^{1/4})$ for the joint discrepancy of the inside and both-endpoints-outside restrictions against their product. Only the case of `eq:bettercov` on the full graph with ordinary weighted terminal is used. The test is arbitrary signed and bounded by one. It need not observe the terminal.

[PalmScales](../formal/PalmScales.lean) takes $l=\lfloor r e^{-3D/4}\rfloor$, $N=\lfloor r e^{-D/2}/2\rfloor$, $m=2N$. The even choice changes the manuscript radius by at most one and avoids a second floor. For $D\ge40$ it proves all the ordering conditions, $\log N\ge J/2$, $D'\ge D/5$, $\log(l/L)\ge D/5$ and $\log(r/m)\ge D/2$. [PalmExterior](../formal/PalmExterior.lean) proves that the detector observes only allowed exterior bonds. In [PalmDecay](../formal/PalmDecay.lean), [PalmMix](../formal/PalmMix.lean) and [PalmArmGap](../formal/PalmArmGap.lean) let $q=4/\epsilon+1$. Above a uniform log threshold, the three costs are bounded by $(H+H^2)J^{-q}$, $HJ^{-q}$ and $H2^qJ^{-q}$ respectively. This uses $J^p e^{-D/10}\le J^{-q}$ and the power gap. After the four-arm product and both restorations of the marginal laws, the factor is $4H2^q+8(H+H^2+H)$. Increasing the log threshold absorbs this factor and $G_0^{4/\epsilon}$. The statement `local_to_inputs` now leaves precisely the three comparisons just listed, spin summability, the pointwise and sliding spin bounds and $U^2\le H\chi$. The later lattice specialization below supplies those inputs.

[The sliding susceptibility estimate](../formal/PalmSlide.lean) $S_m/m^2\le T S_l/l^2$ for $1\le l\le m$ is the input of Aizenman–Duminil-Copin v4, Theorem 5.6, (5.24), in four dimensions. Its factor $1/\beta$ belongs in $T$ and is uniformly bounded on $[\beta_c/2,\beta_c]$. [PalmSpin](../formal/PalmSpin.lean) uses the lattice MMS proof directly. Averaging over $\Lambda_{\lfloor m/4\rfloor}$ and iterating Cauchy–Schwarz in a shell gives both spin bounds above. [A separate note](sliding-rp.tex) gives a real-space derivation of the sliding susceptibility itself by reflection positivity. It uses signed pairs of boundary labels and exact double telescoping. The comparison is an existing theorem, and no claim of novelty of its proof is made.

### Real-space infrared and gradient estimates on the actual lattice

[The reflection argument](sliding-rp.tex) is now formalized using [signed spin reflection positivity](../formal/Reflection.lean) and [lattice MMS](../formal/MMS.lean). All reflections used for the signed quadratic forms pass through sites. Each signed pair has the same displacement length on the two sides of its centre. The self-terms are normal differences. The mixed term is a transverse second difference and can have either sign. [SlidingPairs](../formal/SlidingPairs.lean), [SlidingPlanes](../formal/SlidingPlanes.lean), [SlidingSum](../formal/SlidingSum.lean) and [SlidingDiff](../formal/SlidingDiff.lean) bound its absolute value by averaging the reflecting plane with triangular weights. The double sum telescopes exactly. [SlidingTransverse](../formal/SlidingTransverse.lean) uses sign symmetry in the polarization identity to keep only one axial and one diagonal term.

[SlidingShell](../formal/SlidingShell.lean) and [SlidingTail](../formal/SlidingTail.lean) sum the transverse derivative in finite slices, using $U=\sup_{k\ge1}S_{kr}/(kr)^2$ in the tail. [SlidingConvex](../formal/SlidingConvex.lean) and [SlidingRange](../formal/SlidingRange.lean) compare the resulting two-layer difference to a long secant. [SlidingAbsorb](../formal/SlidingAbsorb.lean) takes $M=10^4$, $L=10^{18}$ to absorb the error. [SlidingInfrared](../formal/SlidingInfrared.lean) uses subcritical summability only to start the supremum estimate, then applies left continuity to finite spin sums. Its theorems `actual`, `slide` and `infrared` now supply the sliding susceptibility, the ordinary bubble slide and the pointwise critical majorant with no spectral or additional analytical hypothesis. The constants are intentionally crude. No assertion about a sharp Fourier equivalent follows from this argument.

[SlidingFirst](../formal/SlidingFirst.lean) uses the two-step axial telescoping argument suggested in the spatial audit. For $x_i=m\ge1$ and any transverse coordinates, $m(G(x)-G(x+e_i))\le15G(\lfloor m/2\rfloor e_1)$. [SlidingUnit](../formal/SlidingUnit.lean) transfers to a step in an arbitrary direction by reflecting across the coordinate diagonal. [SlidingGradient](../formal/SlidingGradient.lean) sums along a shortest path inside the displacement box and proves `eq:grad` in the exact global form
\[
 \exists C>0\ \forall\,0\le\beta\le\beta_c,\quad
 4|x|\le |z|\ \Longrightarrow\
 |G_\beta(z-x)-G_\beta(z)|(1+|z|)^3\le C |x|.
\]

### Removing the thermal cutoff and testing the actual currents

[Cutoffs](../formal/PalmCutoff.lean), [bubble tails](../formal/PalmBubbleTail.lean) and [power conversion](../formal/PalmRate.lean) use $T=\log(1/t)$, $U=\lfloor t^{-1/2}T^{-100}\rfloor$, $V=\lfloor t^{-1/2}T^2\rfloor$, $A=w(\Lambda_U)$ and $D=B(t)-B_U$. Both inequalities $U^2 t\le T^{-1}$ and $4V^2t\ge T^4$ hold eventually. The region outside $V$ costs at most a constant times $T^{-3}$ by the pointwise infrared estimate and the coarse susceptibility upper bound. Relative sliding between $U$ and $V$ gives
\[
 D \le C_1 T^{-3}+412 C_{\rm slide}B_U\log T/T.
\]
Thus $B_U/B\to1$ without a divergence assumption. Since $1\le B_U\le A\le 4B=O(T)$, for each $0<\varepsilon\le1$ we have eventually
\[
 4D\le A,\qquad 4D/A\le C_\varepsilon A^{-1+\varepsilon},\qquad B\le2A.
\]
These are the two full-count transfer conditions and a conversion factor. The proof uses the ordinary spin tail and the upper bound on the visit clock. It never substitutes the ordinary bubble for the visit bubble inside a leading coefficient. Divergence of $A$ follows separately under the explicitly stated `DP13` input.

[Finite comparison](../formal/PalmComparison.lean) restricts the weighted joint current test to the homogeneous lattice and a fixed root at zero. The normaliser is $1/\chi$ for every terminal and every finite volume $S$. [Drawing a terminal](../formal/PalmDraw.lean) permits the inner test to depend on $S$. For $|f_S|\le1$ converging pointwise on a fixed count window, the absolute projected current mass at terminal $x$ is bounded by $G(x)$ before normalisation. Dominated convergence over terminals thus applies twice to a product of copies even with an arbitrary joint test. [The observed law](../formal/PalmObserved.lean) checks the two support restrictions bond by bond, then transfers the total-variation error to the actual arm observations unchanged. The resulting joint bound for the count test is $4\delta+8(\eta+\xi)$ when $\delta$ is the one-arm bound and $\eta,\xi$ are the pair detector error probabilities.

[Event transfer](../formal/PalmEvents.lean) and [finite embedding](../formal/PalmEmbedded.lean) treat the two starred currents in the infinite product, using component convergence for the full explored component at zero in the first detector and for those at zero and the finitely many observed remote sites in the second detector. For each fixed summable temperature the domination before terminal normalisation is $G(x)G(y)$. Limits are taken before varying temperature or observed radii.

* [Inner misses](../formal/PalmMiss.lean) are contained in the finite pair path event as soon as $\Lambda_L\subset S$. The terminal row sum is at most one at every vertex. The resulting error is $K\log^{16}(l+2)\sqrt{L/l}$ directly, without discarding any nearby terminal.
* [Outer extras](../formal/PalmExtra.lean) are controlled by a neutral count on the same uncoloured sum. From an offending path between $\Lambda_m$ and a vertex $z$ at distance at least $M\ge32m$, first stop at $M/2$, then retrace to $2m$. The local component of the resulting segment belongs to the full component of $z$. Touching either single-current root component would connect $z$ to the root in the sum, contrary to the detector failure. The count therefore includes this component even for repeated terminals. The bound before averaging includes both source correlations, so summing against the normalised terminal weights costs at most one. The error is at most $C(m/M)^2\log^8(m+2)\log^8(M+2)$.
* [Uniform detectors](../formal/PalmDetections.lean) combines these estimates with the critical infrared majorant and the sharp envelope derived under `DP13`. The exponent $p=16$ and all sufficiently large constants in `Detectors` work for all $0\le\beta\le\beta_c$ with summable $G$, every cutoff $U$ and every specified radius. This argument does not itself discharge the finite joint one-arm mixing premise.

### Actual lattice conclusions through the common-root theorem

[The lattice input proof](../formal/PalmActual.lean) uses `dp_lattice` and [the ordinary arm comparison](../formal/GridPalm.lean) to discharge the preceding spin and geometric requirements. The finite cutoff satisfies $3856 C_{\rm IR}\big(32(U+1)\big)^2t<1$ eventually. All constants for the two detectors and the exponential comparison are chosen before $t$. The real-space infrared proof also controls the coarse susceptibility and the power gap. For fixed $0<\varepsilon<1$ the theorem `actual_inputs` produces one power-mixing constant working eventually up to $U=\rho(t)$. The actual lattice corollaries below have no remaining `DP13`, mesh or mixing premise.

* [Box rates](../formal/PalmTransformRate.lean), [full rates](../formal/PalmInfiniteRate.lean) and [thermal specialization](../formal/PalmThermal.lean) prove `laplace_lattice`. With $a_R=\sum_{p\in\Lambda_R}m(p)^2=4\overline B_R$, where $X_R$ counts full-component intersections in the box, the error for $sX_R/a_R$ is at most $C_\varepsilon a_R^{-1+\varepsilon}(1+s)^2$. For $(X_R-X_r)s/(2\overline B_R)$ the comparison transform is $\big((1+s\overline B_r/\overline B_R)/(1+s)\big)^2$ and the error is at most $C_\varepsilon a_R^{-1+\varepsilon}(1+2s)^4$. Both hold for every $s\ge0$, all integer $0\le r\le R\le\rho$ and separately for $R=\infty$ with any finite $r$. Small clocks are covered directly by bounds between zero and one. In [PalmRadii](../formal/PalmRadii.lean) the uniform small-error statement allows arbitrary roots and bounded intervals of $s$. To show that a large radius makes its clock large uniformly, first fix a subcritical temperature with $B_{\rho}$ large, then use monotonicity of the ordinary spin correlations for temperatures closer to criticality. This avoids a monotonicity assumption on $m$.
* [The lower-tail result](../formal/PalmLower.lean) uses the exponent iteration and the annular transform at a fixed ratio before estimating any inverse moment. At a fixed $0\le\sigma<2$, `lower_all` bounds $\mathbb P(X_R\le u)$ by $C_\sigma(u/B_R)^\sigma$ for every $u>0$, every finite $R$ and $R=\infty$, uniformly for small $t$. The iteration itself uses $a_{R\wedge\rho}$. Since $B_R\le2a_{R\wedge\rho}$ and $X_R\ge X_{R\wedge\rho}$, the clock conversion costs at most $2^\sigma$, even at infinity. Then `inverse_all` bounds $\mathbb E(B_R/X_R)^p$ for $0\le p<2$ by picking $\sigma>p$ and summing on dyadic intervals. These statements concern full components observed in a box. Restricting the paths to the box is an additional operation.
* `reciprocal_lattice` gives $|2\overline B\,\mathbb E(1/X)-1|\le C_\varepsilon B^{-1/4+\varepsilon}$ for every fixed $0<\varepsilon<1/4$. `g_upper_rate` applies [the supplemented hit bound](../formal/ReciprocalUpper.lean) and `g_bubble_upper` gives $0\le g\le4/B$ eventually. This use of $g$ requires no converse comparison.
* [The count measure](../formal/PalmLawMeasure.lean) is the countable sum of atoms at $X/(2\overline B)$ weighted by the product of the two rooted laws. [The target measure](../formal/PalmGammaLaw.lean) is Mathlib's Gamma distribution at shape two and rate one. Its density is $x e^{-x}\mathbf1_{x>0}$ and the transform is $(1+s)^{-2}$ by changing the rate. [Polynomial tests](../formal/PalmPolynomial.lean) and [the weak criterion](../formal/PalmWeak.lean) give a direct proof for every bounded continuous $f$. Replace $f(x)$ by $f(x)e^{-\lambda x}$ for fixed small $\lambda>0$. This is continuous as a function of $e^{-x}$ on $[0,1]$ after extension by zero. Approximate by polynomials and use convergence at nonnegative integer parameters. The damping error is bounded in expectation by $\|f\|_\infty(1-\mathbb E e^{-\lambda X/(2\overline B)})$, which can be made arbitrarily small using the limiting transform. [PalmGamma](../formal/PalmGamma.lean) proves `intersections z` in the topology of probability measures and separately proves the reciprocal limit, for every root $z$. The auxiliary total function `countProbability` takes the value $\delta_0$ outside the nonnegative summable parameter region. `countProbability_eq` identifies its actual count measure throughout the region used in the limit.

### Uniform local inverse moments at an arbitrary root

`Cylinder.invlocal` proves both inequalities in `eq:localinverse`
for independent full-space probability laws. Write $M=\lfloor s\rfloor$,
$U=\lfloor s^\delta \rfloor$ and assume $M\le \rho (t)$, $0<\delta <1$.
The thresholds on $s$ and $t$ are independent. The root, all four
terminals, and every integer $1\le R\le U$ can be chosen after the
thresholds. `Cylinder.terminal_local_inverse` covers every inverse
power $0\le p<2$, with `invlocal` giving $p=1+\kappa$.
The clock here is the **ordinary** spin bubble. The visit clock is used
upstream of `PalmEstimate.lower_tail`.

The terminal measure `terminalQuad` pairs four `Modified.draw` laws
in the supplied order. `Grid.Admissible` allows the constant weight
$\chi ^{-1}$, a point $x$ at max-distance $D\ge M$ from the root $o$
weighted by $G(x-o)^{-1}$ provided
$G(x-o)(1+D)^2\log(2+D)^{C_0}\ge c_0>0$, or the exponential tilt
normalised by its summable tilted row. Its additive form `l` obeys
$M|l(z)|\le C_0|z|_\infty$. The Euclidean hypothesis of the paper suffices
after doubling the fixed constant because $|z|_2\le 2|z|_\infty$ in four
dimensions. The change of this constant does not worsen the endpoint
lower test for sufficiently large $M$. Depletion and conditioning on
other events require their own comparisons.

Here is a common choice of detector for the entire range of $R$.
Count the intersections of paths restricted to $o+\Lambda_U$ in the
smaller $o+\Lambda_R$. Let $W=\lfloor \sqrt{U}\rfloor$ and $L=\min(R,W)$. Under ordinary
weighted currents, this count is at least the global count in
$o+\Lambda_L$ unless one of the two arms misses such a site through
restriction. `localLow_star` uses the unconditional path bound and
translation. It pays at most $2K\,\mathrm{pathProfile}(L,U)$, with
no extra charge for a short terminal. Changing the four independent
laws costs at most $4\,\mathrm{logPrice}(U,M)$, by a telescoping
comparison of the entire bounded event, without splitting that event
into independent factors. The two errors together are
$O((\log U)^{-2})$ uniformly since $L\le \sqrt{U}$ and the outer log gap
is at least $\sqrt{\log M}$. Sliding gives $B_M\le C_\delta B_W$ and hence
$B_R\le C_\delta B_L$. For $R=U$ one may use $B_M$ directly. Both
target bubbles are at most $C'_\delta \log U$. Thus for $u\ge 1$ the
additive errors are absorbed into $C(u/B)^\sigma$ for $0\le \sigma <2$,
using the chosen target bubble $B$. For $u<1$ the count includes
the root and the event is empty. Finally choose $p<\sigma <2$ and apply
`valueWeights_inverse`, a dyadic estimate on the integer-valued count.
This gives the required local inverse moments uniformly.

### Earlier argument by paired differentiation

The [inverse-only route](minimal-inverse.tex) needs the kernel of two marked sites and the root. There is a finite-graph proof for exactly three labelled visits $o,p,q$ that avoids the all-order coefficient induction. Write $\Phi_{D}[A]$ for the derivative of $\Phi_D$ at the list of labels $A$, at zero field. In the duplication identity for $\Phi_{D,xy}$ differentiate at $o,o,p,p,q,q$. For every even nonempty sublist in that differentiation the coefficient of $\Phi_D-\Phi_{D-K}$ is nonnegative by elementary formulas and Griffiths. Indeed a pair gives $G$. A sublist of size four has a repeated label, and the full list has three repeated labels. The identity $\Phi_{,aa}=1+\Phi_{,a}^2$ gives
\[
   \Phi[a,a,b,c]=2G(a,b)G(a,c),
   \qquad
   \Phi[o,o,p,p,q,q]=16G(o,p)G(o,q)G(p,q).
\]
The difference remains nonnegative if some labels coincide. As a function of all field variables $\Phi_{D-K}$ is independent of the deleted fields. Restricting the exponential derivative to the partition into the three designated pairs gives
\[
    8\sum_{K\supset\{o,p,q\}} W_D^{xy}(K)
            \le \Phi_D[x,y,o,o,p,p,q,q].
\]
Odd blocks vanish. No signs for coefficients of arbitrary order enter this step.

Split the right side at $o,o$ by the same identity. The six remaining legs split as $1+5$, $5+1$ or $3+3$, giving respectively $6,6,20$ terms. In each case with a degree-six factor, it still contains one of the designated pairs $p,p$ or $q,q$ in full. Split at such a pair, giving eight terms of degrees two and four. Now a degree-two factor is $G$ and every degree-four factor is $2I\le2GG$ in **any** pairing. To choose the pairings, draw one vertex for each factor with its labelled legs. Connect the two occurrences of each of $o,p,q$ and leave $x,y$ as distinct open ends. Each split preserves connectivity because its splitting pair stays linked across the two new vertices. Trace an Euler trail from the $x$ end to the $y$ end. Pair the legs at each degree-four vertex according to the two passages of that trail. Every final product thus has exactly the form of a chain from $x$ to $y$ through all three labels, including zero-length steps if sites coincide. The coefficient bound before dividing by eight is $12\cdot8\cdot2+20\cdot4=272$. In particular
\[
 \sum_{K\supset\{o,p,q\}}W_D^{xy}(K)
 \le 34\max_{\pi\in S_3}
        G_D(x,z_{\pi(1)})G_D(z_{\pi(1)},z_{\pi(2)})
        G_D(z_{\pi(2)},z_{\pi(3)})G_D(z_{\pi(3)},y),
 \qquad z=(o,p,q).
\]
Replacing the maximum by a sum, integrating $x,y$ against $h^*$, and taking $o=0$ proves the desired rough three-site bound. Squaring it for two independent rooted components gives the second-moment path estimate in [the inverse proof](minimal-inverse.tex).

## 2. A restricted route to the mixing needed for Section 8

Here is a quantitative alternative within the repeated-insertion method of [proofs/mixing.tex](../proofs/mixing.tex). Only fourth moments are required for this step. It avoids the partition ratio comparison and any change of graph in the tested-switch identity.

Let $J=\log N\to\infty$, $2\le n<N\le\rho_2=t^{-1/2}T^{-4}$, and $\log(N/n)\ge c_0J$ for fixed $c_0>0$. Use exactly the full-lattice terminal choices of `thm:nearmix`, including points $|y|\ge N$ with $G(y)\ge c_1\langle y\rangle^{-2}\log^{-C_1}(2+|y|)$ and real tilts with $\|\lambda\|_2 N\le C_1$, $C_\lambda<\infty$. Here $\langle y\rangle=1+|y|$. Write $\nu_{pY}$ for the single-current probability with root $p\in\Lambda_n$ and terminal $Y$, normalized by $f_Y(p)=G(p,h^Y)$. Denote the inner and outer restrictions by $I=\mathcal I_n$ and $O=\mathcal O_N$. In the TV norm of the manuscript, uniformly in $p,Y$,
\[
 \begin{aligned}
 \|\nu_{pY}|_I-\nu_{p*}|_I\|&=O(J^{-2}),\\
 \|\nu_{pY}|_O-\nu_{0Y}|_O\|&=O(J^{-2}),\\
 \|\nu_{pY}|_{I,O}-\nu_{pY}|_I\otimes\nu_{pY}|_O\|&=O(J^{-2}).
 \end{aligned}
\]
This weaker estimate suffices for every use in Section 8, including the stronger moment assertion above. It is not the quantitative claim for arbitrary reductions in Section 6.

### Markers and exact test support

Put $\Delta=\min(\log(N/n),J/2)$, $k=\lfloor J^{9/10}\rfloor$, $M=J^{4/5}$ and $a=M^{-1}$. Divide the log interval $[J-3\Delta/4,J-\Delta/4]$ into $k$ parts of width $w=\Delta/(2k)\gtrsim J^{1/10}$. Let $R_i$ have log at the centre of part $i$ and let $\ell_i=R_i e^{-w/4}$ and $b_i=R_i e^{w/4}$. Use
\[
  D_i=\{z:R_i/J<|z|\le R_i\},\quad s_i=\sum_{z\in D_i}G(z),
  \qquad \pi_i(z)=G(z)/s_i\quad(z\in D_i).
\]
Rounding radii uses the conventions of Section 2. All of $\Lambda_n$ and the preceding $\Lambda_{b_j}$, $j<i$, lie inside $\Lambda_{\ell_i}$. They are separated from $D_i$ by a ratio at least $\exp(cw)$. The same separation holds from $D_i$ to the complement of $\Lambda_{b_i}$. Point terminals in any later $D_j$ are also allowed in the calculation at $i$ with the outer test omitted.

By `eq:slidU`, `eq:coarselow` and `eq:bcompare`, $s_i\gtrsim R_i^2/J$ and $S_{4R_i}\lesssim s_i$. Indeed $\rho_2$ is in the interior of the sharp length for small $t$ and $S_{R_i/J}\lesssim R_i^2/J^2$. By `eq:grad` and the point hypothesis, or directly for $*$ and the tilt,
\[
   \frac{G(p,z)}{G(z)}=1+O(e^{-cw}),\qquad
   f_Y(v)=1+O(e^{-cw})\quad(z\in D_i,\ |v|\le2 b_i).
\]
For very distant points use $\sup_{u\ge y}(\log u)^C/u\lesssim(\log y)^C/y$ for $y$ large. For the tilt use $f_Y(v)=e^{\lambda\cdot v}$ and $C_\lambda\ge\chi$. In particular the near-endpoint mass in $\Lambda_{4 b_i}$ from $z$ is $O(b_i^2/\chi)=O(e^{-cw})$ for either non-point choice, since $b_i/N\le e^{-cJ}$. Polynomial factors in $J$ times $e^{-cw}$ remain exponentially small in $w$ after decreasing $c$.

Use one source current throughout and a fresh independent sourceless supplement for each band. For band $i$ let $V_i$ be the number of visits to $D_i$ by the supplemented component of $p$, divided by $s_i$. Define $\widetilde V_i$ by using only paths from $p$ in $\Lambda_{b_i}$, then capping the resulting ratio at $M$. This differs from the annular marker of Section 6. There are no false visits. A marker is allowed to read the entire inner ball because the argument here never removes inner defects. Set
\[
     P_i=\prod_{j<i}(1-a\widetilde V_j),\qquad 1\le i\le k+1.
\]
It lies in $[0,1]$ and for $i\le k$ uses only earlier supplements and inner data up to $\ell_i$.

By `eq:manyvisit` with four (possibly repeated) marks, $\mathbb E_{pY}V_i^4\le C$. To sum a chain bound its terminal factor by $\sup_{D_i}f_Y\le C$, then sum from the last mark backwards at cost $S_{4R_i}$ per mark. The probability normalization at $p$ is bounded above and below. Capping thus costs at most $CM^{-3}$ in first moment. For the localization, at a true visit to $z$ use ordinary switching to $pz,zy$ for each endpoint $y$. A missing local visit forces the first single component to exit $\Lambda_{b_i}$, of unnormalized mass at most $C b_i^{-2}L(b_i)$ by `eq:exitbox`. This is $O(e^{-cw})G(p,z)$ by the lower bound on $G(p,z)$, and the other colour contributes $f_Y(z)$. Summing with weights $1/s_i$ proves
\[
     \mathbb E_{pY}|V_i-\widetilde V_i|\lesssim \epsilon,
     \qquad \epsilon=M^{-3}=J^{-12/5}.
\]

### Tested insertion

For every test $H$ of absolute value at most one of the first colour up to $\ell_i$ and beyond $N$, also allowing the independent earlier supplements on the inner side,
\[
 \mathbb E_{pY}[\widetilde V_i H]
   =\sum_{z\in D_i}\pi_i(z)
       (\nu_{pz}\otimes\nu_{zY})[H]+O(\epsilon).
 \tag{1}
\]
The first measure on the right supplies the inner data and the second the outer data. The earlier supplements have their original independent laws in this formula. In particular $H$ can be $P_i$ times an arbitrary joint test on $I,O$. With the later-band terminal option no outer test is used.

To prove (1) replace the capped marker by $V_i$. Fix $z,y$ and all the other independent currents. Fix the labelled total of the first current and the $i$th supplement. On the event of a visit to $z$, the old boundaries are $py,\varnothing$ and ordinary switching gives $pz,zy$ with the same untested mass on this total. Every colouring with the new boundaries has a visit to $z$. A valid tested toggle has boundary $zy$, no units inside $\Lambda_{\ell_i}$ and all units with both ends outside $\Lambda_{b_i}$. Existence is a property of the labelled total. If one exists, choose the first such subset in a fixed ordering, using the same subset for every colouring of this total on both sides. Addition modulo two maps the boundaries in either direction. It preserves the old first colour inside and reads its old outer data from the new second colour. This is a weight-preserving bijection for arbitrary joint tests.

For totals where this is impossible bound both tested masses by their equal untested masses. Estimate the latter on the new side. Except for the already estimated near endpoints, $y$ is exterior to $\Lambda_{b_i}$. Suppose the $pz$ single component stays inside $\Lambda_{b_i}$, the $zy$ single component misses $\Lambda_{\ell_i}$, and no other single component of either colour meets both $\Lambda_{\ell_i}$ and the exterior of $\Lambda_{b_i}$. Then the units in the single components meeting the exterior, taken in their respective colours, witness existence of a valid toggle. The witness only proves existence.

* Exit of the first component has the relative bound just used for localization.
* Hit by the second costs $C\ell_i^2 L(\ell_i)\langle z\rangle^{-2}=O(e^{-cw})$ after summing in $y$ against $h^Y$. In the proof of `eq:hitbox` the last leg is bounded by $\sup_{|v|\le2\ell_i}G(v,h^Y)\le C$, even with reduced couplings by Griffiths.
* For each colour, condition on the full single source component. The remaining current is sourceless on the complement. Add an independent sourceless copy there. Any crossing by the single remainder gives a crossing in the sum. The equal-graph sourceless case of `lem:neutral` costs $C L(\ell_i)L(b_i)(\ell_i/b_i)^2=O(e^{-cw})$, uniformly on the complement. This multiplies the corresponding unrestricted mass.

Thus each exceptional term, after summing in $y$, is $O(e^{-cw})G(p,z)$ before the sum in $z$. The main term has prefactor $G(p,z) f_Y(z)/(s_i f_Y(p))=\pi_i(z)(1+O(e^{-cw}))$. This proves (1). The argument is first on a finite graph with fixed sites and cylinder tests. The exceptional bounds for exits and hits are absolute full-lattice majorants. The other factors are bounded by the full correlations. Taking free limits at fixed $t$ and then dominated endpoint sums gives the calculation above. Bounds on all bounded cylinder tests extend to the coordinate sigma field by finite-measure approximation, including the infinite exterior restriction.

### Error propagation

Write $A_i(p,Y)=\mathbb E_{pY} P_i$. For fixed $p$, the eligible terminals at step $i$ include all original terminals and all points of bands $i,i+1,\ldots,k$. Applying (1) at preceding steps with $H=P_l$ and using the exact telescope
\[
  1=P_i+a\sum_{l<i}P_l\widetilde V_l
\]
shows that $\operatorname{osc}_Y A_i(p,Y)\le C k a\epsilon$. Indeed every preceding right side is the same sum $\sum_{z\in D_l}\pi_l(z) A_l(p,z)$ for all such $Y$, to error $O(\epsilon)$. Hence
\[
  |A_{i+1}(p,Y)-(1-a) A_i(p,Y)|
       \le Ca(1+ka)\epsilon
\]
whenever $Y$ is eligible at $i+1$. Since $A_1=1$ and $\sum_{l\ge0}a(1-a)^l=1$, this gives
\[
 |A_i(p,Y)-(1-a)^{i-1}|\le C(1+ka)\epsilon,
 \qquad A_{k+1}(p,Y)\le e^{-ka}+C(1+ka)\epsilon.
\]
These are absolute mass bounds. No law conditional on earlier marker success was used.

Inserting the telescope into a bounded inner test and using (1) gives terminal independence up to $O((1+ka)\epsilon+e^{-ka})$. For an outer test, (1) and the bounds on $A_i$ give the mixture
\[
     \sum_{i=1}^k a(1-a)^{i-1}\sum_{z\in D_i}\pi_i(z)\nu_{zY}|_O
\]
up to $O((1+ka)^2\epsilon+e^{-ka})$ in variation. The mixture is independent of $p$, giving the second estimate. Apply that estimate again with $n$ increased to $\lceil N e^{-\Delta/4}\rceil$ to cover every $z$ in the original bands. The new log gap remains a fixed proportion of $J$. For a joint test, (1) therefore permits replacing each exterior $\nu_{zY}|_O$ by $\nu_{0Y}|_O$, with additional multiplier at most $ka$ from the sum. The remaining inner measure is the original marginal to error $O((1+ka)\epsilon+e^{-ka})$ by the same expansion with no exterior test. Replacing the common exterior by $\nu_{pY}|_O$ costs the second estimate again. The final error is
\[
 O((1+ka)^3\epsilon+(1+ka)e^{-ka})
   =O(J^{-21/10})=O(J^{-2}).
\]
In particular a fixed number of independent current laws may be replaced by successively integrating each difference against a bounded test. This proves the stated full-lattice comparison.

### Precisely how many moments are needed here?

In the full-lattice proof, if only $\mathbb E V_i^a\le C_a$ is available for an integer $a\ge3$, use $\epsilon=M^{1-a}$ at the cap. The final exponent in $J$ is $4(a-1)/5-3/10$. This gives three useful versions.

* For $a=3$ the direct three-visit argument above suffices and the exponent is $13/10$. In [the inverse-only proof](minimal-inverse.tex) replace $2$ by $13/10$ in the variation errors, and require $1<d_0<13/10$. The scaled error sum still converges and all other estimates are unchanged.
* For $a=4$ the exponent is $21/10$, which gives the stated $J^{-2}$ and justifies every exponent strictly below $2$ in the tail iteration. For the first joint mark in [the visit comparison](visit-comparison.tex) this exponent also suffices since $n^{-21/10}(1+\log n)=O(n^{-2})$.
* For $a=7$ the exponent is $9/2$. This suffices for the $O(T^{-4})$ temperature comparison there and allows a cap of $T^3$ with $O(T^{-1})$ total error using only the raw second moment of the intersection count.

All these statements use the marker moment of a **single** supplemented component. Only a second moment of the common-root intersection count is needed for the inverse-only argument. To allow gaps $\log(N/n)\ge c_0 J^\eta$ for fixed $\eta>0$ in this full-lattice construction, one may instead take $k=\lfloor J^{9\eta/10}\rfloor$, $M=J^{4\eta/5}$ when $\eta\le1$. The band width is at least $cJ^{\eta/10}$. The same calculation gives variation exponent $\eta(4(a-1)/5-3/10)$. The near-endpoint contribution uses $b_i/N\le\exp(-cJ^\eta)$ and the larger inner cutoff for the root comparison still has a gap at least $cJ^\eta$. No claim for arbitrary depleted-domain laws follows from this variant.

## 3. Proof of the annular moment formula

Take the root to be zero by translation. Write $b=\overline B_R$, $x=\overline B_r/b$, and $A=\{r<|v|\le R\}$. Fix a moment order $k\ge1$. The infinite measure $\mu$ makes the kernel
\[
   T(z_0,\ldots,z_k)=\mu\{K:\ z_i\in K\ \text{for all }i\}^2
\]
symmetric in all labelled arguments and translation invariant. Therefore
$\mathbb E X_{r,R}^k=\sum_{z_1,\ldots,z_k\in A}T(0,z_1,\ldots,z_k)$, with all ties allowed. The kernel is finite by the anchored probability. By `eq:pathmu` and Cauchy–Schwarz, $T$ is at most $C_k$ times the sum over labelled paths through all points of the product of $G^2$ on the path increments. With any one label fixed these increments are independent coordinates for the lattice sum, including when one increment is zero. Dropping the annulus conditions and allowing increments up to $2R$ costs at most $C_k B_{2R}^k\le C_k' b^k$, using the bounded dyadic shell mass and $b\ge1/4$. This proves `eq:roughXs` and its unrestricted analogue with $B$.

### Sectors and omitted placements

Take an integer $N$ large at fixed $k$ and let $R$ tend to infinity before $N$ does. The lower bound `lem:hardy` and `eq:bcompare` give $b\to\infty$, uniformly along $R\le\rho$. Define $R_0=0$, $R_N=R$, and $R_i$ by crossing $ib/N$ in $\overline B$ for $1\le i<N$. Each overshoot is $O(1)$ since the mass of a fixed-ratio shell is $O(1)$ by `eq:mms`. For fixed $N$, all $R_i$ with $i>0$ tend to infinity. For $i\ge1$, $R_{i+1}/R_i\ge2$ eventually, else a fixed-ratio shell could have mass $b/N+O(1)\to\infty$. Now
\[
 \frac bN+O(1)
 \le C B_{R_i}\frac{\log(R_{i+1}/R_i)}{\log R_i}
 \le C' b\frac{\log(R_{i+1}/R_i)}{\log R_i}
\]
by `eq:slide`. Thus $R_{i+1}\ge R_i^{1+c_N}$ with $c_N>0$ independent of $t,r,R$. If $r$ and $R$ floor to the same integer, the transform is one exactly. Otherwise let $i_*$ be the interval $(R_{i-1},R_i]$ containing the rounded $r$, taking $i_*=1$ for $r=0$. Then $|i_*/N-x|\le 1/N+O(1/b)$.

The merger histories and representative choices in `eq:bin` are unambiguous. There are $k$ successive binary mergers, each represented by the edge between the smallest labels of the two current groups. Its index $i$ is strictly increasing, avoids $1,N,i_*$, and differs by at least two from the preceding one. Below $i_*$ the group containing zero may never be merged. Require $4R_{i-1}<|z_a-z_b|\le R_i/4$ on each representative edge. A new edge always joins two distinct components of the earlier forest. The final graph is a tree.

On the tree path between any two labels whose largest edge index is $i$, the total length of all its other edges is at most $kR_{i-2}/4=o(R_{i-1})$. This includes $i=2$ where there are no smaller edges. Every such distance is in $(R_{i-1},R_i]$. The equivalence relation formed by all distances at most $R_i$ recovers the connected components of the edges up through index $i$, hence the history. In particular sectors are disjoint. Paths from zero have largest index above $i_*$ and so every nonroot point is in the annulus.

To check omissions, use one bounding path of the kernel at a time. Suppose every increment of that path is in a tighter interval $(8 R_{i-1},R_i/8]$, obeying the same index exclusions and with no pair of equal or adjacent indices. Process its edges in increasing index order. The new edge joins two components whose representatives differ from the edge endpoints by total distance at most $kR_{i-2}/8$. Thus the representative edge satisfies the required wider constraint. No merger below $i_*$ can involve zero, because the path to the new endpoint would put a nonroot site within $R_{i_*-1}<r$. For $r=0$ or $i_*=1$ there are no such indices below the threshold. Hence this placement belongs to a sector.

As a result, for **each** bounding path an omitted tuple requires an excluded increment or two equal or adjacent bin indices. The $G^2$ cost of the excluded increment is at most $12b/N+O(N)$, including zero, the range $(R,2R]$ and all fixed-ratio margins. Here we used $B_u-B_l\le4(\overline B_u-\overline B_l)$. Every bin has cost at most $4b/N+C$, so the paired defect costs at most $3N(4b/N+C)^2$. Sum other increments freely to $2R$, then sum over the finitely many distinguished increments and paths. The omitted mass divided by $b^k$ is at most $C_k/N+o_{k,N}(1)$ uniformly in $r$. Coincident and nearby nonconsecutive labels also fall under this argument, since strict scale separation on any good path precludes such a coincidence or a distance within the first bin.

### Factorization on a sector

Translate to the surviving representative of the first merger. The change of coordinates on rooted tuples is a bijection, with inverse translating the old label zero back to zero. The kernel and the constraints use only differences. There is no residual radial constraint to translate. The discarded representative is a leaf and disappears from every later constraint. The sector mass therefore equals $\mathbb E[Y_1Y_2]$ under $\mu_0\otimes\mu_0$, where $Y_1$ counts common sites in the first trimmed bin and $Y_2$ counts the tuples satisfying the remaining tree constraints rooted at the survivor. The old zero, if moved, is one of the remaining labels. One has
\[
 \mathbb E Y_1=4b/N+O(1),\qquad 0\le Y_1\le X_R,\quad 0\le Y_2\le X_R^{k-1}.
\]
For $k=1$ this proves the sector formula. Otherwise every site counted by $Y_2$ is at least $B'=R_{i_2-1}$ from the new root by the largest-edge argument, and at most $R$. Put $A'=R_{i_1}$. Then $B'\ge (A')^{1+c_N}$.

Cap $Y_1/b$ and $Y_2/b^{k-1}$ separately at a fixed number $C\ge1$. The cost in their product is bounded by
\[
 \mathbb E\big[(X_R/b)^k {\bf1}\{X_R/b>C^{1/(k-1)}\}\big]
 \le C_k C^{-1/(k-1)}
\]
by `eq:roughXs` at order $k+1$. The marginal costs go to zero by the same estimate. These bounds are for the true variables and will be used again after returning to the true marginals.

For example choose $l=(A')^{2/3}(B')^{1/3}$ and $m=(A')^{1/3}(B')^{2/3}$. Their consecutive log gaps from $A'$ to $B'$ are at least $c_N'\log B'$. Use paths inside $\Lambda_l$ in the first count. By `cor:detnear` and the four endpoint costs, the probability of any discrepancy is at most
\[
 C L(l)^2(A'/l)^{1/2}+C l^2/\chi=o(1).
\]
Indeed $l\le\rho$, and $l^2/\chi\lesssim T^{-200}$. For the second count test every site by a path to radius $m$ staying at radii at least $m$. All true visits are retained. A spurious one entails a crossing on the complement of the full root component between $m$ and $B'$. Conditional on the exposed component and the endpoints, all four labelled source occurrences in that pair are within the component, even with coincidences. The complement carries a sourceless pair on a common graph. The discrepancy probability is at most $C L(m)L(B')(m/B')^2=o(1)$ by `lem:neutral`. Both estimates are for **any** discrepancy, so the number of possible tuples does not multiply them.

The two capped variables are now measurable on $\mathcal I_l$ and $\mathcal O_{\lfloor m/2\rfloor}$ respectively. For each of the four independent weighted single currents, the fixed-power comparison of Section 2 of this note applies with $n=\lfloor l\rfloor$, $N'=\lfloor m/2\rfloor\le\rho_2$, and $\log(N'/n)\gtrsim_N\log N'$. The total cost in the expectation of their product is $O_N(C^2(\log N')^{-2})$ by telescoping those four laws. Return the localized marginals to their original capped versions and remove the caps. Thus $\mathbb E(Y_1 Y_2)-\mathbb E Y_1\mathbb E Y_2=o_{k,N}(b^k)$, first taking $R\to\infty$ at fixed $C,k,N$ and then $C\to\infty$. Inductively reroot the remaining sum. There is still one difference constraint per remaining edge, and the first such edge again discards a leaf. This gives `eq:onesector`. For fixed $k,N$ the set of possible histories, including all thresholds, is finite.

### All-order count and limit

If the first $k-m$ mergers are below $i_*$ then $1\le m\le k$. The two counts of index choices, multiplied together, equal
\[
 N^k\frac{x^{k-m}(1-x)^m}{(k-m)!\,m!}
 +O_k(N^{k-1})+o_{k,N}(1).
\]
Indeed start with $\binom{i_*-1}{k-m}\binom{N-i_*}{m}$ and remove at most $O_k(N^{k-1})$ choices with a forbidden extreme or adjacent pair. Use the error bound on $i_*/N$. The number of pair choices is exactly
\[
  \prod_{l=m+1}^{k}\binom l2
       \prod_{l=2}^{m+1}\binom l2
  =\frac{k!(k-1)!\,m(m+1)}{2^k},
\]
since the root group is unavailable until the second stage. In particular the products include the choice at $l=m+1$ in each stage when both ranges contain that index. With the factor $(4b/N)^k/(2b)^k$, the normalized moment is
\[
 k!\sum_{m=1}^k\binom{k-1}{m-1}(m+1)x^{k-m}(1-x)^m
   +O_k(1/N)+o_{k,N}(1).
\]
The sum without $k!$ equals $(1-x)[2+(k-1)(1-x)]$ by the binomial theorem and its first derivative. Now let $N$ increase. This proves `eq:annmom`, including the extreme cases $x\to0$ and $x\to1$.

For $x\to x_0$ the moments are those of the sum of two independent random variables with law $x_0\delta_0+(1-x_0)\operatorname{Exp}(1)$. Their sum has a finite exponential moment for parameters below one. The law is moment determinate. Tightness and uniform integrability of each fixed moment follow from `eq:roughXs` at higher orders. Thus every subsequential limit is that law. Its Laplace transform is $[(1+s x_0)/(1+s)]^2$. If the asserted uniform estimate in $r$ failed there would be a sequence of counterexamples with a subsequence $x\to x_0\in[0,1]$, which is impossible. This gives `prop:annular`.

## 4. Lower tail and the role of the last scales

First remove the outer cutoff **only for the weighted common-root experiment**. Let $U=t^{-1/2}T^2$. The tail $\sum_{|v|>U}G(v)^2\lesssim U^{-2}\chi\lesssim T^{-3}$ uses `eq:upper`. The portion $\rho<|v|\le U$ costs at most $CB_\rho\log T/T$ by `eq:slide`. Thus $B-B_\rho=o(B)$, $\overline B-\overline B_\rho=o(\overline B)$ and $\mathbb E(X-X_\rho)=4(\overline B-\overline B_\rho)$. The omitted point at the root contributes one. Taking $r=0$ in the annular formula gives $X/(2\overline B)\Rightarrow\operatorname{Gamma}(2,1)$.

### Lower-tail iteration without conditioning

Fix $1<d<2$. Choose $K_0$ large, then $D>K_0$ much larger. Use $R_i$ for the first crossing of $D^i$ by **ordinary** $B_L$ and $r_i$ for the first crossing of $K_0D^{i-1}$. Stop at the last $R_J\le S$ where $S\le R_*=t^{-1/10}$. The new use of $J$ is the stopping index. All large encountered radii lie below $\rho$. Since a shell overshoot costs $O(1)$, `eq:slide` implies
$r_i\ge R_{i-1}^{C_0}$ with $C_0$ as large as needed by choosing $K_0$ large enough and discarding finitely many initial indices. For example take $C_0>5000$. If $r_i<2R_{i-1}$ the bounded shell increment itself contradicts the two thresholds for large $i$.

Put $l=\lceil R_{i-1}^{200}\rceil$ and $m=\lfloor r_i^{1/10}\rfloor$. Then $l\le\lfloor m/2\rfloor^{1/2}$ for sufficiently large $i$ and $l\le R_*$. Localize the event $X_{R_{i-1}}\le u$ to $\mathcal I_l$. The probability of a discrepancy is at most
\[
 C L(l)^2(R_{i-1}/l)^{1/2}+C l^2/\chi\lesssim l^{-1/10},
\]
where the endpoint cost uses $l\le R_*$. Localize the event $X_{r_i,R_i}\le u$ to $\mathcal O_{\lfloor m/2\rfloor}$ by paths to radius $m$. The error is $\lesssim L(m)L(r_i)(m/r_i)^2\lesssim r_i^{-1}$. Both errors apply to all $u$ simultaneously. The full-lattice fixed-power mixing bound costs $O((\log r_i)^{-2})$ after telescoping the four independent weighted currents. By `eq:mms`, $\log r_i\gtrsim K_0 D^{i-1}$ and $\log R_{i-1}\gtrsim D^{i-1}$. Consequently **all** additive errors, including the inner localization, are $O_D(D^{-2i})$. The conjunction of the two events contains $X_{R_i}\le u$. This proves
\[
 \mathbb P(X_{R_i}\le u)
 \le \mathbb P(X_{R_{i-1}}\le u)\mathbb P(X_{r_i,R_i}\le u)
       +C_D D^{-2i}.
 \tag{2}
\]
Only unconditioned probabilities occur.

For $u\le D^{i-1}$ take the fixed Laplace argument $s=D/K_0$ in `prop:annular`. Since $\overline B_{R_i}\ge D^i/4$ and $\overline B_{r_i}/\overline B_{R_i}\le 4K_0/D+O(D^{-i})$, exponential Markov bounds the second factor in (2) by
\[
 e^{2/K_0}\left[\left(\frac{5+O_D(D^{-i})}{1+D/K_0}\right)^2+o(1)\right]
 \le 50K_0^2/D^2 .
\]
The last inequality holds at all sufficiently large encountered indices because $\log R_i\gtrsim D^i$ and `prop:annular` is uniform. The order of constants is important. First impose $50K_0^2 D^{d-2}\le1/2$, then take the starting index $i_0$ large enough at this fixed $D$ and $K_0$. No variable Laplace parameter is needed in a limiting assertion.

For $u\ge1$ start at $i_*=\max(i_0,\lceil\log_D u\rceil)$. If $i_*\ge J$ the next estimate is trivial with a larger constant. Otherwise multiply (2) by $D^{di}$, giving a recursion with coefficient at most $1/2$ and additive term $C_D D^{-(2-d)i}$. Iteration gives $\mathbb P(X_{R_J}\le u)\lesssim_d (u/D^J)^d$. Since $B_S<D^{J+1}$, this gives the same estimate for $X_S$ with $B_S$ in the denominator. If there is no crossing then $B_S<D$ and the bound is immediate. For $S=R_*$, $B\lesssim B_S$ by `eq:bcompare`. For general $L\le\rho$ choose $S=\min(L,R_*)$, which gives $B_L\lesssim B_S$. We obtain
\[
 \mathbb P(X\le u)\lesssim_d(u/B)^d,\qquad
 \mathbb P(X_L\le u)\lesssim_d (u/B_L)^d,\qquad u\ge1 .
 \tag{3}
\]
Constants may depend on $d$ but are independent of $t,L,u$. They need not stay bounded as $d$ tends to two. The exponent $d>1$ proves uniform integrability of $2\overline B/X$, hence its expectation converges to $\int_0^\infty e^{-x}\,dx=1$.

### The unnormalized interaction

By `eq:exchangeI` and the first inequality before the union bound in `eq:hole`, the anchored sum defining $g$ is bounded by
\[
 \chi^{-4}\sum_{x,y,z,K,L} W^{0x}(K)W^{yz}(L)
    \sum_{p\in K\cap L}\frac1{|K\cap L|}.
\]
An empty sum contributes zero. Translate by $-p$ and replace $(p,x,y,z)$ by $(-p,x-p,y-p,z-p)$, a bijection. Both clusters now contain zero, all four endpoint weights are $1/\chi$, and the sum is precisely $\mathbb E_{\mu_0\otimes\mu_0}(1/X)$ by Tonelli. The inequality is generally strict before this translation. The result gives $g\le(1+o(1))/(2\overline B)\lesssim1/B$. The replacement of $\overline B$ by $B$ in that prefactor is justified separately below.

### Local components and all moments

The [TeX insertion](../proofs/moments.tex) proves the following strengthening from (3). For the four admissible full-lattice arms at $p$, let $M=\lfloor s^\delta\rfloor$, $s\le\rho$, $0<\delta<1$ fixed, and $1\le R\le M$. Count common sites in the ball of radius $R$ with paths allowed in the ball of radius $M$. Denote the result by $Y$. As $R\to\infty$, $Y/(2\overline B_R)$ has the same Gamma limit and the same uniform annular Laplace statement as the global weighted count up to $R$.

For clarity, the comparison uses only the law of the four restrictions to radius $M$. The fixed-power estimate in Section 2 of this note costs $O((\log s)^{-2})$ there. This suffices to dominate the lower tail with every fixed $d<2$ because $B_R\lesssim\log s$. For the weak limit, compare actual memberships inside $\lfloor R e^{-\sqrt{\log R}}\rfloor$ with paths allowed inside $R$, first for weighted arms. The error is $o(1)$ by `cor:detnear`. The outer shell has expected global count $o(\overline B_R)$ by `eq:slide`. Thus the normalized discrepancy goes to zero in probability even after discarding any inner ball. For the lower tail use instead the inner radius $\lfloor\sqrt R\rfloor$. The loss in the bubble is bounded by a constant factor, and the discrepancy probability is $O(L(R)^2 R^{-1/4}+R^2/\chi)$, dominated by $C_d B_R^{-d}$. The restriction $\delta<1$ gives $R^2/\chi\lesssim s^{-2(1-\delta)}$. This proves $\mathbb P(Y\le u)\lesssim_d (u/B_R)^d$, including after terminal changes.

For positive moments one must not multiply a TV error by the number of possible sites to a fixed power. Instead enlarge the local paths to global ones **in the original law** and sum `eq:manyvisit` after switching each pair at the root. Every terminal convolution at the end of a chain is uniformly bounded at each mark because $|z-p|\le M\ll s$. This holds also for two distinct admissible tilts and for coincident point terminals. The squared path sum bounds all integer moments by $C_k B_R^k$. Negative powers have uniform integrability for $a>-2$ by (3) and its local version, choosing $d>\max(1,-a)$ and using $Y\ge1$. For $a\le-2$, truncate the power at a finite height and then let the height tend to infinity in the limiting Gamma integral. Thus $\mathbb E[(Y/(2\overline B_R))^a]$ tends to $\Gamma(2+a)$ for $a>-2$ and to $+\infty$ for $a\le-2$. The same holds for the full weighted $X$ with $\overline B$. Inverse powers are asserted only for counts that include the root.

### A lower tail independent of the annular law

The [separate inverse proof](minimal-inverse.tex) supplies a shorter sufficient chain for $g\lesssim1/B$ and for the local inverse moment. Start with $a_R=\mathbb E X_R=4\overline B_R$. For a separated annulus $A=\{r<|p|\le R\}$ and inner radius $L\le r^{1-c}$, the law of $X_L$ and $Z_A=X_R-X_r$ differs from the product law by $O((\log r)^{-2})$ uniformly on arbitrary bounded joint tests. This uses full arms on the two sides of the gap. Under the joint mass with an extra mark $p$ among the $Z_A$ sites, divided by $\mathbb E Z_A$, the transformation $H\mapsto H-p$, $p\mapsto-p$ preserves the law for $H=K\cap K'$. It interchanges the two roots. If $\mathbb E Z_A\gtrsim a_R$, the distribution of $X_L(p)=|H\cap(p+\Lambda_L)|$ under that bias is the ordinary distribution of $X_L$ up to $o(1)$ in variation. This follows by interchanging the roots, capping the weight $Z_A/a_R$ and using the joint bound. No independence of the two observations under the marked law is required.

* First choose $a_L\sim3a_R/4$, $a_r\sim7a_R/8$ and use the annulus with outer radius $R/2$. On each mark $X_R$ includes both disjoint balls of radius $L$ around zero and $p$. The expected **capped** $X_R/a_R$ on the marked law is therefore at least $4/3$ for a fixed sufficiently large cap. The density $Z_A/\mathbb E Z_A$ has bounded second moment by the three-visit estimate. Cauchy–Schwarz thus forces a uniform positive lower bound on the ordinary second moment of the positive excess of the capped count above one. The tangent remainder for $x\mapsto(\eta+x)^{-1}$ gives $\mathbb E[(\eta+X_R/a_R)^{-1}]\ge 1+\nu$ for fixed $\nu,\eta>0$ sufficiently small.
* Next take an annulus with mean $\theta a_R+O(1)$ at small fixed $\theta>0$, outer radius $R$ and inner observation at the first crossing of $(1-2\theta)a_R$. The additional marked sites outside the $L$-ball of the mark have mean at most $C\theta a_R$ under the marked law. Indeed all three separations among the root and such an ordered pair lie in $(L,2R]$, so the unnormalized sum costs at most $C(B_{2R}-B_L)^2\lesssim\theta^2 a_R^2$. After applying the tangent estimate to the local count and using the Lipschitz constant $\eta^{-2}$ for the rest, the shell hit probability exceeds $(1+\nu/2)\theta$ for a threshold $c_5 a_R$ with $c_5>0$ fixed.
* Choose $D^{-1}=1-(1+\nu/8)\theta$. The positive margin between the two fractions of the mean leaves a power gap in the radii for joint separation. Iterate on first crossings of $a_R\ge D^i$, choosing $d_0>1$ so that $D^{d_0}(1-(1+\nu/2)\theta)<1$ and $d_0$ is smaller than the variation exponent. The additive errors are summable after rescaling. The resulting tail $C(u/B_R)^{d_0}$ applies to all full weighted counts, and also the four-arm local counts with admissible terminals by the same transfer as above.

This route uses no merger asymptotics or sharp normalizations. A naive first/second moment inequality for the annulus itself would be too weak. Indeed the candidate moment formulas give $\mathbb E Z_A=4b\theta$ and $\mathbb E Z_A^2=(16\theta+8\theta^2+o(1))b^2$ for $b=\overline B_R$ and fixed $\theta=1-\overline B_r/b$. Their squared-mean ratio tends to $\theta/(1+\theta/2)$, below the shell fraction. The strict Jensen gain is the extra input that permits an exponent strictly above one.

### Comparing the two bubbles before the flow calculation

A separate [two-mark proof](visit-comparison.tex) needs only the inverse-only estimate and fixed-power mixing for the full arms. Let $d=|v|$ be large, $n=\log d$, $d\le t^{-1/2}T^2$. Define $C=C_v$ and $D=A_C(0,h^*)$ as in Section 1. For an independent supplemented pair $0*$ with component $K$, first mark $p\in C\cap K$. Its unnormalized mass is $\mathcal M_p(1)=G(p)G(v,p)^2$. The deletion inequality before the union bound gives
\[
  2G(v)-m(v)=\mathbb E D^2
    \le\sum_p \mathcal M_p(D Z_p),
\]
where $Z_p$ is the reciprocal intersection within $p+\Lambda_{d^{1/4}}$ reached by paths from $p$ in the two sums. On this mass $D$ and $Z_p$ may be highly dependent. To estimate $\mathcal M_p(D)$ first integrate out $K$ and apply the double sourceless response bound from Section 4 of the manuscript. Its interaction $I(0,h^*;v,p)$ is bounded by an independent second hit of two supplemented components. Marking that hit at $y$ supplies the five factors
\[
     2G(p)G(p-v)G(y)G(y-v)G(y-p)
\]
times the conditional mean reciprocal for the second hit alone. The two switches therefore concern different probability spaces.

The regularity test for each displacement $z$ is $d/n^4\le |z|\le dn^4$ and $G(z)\ge n^{-8}(1+|z|)^{-2}$. In both switches take $s=d^{1/2}$ and $\delta=1/2$ with $B_s\asymp B_d$, $s\le\rho$. The first switch gives independent arms to $v,v,0,*$ rooted at $p$. The second gives $0,*,v,p$ rooted at $y$. The irregular contribution to the unweighted second diagram is $O(d^{-2}n^{-7})$ before dividing by any correlations. Set $u=(B_d/n)^{1/2}$. On the sum retaining $p$ with both first displacements regular, the two diagram bounds are
\[
 \sum\mathcal M_p(D)\lesssim d^{-2}(u^5/B_d+n^{-7}),
 \qquad
 \sum\mathcal M_p(1)\lesssim d^{-2}(1+\log n).
\]
The first estimate uses one local reciprocal at $y$.

At a retained $p$ the test $D$ can be replaced by the response to all sites beyond $d^{2/5}$ reaching radius $d^{1/3}$ by exterior paths, in coordinates centred at $p$. Any spurious membership requires a neutral crossing on the complement of the true first component, of probability $O(d^{-c})$. The omitted ball costs at most $O(d^{8/5}n^8/d^2)=O(d^{-c})$ in the response by the deterministic deletion bound. Use the full joint comparison with cutoffs $d^{1/4}$ and $d^{1/3}/2$ on the two independent first arms, retaining both second arms. The log gap is $n/12+O(1)$. It gives
\[
 \mathcal M_p(DZ_p)
     \lesssim B_d^{-1}\mathcal M_p(D)+n^{-3}\mathcal M_p(1).
\]
Here the fresh inverse gain is for the first mark at $p$. The cap is one and the variation error carries only the first marked mass. Using $Z_p\le1$ on the discarded part proves
\[
   0\le 2G(v)-m(v)
       \lesssim d^{-2}\big(n^{-7}+B_d^{1/2} n^{-5/2}
                       +n^{-3}(1+\log n)\big)
       \lesssim d^{-2}n^{-2}.
\]
The dyadic shell sum after multiplication by $G(v)$ therefore converges. The far tail of $B$ is $O(T^{-3})$, so $B_R-\overline B_R$ is uniformly bounded through $R=\infty$. The leading Gamma, inverse-mean and upper-bound formulas may use $B$ in place of $\overline B$ once those formulas are proved. No converse comparison of $g$ with the supplemented intersection probability follows.

To get the limiting difference with an error, compare four full weighted arms with limiting critical ones on $\Lambda_{t^{-1/8}}$. For each arm use a point terminal $\lfloor t^{-1/6}\rfloor e$ in both temperatures and Section 2 of this note with $N=t^{-1/7}$, $J=T/7$, log gap $T/56$, using the seventh marker moment variant. This costs $O(T^{-4})$ per arm. At the point terminal the partition comparison of [the proof](visit-comparison.tex) costs $O(e^{-cT})$ in total variation by direct interpolation on the finitely many tested edges and a summed covariance bound outside. To compare $4\overline B_{R'}$ up to $R'\le t^{-1/12}$, localize these paths and cap the intersection at $T^3$. The second moment gives cap loss $O(T^{-1})$ and the TV cost after the multiplier is also $O(T^{-1})$. Summing the more distant shells as above gives
\[
    B_R-\overline B_R=C_{\rm vis}
      +O((\log(2+R))^{-1}+T^{-1})
\]
for $1\le R\le\infty$, where the first error vanishes at infinity. Here $C_{\rm vis}\ge3/4$ is the sum of the critical differences defined by finite-path visits of two independent limiting arms. This does not establish the sharp signed correction of [the normalization supplement](../supplements/palm_normalisation.tex).

**An alternate bound without the joint test at the first mark.** Assume a local power $1+\kappa$ for any fixed $0<\kappa<1$, and let $\alpha=\kappa/(1+\kappa)$. Take $\sigma(p)=\min(1,(1+|p-v|)/d)$. The summation of the five-factor diagram in [the two-mark proof](visit-comparison.tex) remains bounded by $Cd^{-2}$ after inserting $1/\sigma(p)$. Indeed on the dyadic group of size $a\le d$ for $p$ this multiplier is at most $1+d/a$, and the total group contribution with $y$ unrestricted was at most $C a^2(1+\log(d/a))/d^4$. This remains summable with the multiplier. On the retained $p$ it costs at most $n^4$ against the discarded $O(d^{-2}n^{-7})$. The mass $\mathcal M_p(1)$ has a squared kernel singularity at $p=v$, and inserting $\sigma(p)^\kappa$ makes the dyadic shell sum there uniformly bounded. These facts give
\[
 \sum\frac{\mathcal M_p(D)}{\sigma(p)}\lesssim d^{-2}u^5/B_d,
 \qquad
 \sum\sigma(p)^\kappa\mathcal M_p(Z_p^{1+\kappa})
       \lesssim_\kappa d^{-2}u^3/B_d^{1+\kappa}.
\]
Weighted Hölder on the marked mass with powers $1/\alpha$ and $1+\kappa$, using $D^{1/\alpha}\le D$, gives
\[
    0\le 2G(v)-m(v)\lesssim_\alpha
     d^{-2}\left(n^{-7}+B_d^{1/2}n^{-3/2-\alpha}\right)
     \lesssim_\alpha d^{-2}n^{-1-\alpha}.
\]
Any fixed $\alpha>0$ obtained in this way suffices for summability and $\overline B/B\to1$. This variant still relies on mixing in the proof of the inverse bound. The advantage is avoiding the separate exterior approximation of the deletion response.

## 5. What can be used after changing measures?

The following distinction is necessary when using [charges](../proofs/charges.tex), [comparison](../proofs/comparison.tex) and [rates](../proofs/rates.tex). Let $\Pi_v$ be the local component law of two full weighted arms at $v$. For a pair of local components, each containing $v$, put $Z_v=1/|K_v\cap L_v|$. This is a test in $(0,1]$ of the **paths in the two current sums** inside $v+\Lambda_m$. The two full vertex sets alone need not determine these paths. In the window $H=j^{1/100}$, $r_i=e^{j+iH}$, $r=r_0$, $j+300H\le T/2\le 2j$, use
\[
 m=r^{1/100},\qquad s=r^{1/5},\qquad \delta=1/20.
\]
Then $m=s^\delta$ and $B_s\asymp B$ by `eq:slide` and `eq:bcompare`. Indeed $\log s\asymp T$ and $s\le\rho$. For any fixed $0<\kappa<1$, (3) gives
\[
 \int Z_v^{1+\kappa}\,d(\Pi_v\otimes\Pi_v)\lesssim_\kappa B^{-1-\kappa}.
 \tag{4}
\]
In particular the first moment is $O(1/B)$ by Hölder on this probability space. A normalized point terminal at $v$ with distance $d\ge r^{1/4}$ and $G(\text{displacement})\ge j^{-M_0}(1+d)^{-2}$ meets the fixed-parameter hypothesis of the local estimate, since $\log d\ge j/4$. Only an upper bound on the moment is asserted after a one-sided domination.

### Counterexamples to overstrong versions

* **Normalized deletions.** On the coordinate segment from $p-\lceil s\rceil e$ to $p+\lceil s\rceil e$, retain the unit interactions along that segment and zero all other incident interactions. Use the two terminals $p+\lceil s\rceil e$ for the first pair of independent currents and $p-\lceil s\rceil e$ for the second, with each current normalized by its **own** reduced source partition function. The endpoints are admissible in the ambient lattice for $s\le\rho$. On a tree the odd edges of a source current are exactly its source path. The other counts are independent with even Poisson weights. In each current the first edge of the opposite ray has count zero with probability $1/\cosh\beta$. With probability at least $\cosh(\beta_c)^{-4}$ all four such edges vanish, so the two local components intersect just at $p$. Their reciprocal moment cannot be $O(B_s^{-1-\kappa})$. This disproves the normalized arbitrary-domain variant only. The ratios of the four reduced correlations to full correlations are exponentially small on this example.
* **An arbitrary conditioning.** Four full weighted endpoints can all equal their root, an event of probability $\chi^{-4}$. Conditional on those terminals, each current is sourceless. The probability all incident edges at the root vanish in all four currents is at least $\exp(-32\beta_c)$ by the ratio of the cut and uncut partitions in each copy. Conditioning on both events forces $Z_v=1$. A bound on its mean before conditioning supplies no uniform bound for the conditional mean.
* **No visit inequality in the other direction.** For a vertex $x$ joined by a single positive bond to $v$, take $z=w=x$, $K=\{v\}$. Then $A_K(x,x)=0$, while $W^{xx}$ visits $v$ with mass $\tanh^2\beta>0$ at bond strength $\beta$. Hence the step $g\le\mathbb E(1/X)$ is one-sided. One cannot identify the marginal amplitude by equating these quantities.

### Marked comparisons in the main proof

Suppose a nonnegative bounded joint test of two local components has, on a marked mass at $v$, an upper comparison with $w_v$ times its integral under $\Pi_v\otimes\Pi_v$ and additive error $\epsilon_v$. Applying this to $Z_v^{1+\kappa}$ gives the bound $C w_v B^{-1-\kappa}+\epsilon_v$. No assumption on the conditional law at a given realization of a rare event follows. When the dominating weight depends on unintegrated data, the estimate must hold for the **joint** data retained before integrating. One cannot infer it from the domination of the local component alone.

Here is the application ledger. More detailed proofs for the survival factors are given in [the audit of ordered contacts](audit-survival.md). In the ledger $\mathcal E$ denotes $O_A(j^{-A})$ with the terminal parameters fixed, for every fixed $A$. The full quantitative gap estimates of Section 6 are needed for several entries because of polynomial multipliers or log gaps of order $H$. The $J^{-2}$ full-lattice version in Section 2 of this note suffices for Section 8 alone.

| Location | Measure and support | Error accounting |
|---|---|---|
| `eq:invpower` | Full lattice, four independent weighted arms at $v$, or the admissible terminals just described. Test $Z_v^{1+\kappa}$ reads the ball of radius $m$. | Direct application of (4). The bound $B_s\asymp B$ uses only the comparison of log scales. |
| `eq:testremote` | Two independent source currents, union of their single source components enlarged to the sum. A nonnegative test reads the part of $C_v$ connected to $v$ locally. Hold a further independent local component fixed. | Conditioning on $C_v$ gives the displayed negative term with $1-r_i\ge0$. The double difference is bounded by the product of the two single-current TV bounds. With $v$ at least $r^{1/4}$ from the finite leg ends this is at most $C j^C m^8 r^{-1/2}$ times a sum of inverse-square envelopes. As $m^8=r^{0.08}$ this is $O(j^C r^{-1/3})$ times the same envelopes. The latter cost a polynomial after pairing with another visit weight. If a realized weighted endpoint equals its root, designate that root in the sourceless colour and use $r_i={\bf1}_{\{\text{root}\notin C_v\}}$. |
| `eq:Kapprox` | For fixed $P$, switch the supplemented first pair at $v$ to $0v,vX$ with factors $G(v)G(v,h^X)=k_X(v)$. Retain both the inner component $S$ reached in $\Lambda_a$ and the $v$-local component. Here $j'=j-70H$, $r'=e^{j'}$, $a=r'e^{-2(j')^{1/100}}$. | First remove only distant reductions at cost $1+\mathcal E$ via `eq:sgdom` and `lem:partgap`. For $0v$ use $n=r'$, $N=r_{-30}$, log gap $40H$ and the fixed retained lower bound at $v$. For the $vX$ part use the remote source comparison of [the ordered contact audit](audit-survival.md). Change the exterior terminal at $v$ locally by `eq:betterend` with $n=m$, $N=s$, a fixed-power gap. The estimate is against arbitrary bounded joint tests, with error $\mathcal E k_X(v)$. For (ii) in `prop:price` the justification near $v$ is the deterministic strip bound. The condition `eq:atv` is unavailable since $v\in P$ there. |
| `eq:Lapprox` and `eq:survfactor` | In part (i) the second pair is on $D-K_{l_1}$, after fixing the first pair. The retained $v$ is outside the strip of width $l_1^{9/10}$. Keep $D_0-S$ near the origin and compare the $v$ test at fixed $K$. | The same $n=r',N=r_{-30}$ and $n=m,N=s$ apply. The full denominator $G(e,v)$ differs negligibly in relative value from $G(v)$ on retained legs. The weight contains $G_{D_0-S}(e,h^*)$ before applying `eq:Kapprox`. After (4) the bound is $C k_X(v)k_Y(v)/B$ times the earlier mass, with error $\mathcal E k_X(v)k_Y(v)$. The inner comparison bounds that mass by $J_{D_0}^d(h^*,h^*;e)+\mathcal E$ with $d=r'e^{-4(j')^{1/100}}$. No conditional division by $q_d$ or $w'$ occurs. |
| `eq:remoterow` | In part (ii) the local reciprocal is averaged first against one $\Pi_v$, holding the paths in $P$ fixed. The remaining bracket over $v\in P$ is multiplied by the earlier $U_{j'}(P)$. | Cap the true bracket at $j^C$ using `eq:Pmoms` before replacing membership by paths to radius $r_{-40}$. Localize the earlier test in $\Lambda_{r_{-60}}$, then use `eq:bettercov` with $n=r_{-60}$, $N=r_{-41}$, log gap $19H$. The slight margin covers edges on the test radius. Restore true membership before removing the cap. The cost remains $\mathcal E$ despite $j^C$. The bracket now uses `eq:testremote` then (4) on two independent weighted components, giving $C\sum k_X(k_A+k_{A'})/B$ plus a negligible summed error. Only now multiply by the earlier mean $w'$ and include the exchanged assignment. |
| `eq:invM` | At every retained mark the two configurations $P,D$ are independent, where $D=L$ or $U$ in the notation of [rates](../proofs/rates.tex). If both have two source colours, apply `eq:testremote` successively to the local test $Z_v^{1+\kappa}$, freezing the other configuration at each step. | The error on the first comparison is multiplied by the true mass of a visit on the other side, bounded by its two one-visit weights. The second error is multiplied by the first comparison's upper weight. All retained normalized point legs are handled with $n=m,N=s$. The sum of the products of the visit weights is $O(\Omega)$ by Cauchy–Schwarz since each relevant distance is at least $r$. This gives $O(\Omega B^{-1-\kappa})$. |
| `eq:Mconn` | For $I(a,v;b,h^*)$ and $I(v,h^*;b,h^*)$ bound the interaction by two independent supplemented hits. Apply the visit switch at their common mark $y$. The four switched arms have respective terminals $a,v,b,*$ or $v,*,b,*$, with all fixed legs at distance at least $r^{1/4}$ on the retained portion. | Apply (4) or its first-moment consequence directly with the full terminal normalizations at $y$. The two weighted diagrams before the inverse gain sum to at most $B^2$ each. On a short internal leg $\lvert v-y\rvert<r^{1/4}$ in the first diagram use $G(v)\lesssim r^{-2}$ for $\lvert v\rvert\ge r$ and $\sum_{\lvert z\rvert\le r^{1/4}}G(z)\lesssim r^{1/2}$ to gain $r^{-3/2}$. For other short legs use the paired pole at distance $\ge r$, as in Section 15. For small normalized legs use the pre-division bound below. On the retained part the leaf estimate of Section 15 reduces the sum to $C\Omega^2/B$. |
| `eq:meanhalf` | For fixed $P$ use the supplemented $a*$ arm on $W^c$, $W=P_{<0}\setminus\Lambda_{r_{70}}$. Divide by all hits on $P\cap\Lambda_{r_{70}}$, then restrict a retained mark to radius $m$ away from the boundary strip. | The holes are at least $r_{70}^{9/10}$ away. By `eq:sgdom` and `lem:partgap` the local test is dominated by its full-graph analogue with factor $1+\mathcal E$. Apply `eq:betterend` at $v$ with $n=m,N=s$, then use `eq:testremote` on $P$. The weights total $O(H)$ on the retained range after excluding the two balls of radius $r_{20}$. The gain is $C/B$ on this sum. |

In these estimates a finite deterministic leg from a terminal $y$ with $G(y)\ge j^{-C_0}\langle y\rangle^{-2}$ gives
$k_y(v)\le Cj^{C_0}(G(v)+G(v-y))$.
Before introducing another denominator, discard contributions with a new leg below $j^{-M_0}\langle d\rangle^{-2}$ by bounding that leg with this small factor times its inverse-square envelope. In particular a bad leg $v-y$ in $k_y$ gives at most $C j^{C_0-M_0}(\langle v\rangle^{-2}+\langle v-y\rangle^{-2})$, by the triangle inequality and the infrared bound for the other factor. The other bad leg gives the analogous bound. On a ball of radius $3t^{-1/2}T^{100}$ the square sum of each envelope is $O(T)$ and $T\asymp j$. Products with one further visit weight thus have polynomial cost, independently of $M_0$. Choose $M_0$ after the target additive error. Only then apply the endpoint comparison with constants depending on $M_0$. For the omitted tail use exponential decay beyond the sharp length $L_*\le C t^{-1/2}T$, which dominates the polynomial volume and all full normalization factors here. A discarded summand is not a discarded site for any other summand that has no such bad leg.

For the reciprocal factors there is a direction to check. If $N$ counts all common sites in the region over which a hit is being distributed, write the hit as $\sum_v{\bf1}_{\{v\text{ common}\}}/N$. Excluded marks cost at most their unweighted first moment, since $1/N\le1$ on every mark. For a retained mark the entire local test ball lies in the region, so $1/N\le Z_v$. When the hit is global the denominator is global even if the subsequent sum is restricted. When the hit is on a radial set one must first remove its boundary strips, retaining the full denominator. Dividing only by a count of the retained marks could reverse this upper bound. For the earlier-hole upper bound, first relax the hit to all common sites of $P$ in that radial set before distributing its mass.

Finally, if $\mathcal M(Z^{1+\kappa})\lesssim\Omega B^{-1-\kappa}$ and $\mathcal M(E)\lesssim\Omega\sqrt{\tau}$ with $\tau=\Omega/B$, then
\[
 \mathcal M(Z{\bf1}_E)
 \le \mathcal M(Z^{1+\kappa})^{1/(1+\kappa)}
       \mathcal M(E)^{\kappa/(1+\kappa)}
 \lesssim \tau^{1+\kappa/(2(1+\kappa))}.
 \tag{5}
\]
This is the inverse moment used in `eq:twoloss`. For `eq:lossconn` the event estimate $O(\Omega^2/B)$ gives the stronger power $1+\kappa/(1+\kappa)$, allowing the same common exponent since $\tau=O(1)$. These implications neither prove independence under the event nor use it.

### A displaced terminal and the earlier local cost

The finite comparison for `eq:remoterow` needs two estimates. First
one pays a reciprocal while retaining the probability of the visit.
Then one controls its product with an earlier contact cost in the same
component. These are different statements, even if all the currents
used for the reference reciprocal are independent of that component.

Here are the cutoffs used by `PinVisitLocal`, `RetainedPrice` and
`LeadingPrice`. Take $t$ sufficiently small and $0<s\le t$ with
$T(s)\le3T(t)/2$, where $T=-\log t$ at argument $t$. Use
$\beta=\beta_c-s$, $G=G_\beta$, $B_t=B(\beta_c-t)$ the ordinary
full bubble, and
$R_j=\lfloor\exp(T(t)/2-jT(t)^{1/100})\rfloor$.
Put $N=\mathtt{farRadius}(s)$, $\xi=4^8/T(s)^8$,
$\eta=T(t)^{-80}$, $m=\lfloor\exp(T(t)/20)\rfloor$.
An eligible displacement for $(u,r,n)$ means
$r<|x|\le n$ and $G(x)(1+|x|)^2\ge u$, with the maximum norm.

In a finite free volume containing $0,x$, take the component $P$ at
zero of the sum of one current pinned at $x$ and one star current.
The finite pin row is weighted by $1/G(x)$ and the star row by
$1/\chi(\beta)$ throughout. Write $E_x$ for this integral, of total
mass at most one. The crude estimate
$E_x 1_{v\in P}\le G(v)(1+G(v-x)/G(x))$
is `pinVisit_point`, even for coincident labels. For the following
stronger estimate take $x$ eligible for $(\xi,R_{360},N)$. Take
$|v|>R_{385}$ with $v$ eligible for $(\eta,R_{405},N^2)$ and
$|v-x|>R_{405}$. Write $r_x(v)=G(v-x)/G(x)$.
Use $U=v+\Lambda_m$, and let $H$ be an independent double star at
$v$ reached only by paths inside $U$, with the original full terminal
weights. The score $J_v(P)$ is zero when $v\notin P$. Otherwise it
is the integral over $H$ of $1/|H\cap P\cap U|$. The mark itself
belongs to both sets. Uniformly in the indicated parameters, eventually
in the finite volume after fixing the temperatures,

$$
 E_x J_v(P) \le G(v)\left(
 \frac K{B_t}+ r_x(v)
 \begin{cases}
 K/B_t & v-x\text{ eligible for }(\eta,R_{405},N^2),\\
 1 & \text{otherwise}.
 \end{cases}\right)
$$

For this upper bound shrink $P\cap U$ to the part reached locally
from $v$. This only increases the reciprocal. In
`IsingCurrent.Price.mixed_inverse`, the tested remote switch is
applied with two distinct terminal weights before normalising by any
visit probability. The two possible terminal assignments contribute
separately. Reversal to a pin from $v$ to zero and a star costs
$G(v)(I+\varepsilon)$, where $I$ is the reciprocal for two independent
local double stars. Reversal involving the other fixed endpoint costs
$G(v)r_x(v)(I+2\varepsilon)$ when its displacement is eligible, and
$G(v)r_x(v)$ otherwise. Only this second term loses the gain.
The needed comparison is at $R_{420},R_{410}$ with the actual local
test supported inside $m$. The mesh error
$\varepsilon=\mathtt{logPrice}(R_{420},R_{410})$ decays faster
than any fixed power of $1/T(t)$, and `pin_inverse` gives $I\le C/B_t$.
The remaining two-hit cost from the switch is twice the product of
the two single-hit integrals. By `PinVisitNoise` it is bounded by

$$
 C G(v)\left(\frac{m^2}{R_{405}}\right)^2
 \frac{\mathtt{crossingLog}(m)^2}{\xi\eta}.
$$

In particular the small endpoint weights are paid explicitly, and
$2\log m\le T(t)/10$ while $\log R_{405}\ge T(t)/4$ eventually.

For a second endpoint $y$ eligible like $x$, assume
$|x-y|\ge R_{350}$. Put $k_x(v)=G(v)(2+r_x(v))$ and
$D=\sum_{|v|>R_{400}} k_x(v)k_y(v)$. The sum converges at fixed
subcritical temperature by `summable_dualTail`. For any finite set
$V$ of the above marks, let $F(P)=\sum_{v\in V}k_y(v)J_v(P)$.
The two rejection estimates `shifted_single` and `shifted_double`
control the loss from the failed $v-x$ leg after expanding $k_y$.
The total error is at most $3/T(t)^{11}$. Thus `retained_price`
gives $E_x F\le KD/B_t+T(t)^{-9}$. No eligibility of $v-y$
is assumed in this step.

For the product with $L(P)=\mathtt{localMark}(R_{430},R_{425},P)$,
suppose the earlier local price $w\le W/B_t$, with $W\ge0$ fixed,
and assume `Shifted.BoundCovariance`. Its precise hypothesis is the
upper comparison for $E_x(Lf)$ with
$\mathtt{markPrice}\,E_x f+T(t)^{-150}$ for every test $0\le f\le1$
depending only on membership outside $R_{390}$. This applies to the
capped score since $R_{390}+m\le R_{385}$. The uncapped score is
dominated by $\sum_{v\in P} k_y(v)$, using the mass bound on $H$.
The pinned second moment in `pin_trim` pays removal of the cap
$T(t)^{100}$ with total comparison error at most $T(t)^{-48}$.
The finite `markPrice` is within $1/B_t$ of $w$ eventually. Hence
`leading_price` gives

$$
 E_x(LF)\le (W+1)K D/B_t^2+T(t)^{-8}.
$$

This is the version for full component membership with an independent
local reciprocal reference. It leaves the tested covariance and
the transfer from the actual deleted-domain prices as separate
obligations. The small factor $w$ can only be used after that tested
comparison, never from a marginal bound on $F$ alone.

## 6. Quadratic simultaneous hit bounds on the full graph

This section gives a stronger estimate for the two probabilities in [rates](../proofs/rates.tex). It uses no comparison of a current sampled on a depleted graph. The [other quadratic-loss proof](quadratic-loss.tex) yields the same two consequences for the scale equations by a different argument. The two derivations use the same absorption for a square with one supplemented arm. They differ in the transfer to a Palm component and in the connected-visit estimate.

### Statement and inputs

Use the scale window of Section 5 of this note, $H=j^{1/100}$ and
\[
    \eta=H/T,\qquad \theta=(B-B_r)/B+\eta,\qquad L_0=B\theta.
\]
This version does not need $B\asymp T$. Throughout $\theta\ge\eta$, $L_0\ge\eta$ and $B\lesssim T$. Take $0,a,b$ with **all three** mutual distances in $[r_{30},r_{80}]$, omitting $b$ when bounding the square. Let $P$ have law $W^{0*}$ or $\mu_0$. Use a fresh independent supplemented arm to define
\[
 f_a(P)=\mathbb P^{a*,\varnothing}(C_a\cap P\ne\varnothing).
\]
For the other experiment take an independent pair of single currents from $a,b$ to weighted endpoints. In their sum write $U=C_a\cup C_b$ and $I_0=\{a\leftrightarrow b\}$. We claim
\[
 \mathbb E f_a(P)^2\lesssim\theta^2,\qquad
 \mathbb P(I_0,\ U\cap P\ne\varnothing)\lesssim\theta^2 .
 \tag{6}
\]
In particular the two orders in the original estimates can both use $\gamma=1$, since $\theta\lesssim\Omega/B$ by $B\lesssim T$. For random $V\subset P$ the deficits $1-G_{V^c}(a,h^*)$ and $1-G_{V^c}(b,h^*)$ are bounded by $f_a(P)$ and $f_b(P)$. Their expected product is $O(\theta^2)$ by Cauchy–Schwarz. The suppression of the interaction is nonnegative by the fourth-order coefficient comparison and bounded above by the connected hit probability in (6). Indeed the weights of connected components avoiding $V$ can only increase upon deletion, by Griffiths for the ratio of the complementary and full sourceless partitions. The two signs in the disconnection expansion are therefore
\[
 \mathbb E J_{V^c}(ah^*,bh^*)
 =1-\mathbb E d_V(a)-\mathbb E d_V(b)-I(a,h^*;b,h^*)
    +\mathbb E[d_V(a)d_V(b)]
    +\mathbb E[I(a,h^*;b,h^*)-I_{V^c}(a,h^*;b,h^*)],
 \qquad d_V(x)=1-G_{V^c}(x,h^*).
\]
Only the last two terms are asserted nonnegative here. This identity does not provide a monotonicity principle for $J$.

For (6) we use the following inputs.

* The leaf bounds in [the pre-spatial calculation](pre-spatial.tex) hold at cutoff $r$ and its fixed multiples. In particular
\[
 \sup_u\sum_{|v|\ge r}G(v)G(v-u)\lesssim L_0,\qquad
 \sum_v G(v)G(v-u)\lesssim L_0\quad (|u|\ge r).
\]
For the first bound use $S_r\sup_{|v|\ge r}G(v)\lesssim B/T$ where $|v-u|\le r$ and Cauchy–Schwarz where $|v-u|>r$. This follows from the dyadic estimate after the sliding inequality in Section 2 of the manuscript. For the second use the first at cutoff $r/2$ on one of the two legs.
* Use the tested comparison for a pair of source components in Section 5 above, the three-visit or two-visit upper bound on the two marks of $P$, full-lattice mixing and equal-graph crossings. The comparison of a bounded local test with its exterior is applied only at a fixed power gap. Polynomial error bounds of every fixed order suffice, as in the marker argument of Section 2 with the corresponding fixed moment.
* The inverse input is only $\int Z_v\,d(\Pi_v\otimes\Pi_v)\lesssim1/B$. Here $\Pi_v$ denotes the local component from two independent weighted arms at $v$ in $v+\Lambda_m$, with $m=r^{1/100}$. A deterministic arm from $v$ to an admissible endpoint can be substituted by full-lattice endpoint comparison with cutoffs $m,s=r^{1/5}$. This also covers the two separate diagram estimates at an internal mark $y$ below.

### Costs of marks and their exterior tests

Translate so the first root is zero. Put $R_f=t^{-1/2}T^{100}$. Retain marks $v$ within $R_f$ of zero and at distance at least $r$ from the specified roots. For any fixed required precision discard a deterministic leg $v-x$ below $j^{-M}\langle v-x\rangle^{-2}$ by the procedure in Section 5, choosing $M$ first. A discarded summand costs a negligible amount after summation against the other visit weight. In particular the weight for $P$ is at most $2G(v)$ and for $U$ at most $G(a,v)+G(b,v)$. Where the two latter terms occur separately, discard just the assignment involving the small leg. Do not discard a large $G(a,v)$ because $G(b,v)$ happens to be small. Deterministic threshold errors before switching cost $O(j^{-M}T)$ in the two-leg sums, and $O(j^{-M}T^2)$ in the later four-leg sums. Both follow by Cauchy–Schwarz using the $O(T)$ squared sums of the envelopes on a ball of radius $3R_f$. The excluded small balls and tails have the negligible **first moment** bounds of Section 5. A discarded mark never changes the denominator used for the remaining marks.

For the square write $\mathcal R$ for the retained marks and
\[
 S_a(P)=\sum_{v\in P\cap\mathcal R}G(a,v).
\]
For either initial law $\mathbb E S_a(P)^2\lesssim L_0^2$. Indeed the three-site path estimate or the two-visit estimate bounds each term for $v,w\in P$ by a fixed sum of
$G(v)G(v-w)$, $G(w)G(v-w)$, $G(v)G(w)$. Sum from the leaves with the weights $G(a,v)$, $G(a,w)$, using $|v-a|,|w-a|\ge r$. This includes $v=w$. The same bound holds for the reflected row $\sum_{v\in\mathcal R}G(a,v)\mathbf1_{\{-v\in P\}}$, with the pole at $-a$.

Here is a common exterior test estimate after a switch. At a retained mark $v$, take either two weighted arms, or one admissible deterministic arm to a specified root and one weighted arm from $v$. Let $C$ be the global component of $v$ in their sum. For $l=\lfloor r^{1/3}\rfloor$, $b_0=\lfloor r^{2/5}\rfloor$, let $\widehat C$ consist of the sites at distance greater than $b_0$ from $v$ connected to radius $l$ at radii at least $l$ in coordinates centred at $v$. With probability $1-O(r^{-c})$ it is exactly $C\setminus(v+\Lambda_{b_0})$. A false visit entails a neutral crossing on the complement of $C$ from $l$ to $b_0$, excluding all designated sources. This controls any discrepancy at once. For $|z-v|\ge r$, on the good event both differences
\[
 |f_z(C)-f_z(\widehat C)|,\qquad
 |G_{C^c}(z,h^*)-G_{\widehat C^c}(z,h^*)|
\]
are bounded by $C b_0^4/r^2=O(r^{-2/5})$. For the hit probability use the one-visit sum over the omitted ball. For the surviving row use the deletion bound on $\widehat C^c$ with the same full terminal normalization. If $z$ itself was deleted both rows are zero. The two functions take values in $[0,1]$ even on the exceptional event. The claim remains uniform in $z$.

For a local test $F\in[0,1]$ of the paths from $v$ in the ball of radius $m$, and either of these functions $D_z$, it follows that
\[
    \mathbb E[F D_z(C)]
       =\Pi_v(F)\,\mathbb E D_z(C)+\mathcal E .
    \tag{7}
\]
Indeed $D_z(\widehat C)$ is measurable on the exterior of radius $\lfloor l/2\rfloor$. Compare the joint restrictions of each independent arm at cutoffs $m,\lfloor l/2\rfloor$ and replace the deterministic endpoint locally at cutoffs $m,s$. All log gaps are positive fixed fractions of $j$ and all outer cutoffs lie below $\rho_2$. For the terminal at distance at least $r$ the retained lower threshold gives admissibility at both choices. Formula (7) is additive on the law of these independent arms. When used for the switched visit of a supplemented arm from $x$ it is multiplied by $G(x,v)$. It does not assert relative mixing conditional on a small hit probability.

### A hit probability squared

Put $q_2=\mathbb E f_a(P)^2$ and let $\overline Z_v(P)$ average the local reciprocal $Z_v$ against one independent $\Pi_v$, holding the local paths of $P$ from $v$ fixed. This test requires the generating currents of $P$, since $P$ as a vertex set need not determine local paths. Multiply the probability that $L\sim W^{a*}$ hits $P$ by $f_a(P)$, conditional on $P$. Distribute this hit **uniformly among all common sites**. Discarding the excluded marks and replacing the whole reciprocal by $Z_v$ gives an upper bound. At fixed $P$, switch $L$ at $v$ and compare the local switched law with $\Pi_v$:
\[
 q_2\le\sum_{v\in\mathcal R}G(a,v)\,
  \mathbb E_P[\mathbf1_{\{v\in P\}} f_a(P)\overline Z_v(P)]
    +\mathcal E.
 \tag{8}
\]
The comparison errors are summed with $G(a,v)\mathbb P(v\in P)$ and so cost at most a factor $C L_0$.

If $P\sim W^{0*}$, its visit switches to independent arms from $v$ to $0,*$ with prefactor $G(v)$. Apply (7) to $\overline Z_v$ and $f_a$. Since $\Pi_v(\overline Z_v)\lesssim1/B$, the right hand side of (8) is at most
\[
            (C/B)\,\mathbb E_P[f_a(P)S_a(P)]+\mathcal E .
 \tag{9}
\]
Here the true hit probability was restored on the exterior side before undoing the switch.

For $P\sim\mu_0$, use the translation-invariant unrooted measure $\mu$ lifted to the uncoloured sum and the designated component:
\[
 \sum_{x,y}h_x^*h_y^*\,\mathcal W^{xy,\varnothing}
       [\,\cdot\,\text{ on }(n_1+n_2,C_x)] .
\]
Its restriction to a visit at $v$ has mass one and preserves all tests of the sum under switching to two weighted arms at $v$. This follows first for fixed endpoints, then by truncation at fixed subcritical temperature. Translate each summand in (8) by $-v$. The requirement $v\in P$ becomes the new root and the original root becomes a required visit at $-v$. Thus the sum is exactly
\[
  \mathbb E_{\mu_0}\big[\overline Z_0(P)\,\mathcal B(P)\big],\qquad
  \mathcal B(P)=\sum_{v\in\mathcal R}G(a,v)
          \mathbf1_{\{-v\in P\}} f_{a-v}(P).
\]
The same translation with test one gives
$\mathbb E\mathcal B=\mathbb E[f_a(P) S_a(P)]$.

To separate the factors, cap $\mathcal B$ at $j^{A+4}$ for target accuracy $j^{-A}$. Its second moment is $O(L_0^2)$ by the reflected row estimate, so the cap costs $O(j^{-A-2})$. Use $\widehat C$ at the new root zero in all exterior tests. On the good event $-v$ is retained accurately for every $v$ because $|v|\ge r$. The error in $f_{a-v}$ is at most $C r^{-2/5}$ since $|a-v|\ge r$. Thus on this event the mean change of the capped sum is at most $C r^{-2/5} L_0$ by the reflected row bound. On its complement pay $j^{A+4} O(r^{-c})$. Use the joint comparison of the two weighted arms at $m,\lfloor l/2\rfloor$, paying at most $j^{A+4}\mathcal E$. Return to the true capped sum in the exterior mean, then remove the cap with the original second moment bound. This proves (9) also for $\mu_0$. Applying a variation error separately to each summand after re-rooting could have cost order $\chi$.

Finally (9) and the second moment bound for $S_a$ imply
\[
      q_2\le C\theta\sqrt{q_2}+\mathcal E
                \le \tfrac12 q_2+C'\theta^2+\mathcal E .
\]
Since $\theta\ge H/T$, the first bound of (6) follows. It also gives $\mathbb E f_a(P)\lesssim\theta$.

### A connected pair meeting the independent component

For a test $F\in[0,1]$ of the part of $C_v$ reached inside $v+\Lambda_m$ define
\[
  R_a(v)=G(a,v)-\sum_K W^{b*}(K)
               G_{K^c}(a,v)G_{K^c}(v,h^*).
\]
Write $R_b(v)$ for its counterpart after exchange. The key estimate is
\[
 \mathbb E^{a*,b*}[\mathbf1_{I_0}\mathbf1_{\{v\in U\}}F]
     \le [R_a(v)+R_b(v)]\Pi_v(F)+e(v),
 \qquad
        \sum_v G(v)e(v)=\mathcal E,
 \tag{10}
\]
where the sum is on the geometrically retained marks. The error can be taken nonnegative and uniform over $F$. If a term has a failed lower threshold it may be included in $e(v)$ by the crude bound $G(a,v)$ or $G(b,v)$ for that assignment.

For the unconditional union visit, the tested comparison of Section 5 gives at most the sum of the two supplemented visit integrals, up to its variation error. This error costs $C m^8\langle v-a\rangle^{-2}\langle v-b\rangle^{-2}$. One distance factor gains $r^{-2}$ and the other summed against $G(v)$ costs $O(T)$ by Cauchy–Schwarz. For the assignment from $a$, switching gives $G(a,v)\Pi_v(F)$ up to negligible error times the same $G(a,v)$. We must **subtract** the disconnection part while keeping the test.

On disconnection a visit at $v$ belongs to exactly one of the two root components. For the $a$-visit contribution, expose the visited component first. Its internal paths are preserved in the supplementary representation, since all paths from $v$ in the sum stay inside this component. At the visit switch this supplemented pair to arms from $v$ to $a,*$. The disconnection contribution is exactly
\[
 G(a,v)\,\mathbb E^{va,v*}
       \left[F(C_v)\,G_{C_v^c}(b,h^*)\right].
\]
This follows by summing over the interior counts with the zero boundary-edge counts fixed, leaving the $b$-row on the complement. Use (7) with $z=b$ to factor out $\Pi_v(F)$, at error $\mathcal E G(a,v)$. Evaluate the remaining **untested** mass by exposing the $b$-component first. Its value is
\[
    \sum_K W^{b*}(K)G_{K^c}(a,v)G_{K^c}(v,h^*)
          =G(a,v)-R_a(v)
\]
by the one-visit identity on the complement. The two exposures are needed in this order because the second expression alone does not preserve $F$. Exchange $a,b$ for the other visit. This proves (10). It includes repeated endpoints, with any zero-length source pair retaining its designated root and all deleted endpoints carrying zero mass.

The sign and the size of the coefficient in (10) can now be checked without local tests. Griffiths gives $0\le R_a(v)\le G(a,v)$, and exactly
\[
 \begin{aligned}
 R_a(v)
 &= I(a,v;b,h^*)+G(a,v)I(v,h^*;b,h^*)\\
 &\quad-\sum_K W^{b*}(K)A_K(a,v)A_K(v,h^*).
 \end{aligned}
\]
Dropping the last nonpositive term gives an upper bound. Using the two weighted diagrams for the connected visit in Section 5 gives
\[
      \sum_v G(v)[R_a(v)+R_b(v)]\lesssim L_0^2/B .
 \tag{11}
\]
For clarity, after a second mark $y$ on an independent supplemented hit used to bound each interaction, the two products are
$G(v)G(a,y)G(b,y)G(v,y)$ and $G(v)G(a,v)G(v,y)G(b,y)$. The errors for short and weak legs are as in Section 5. The factor $1/B$ comes from the full local reciprocal at $y$ with no earlier restriction on that new marked experiment. In the first product sum $v$ using $|v|\ge r$, then $y$ by the separation of $a,b$. In the other sum $y$ using $|v-b|\ge r$, then $v$ using $|v|\ge r$. Each leaf costs $O(L_0)$, including when $L_0<1$. This proves (11).

Finally at the original mark $v$, hold the independent $P$ fixed and take $F=Z_v$ in (10). The indicator $v\in P$ multiplies all terms. The integral with $\Pi_v(F)$ on the right is the local test $\overline Z_v(P)$. Its mean with the indicator $v\in P$ is bounded by $C G(v)/B$ up to errors negligible after multiplication by $G(a,v)+G(b,v)$. For $W^{0*}$ use the exact switch at $v$ and endpoint comparison. For $\mu_0$ use the tested upper bound from Section 5 with the two roots both zero. The error $C m^8\langle v\rangle^{-4}$ is summable against the two visit envelopes at negligible cost, and a failed deterministic leg to zero may be discarded at its crude weight. There is no division by the disconnection probability. Since the true hit uses the whole reciprocal, (10)–(11) give
\[
 \mathbb P(I_0,\ U\cap P\ne\varnothing)
 \le \frac C B\sum_v G(v)[R_a(v)+R_b(v)]
         +\mathcal E
 \lesssim L_0^2/B^2,
\]
as required.

### Comparison with the disjoint-component proof

The [alternative proof](quadratic-loss.tex) controls the decrease of the interaction and the product of deficits directly under $\mu_0$. It transfers from $W^{0*}$ by a symmetric exchange of three disjoint components and uses partition separation for a switched pair on a depleted graph. No such partition separation or triple exchange is needed for (6). The price here is the two-point marked bound under $\mu_0$, the uncapped-to-capped transition of a whole reflected sum, and the connected-visit diagrams (11). The probability bounds (6) are stronger than the two response estimates used in the flow. Both arguments use only a first reciprocal on the full graph. Neither replaces a depleted probability law by a full-lattice probability or controls a signed simultaneous-deletion derivative. The conclusion concerns the two losses in the leading scale equations.

### Formal route to the six ordinary squares

[SquarePrice](../formal/SquarePrice.lean) uses only the full-graph
ordinary-arm square in the disjoint-component argument. The passage
to depleted arms can use [the component-mass inequality](connected-hit.tex)
and [LatticeLoss](../formal/LatticeLoss.lean). This avoids assuming a
quadratic bound for every triple hit under the Palm law.

Here is the exact estimate used by `Thermal.Physical.second_price_all`.
Set $T=\log(1/t)$, $R_j=\lfloor\exp(T/2-jT^{1/100})\rfloor$,
$R=R_{360}$, $\beta=\beta_c-s$ and $B_t=B(t)$, the full ordinary spin
bubble at deficit $t$. For all sufficiently small $t>0$, all
$0<s\le t$ with $\log(1/s)\le 3T/2$, and $\|c-a\|_\infty\ge R_{350}$,
\[
 \sum_P W_\beta^c(P) f_a(P)^2
 \le K\left[\left(\frac{B_s}{B_t}-1\right)^2+B_t^{-1/2}\right].
\]
Here $W^c$ has one weighted terminal with weight $1/\chi(\beta)$
and one sourceless supplement. Three pairwise separated roots give
all six ordered terms. No directional symmetry is used.

The finite proof of [the retained hit](../formal/HitRetained.lean)
takes the detector comparison directly on the two currents
starting at the mark $v$. Write $p=G_\beta(c-v)$ and $q=G_\beta(a-v)$
for their **infinite-volume** spin entries. The current from $v$ to
$c$ uses terminal weight $p^{-1}$ and similarly for $a$. Each finite
mass is at most one. Retain the event of hitting the independent
component $K$, and mark a second hit. Switch both marked visits.
In the second switched pair replace just the fixed arm by a star arm
in the local inverse. In the first pair separate the inner counts from
the exterior counts jointly, once on each of its two currents. This
produces four independent local star arms and the original exterior
mass. For the local inverse bounded in mean by $C$, the result is at
most $q C$ times the original mass of the first hit, plus
$pq(C\tau+3\varepsilon)$. Here $\tau$ bounds the false detections
and $\varepsilon$ is the one-current comparison error. There is no
division by a finite spin entry, the earlier hit probability, or any
depleted terminal row.

Use the integer parts of $\exp(T/512)$ and $\exp(T/256)$ for the
local inverse count and paths. The comparison ends at
$P_0=\lfloor\exp(T/128)\rfloor$. The hit detector starts at $d=2P_0$.
Require $K$ to avoid the box of radius $D=\lfloor\exp(T/16)\rfloor$.
A one-visit estimate gives an extra exceptional mass $pq\eta$ with
$\eta=O(D^4/R^2)$. For false detections one may sum the sourceless
two-point square over the $d$ and $D$ spheres, giving
$\tau=O(d^4/D)$. Both costs and $\varepsilon$ decay faster than every
power of $1/T$. The terminal lower threshold $(4/\log(1/s))^8$
suffices at $P_0$ because $\log P_0\ge T/256$. The local mean bound
$C\lesssim B_t^{-1}$ follows by sliding, the already established
lower tail and the path estimate. For each pole sum one leaf is at
most
\[
 L=C\left[B_s-B_R(\beta)+
 \frac{I^2}{R^2}(1+40R(R+1))\right]
\]
for the infrared constant $I$. This holds even with the other pole
at an arbitrary site. Sum the near box there by the infrared mass
bound and use the bubble tail elsewhere. [The finite square
estimate](../formal/HitBudget.lean) gives $2L^2$ plus twice the
retained and discarded error budgets. At fixed temperatures the
admissible marks form a finite set, so all comparisons apply
simultaneously before taking the free limit. Finally
$|B_R(\beta)-B_t|\le\sqrt{B_t}$ and the discarded pole sum is at
most $B_t^{-1/2}$. These bounds give the displayed rate.

## 7. Audit of the quantitative Laplace route

The revised [Laplace proof](../proofs/laplace.tex) and [lower-tail proof](../proofs/inverse.tex) use only two moments of the intersection count and a separated-edge comparison. This section checks their estimates and gives an optional improvement **after** the lower-tail iteration. In this section $a_R=4\overline B_R$, so the reference transform for $X_R/a_R$ is $(1+s/2)^{-2}$, not $(1+s)^{-2}$. The intersection includes the root and $a_0=1$. For an annulus with inner radius zero, subtracting that one site exactly gives $X_R-X_0$. Equal floors of the annulus radii give the identity with both sides one.

### Quantifiers and error propagation in the initial recursion

For fixed $0<\epsilon<1$ and $R\le\rho$ let $a=a_R$ be large, $N=\lfloor a^{1-\epsilon}\rfloor$, $d=a/N$, and use the first crossings $r_i$ of levels $id$ for $1\le i<N$, with $r_0=0$ and $r_N=R$. Write $v_i=a_{r_i}/a$, $\Delta_i=v_i-v_{i-1}$. Bounded overshoots give $1/(2N)\le\Delta_i\le 2/N$. Replacing these fractions by $1/N$ separately at every step could lose $N/a$ in the summed error. The actual increments avoid this issue.

For two successive positive radii $L,r$ define $D=\min(\log(r/L),\log(r)/2)$. The bounded dyadic increments give $D\gtrsim d$. If $\log L\ge\log(r)/2$, sliding gives $D\gtrsim(\log r)/N$. Otherwise this last bound is immediate. Hence $D\gtrsim\max(a^\epsilon,(\log r)^\epsilon)$ by distinguishing $\log r\le a$ and $\log r>a$. Both bounds are important. The first absorbs powers of $a$ in test truncations, while the second absorbs logarithms of the radius even when $\log r\gg a$. At cutoffs $l=r e^{-3D/4}$ and $m/2=r e^{-D/2}/2$ the ratio $L/l\le e^{-D/4}$, and $l^2/\chi\lesssim e^{-3D/2}$ since $r\le \rho$. The exterior false-positive bound is $O(L(m)L(r)e^{-D})$, where $L(\cdot)$ is the crossing logarithm. The edge log gap is at least $D/5$. Consequently the localizations and joint comparison give errors $\mathcal R=O_{\epsilon,k}(a^{-k})$ for every fixed $k$, before any fixed polynomial multiplier. One may also use the full-lattice variant of Section 2 with gap exponent $\epsilon$ and sufficiently many marker moments.

A useful point about this comparison is that it holds with **the entire membership field beyond $r$** in place of a shell count. Indeed the bad event already covers any discrepancy anywhere outside $\Lambda_r$ for each pair. The outer test then reads only exterior edges. This applies up to any deterministic radius, including $2R$ or infinity, since the crossing error depends only on the lower cutoff. For infinite tests one can also pass from cylinder tests using finite measure approximation. In particular, if $V$ is a nonnegative function of the exterior membership field, $\mathbb E(V/a)^2\le C$, and $|F|\le1$, then
\[
 \mathbb E[(V/a)F(X_L)] = (\mathbb E V/a)\,\mathbb E F(X_L)+\mathcal R.
 \tag{12}
\]
Cap $V/a$ at $a^k$ for target error $O(a^{-k})$ and use the joint comparison at exponent larger than $2k$ for the capped test. The bound holds uniformly over such functions.

For a single increment $j\ge3$, set $L=r_{j-2}$, $r=r_{j-1}$, $U=r_j$. Let $A=\Lambda_U\setminus\Lambda_r$, $H=K\cap K'$, $Z=|H\cap A|$ and $Z'=X_r-X_L$. The $2L$ boundary strips of $A$ cost $O(L/r+L/U)=\mathcal R$ in expected count by $m(v)^2\le 4G(v)^2$. When the outer mark is off those strips, every site of the preceding interval lies more than $L$ away. Thus the mixed second moment of the trimmed $Z$ and $Z'$ is at most $C(B_{2U}-B_L)^2\lesssim d^2$. The same holds for the expected number of ordered pairs in $A$ at mutual distance greater than $L$. All three distances among the marks and zero exceed $L$, as required by the second-moment path bound. The strip must be paid for before this estimate. It costs only its first moment for the bounded Laplace tests.

These estimates justify the two errors $O(s^2/N^2)+\mathcal R$ and $O(u/N^2)+\mathcal R$ in the single-increment formulas of [the Laplace proof](../proofs/laplace.tex). The latter uses (12) with $V=Z$. The translation by the mark is on the unrooted $\mu\otimes\mu$ and interchanges the old and new required visits. The $a^{-1}$ prefactor multiplies $Z$, not its conditional probability at a fixed site. The comparison first sums over the entire shell. No density of a prescribed rare visit is inverted.

Write $P_j(s)=\mathbb E e^{-sX_{r_j}/a}$, $Q_j(s)=\int_0^s P_j(u)\,du$. For $s\le N/4$ the $Q$ update is nonexpansive on $[0,s]$ because $\Delta_j s\le1/2$. The comparison starts at $j=2$ by the Taylor estimate with $\mathbb E X_{r_2}^2\lesssim d^2$. Its accumulated $Q$ error is $O((1+s)^3/N)$. In the $P$ update the multiplier of the preceding error lies in $[0,1]$, and the mixed error contains the factor $p(v_{j-1},s)=(1+v_{j-1}s/2)^{-2}$. Its left Riemann sum is bounded by $(1+s/2)^{-1}+2/N$ by monotonicity, yielding $O((1+s)^2/N)$ for the final error. For $s>N/4$ boundedness suffices. For a compact parameter range division by the inner transform costs at most $e^{s}$ by Jensen. Restoring an arbitrary inner cutoff costs one interval in first moment. Substituting $2s$ for $s$ yields the annular formula in the paper's units. Beyond $\rho$ the relative change of the mean is $O((\log T)/T)$ by sliding and the summable far tail, which is $O_\epsilon(a_\infty^{-1+\epsilon})$. This covers even the case of lower annulus radius $r\ge\rho$ by the first moment.

For the tail iteration of [the revised proof](../proofs/inverse.tex), take $D>4$ fixed here as a mean ratio, with $a_{R_i}=D^i+O(1)$ and $a_{r_i}=2D^{i-1}+O(1)$. In the annulus formula the parameter $D/2$ is in units $2\overline B_{R_i}$. Thus the inflation for $u\le D^{i-1}$ is at most $e$. The limiting upper bound for the small-count probability at that scale is
\[
          e\,\frac{4}{(1+D/2)^2}\le 16e/D^2<60/D^2 .
\]
The gap in this iteration is a fixed fraction of the logarithmic radius, and the errors $O_D(D^{-2i})$ remain summable after scaling by $D^{\sigma i}$ for every fixed $1<\sigma<2$. The initial index is $\max(i_0,\lceil\log_D u\rceil)$ with the trivial bound when it exceeds the last index. This gives the stated uniform lower tail including all cutoff radii. The paper's reciprocal rate follows by splitting the transform integral at $a^{1/4}$, with error $O_\epsilon(a^{-1/4+\epsilon})$ below the split and $O_\sigma(a^{(1-\sigma)/4})$ above it. Taking $\sigma>2-4\epsilon$ suffices.

### A refinement using the lower tail after it is known

The following stronger estimate is an internal derivation, separate from the paper's initial argument. For every fixed $0<\epsilon<1$ it gives
\[
 \left|\mathbb E e^{-s X_R/a_R}-(1+s/2)^{-2}\right|
       \lesssim_\epsilon a_R^{-1+\epsilon}(1+s)^{-1+\epsilon},
       \qquad s\ge0,\quad 1\le R\le\rho\ \text{or}\ R=\infty .
 \tag{13}
\]
The same estimate holds for the local four-arm count $Y_R$ in the revised local inverse corollary, with $1\le R\le S^\delta$, $S\le \rho$, where $S$ denotes its terminal scale. The bound will also give a rate for negative powers. **The initial compact-transform proof and lower-tail iteration above come first.** This avoids using (13) in its own lower-tail input.

Use the finite-radius notation above with $N=\lfloor a^{1-\epsilon}\rfloor$ and fix $1<\sigma<2$. For $g_i(s)=1+v_i s$, the lower tail gives
\[
            P_i(s)\lesssim_\sigma g_i(s)^{-\sigma}.
 \tag{14}
\]
This follows by integrating $\mathbb P(X_{r_i}/a_{r_i}\le u)\lesssim_\sigma u^\sigma$ against the exponential density after rescaling. In particular
$\int_0^s P_i(u)\,du\lesssim_\sigma s/g_i(s)$.
For $0\le s\le N/4$ the $g_i(s)$ at indices within any fixed number of each other are comparable. In the estimates for $j\ge4$ abbreviate $g(s)=g_{j-1}(s)$, $L'=r_{j-3}$, and keep $L,r,U,Z,Z'$ from the single increment. Write $A^-$ for $A$ with both boundary strips removed. Put
\[
 \psi_j(s)=\mathbb E(1-e^{-sZ/a}),\qquad
 T_j(u)=a^{-1}\mathbb E[Z e^{-uZ/a}].
\]

**One mark, keeping its exponential.** At $p\in H\cap A^-$ write $W_p=|(H\cap A)\setminus(p+\Lambda_L)|$. Since $p+\Lambda_L\subset A$,
\[
   0\le e^{-u X_L(p)/a}-e^{-u Z/a}
        \le e^{-u X_{L'}(p)/a}(1-e^{-u W_p/a}) .
\]
Sum the right hand side over these $p$ and translate by $-p$. With $z=-p$ the result after expectation and division by $a$ is exactly
\[
  \mathbb E[e^{-u X_{L'}/a} V/a],\qquad
  V=\sum_{z\in H\cap(-A^-)}
        \left(1-e^{-u |H\cap((A+z)\setminus\Lambda_L)|/a}\right).
\]
The function $V$ reads only memberships outside $\Lambda_L$ and $0\le V\le Z$. This is why (12) applies with inner radius $L'$ and outer cutoff $L$, even though after translation a membership can be as far away as $2U$. Undoing the translation with no exponential factor at the inner ball gives
\[
    \mathbb E V/a\le (u/a^2)\mathbb E\!\sum_{p\in H\cap A^-} W_p
                                     \lesssim u/N^2 .
\]
Consequently the difference in the first marker substitution is bounded by $C u\,g(u)^{-\sigma}/N^2+\mathcal R$. As in the initial argument $\mathbb E[Z e^{-u X_L/a}]/a=\Delta_j P_{j-2}(u)+\mathcal R$. In addition
\[
 \begin{aligned}
 P_{j-2}(u)-P_{j-1}(u)
    &\le \mathbb E[e^{-u X_{L'}/a}(1-e^{-uZ'/a})]\\
    &\le P_{j-3}(u)\,u\Delta_{j-1}+\mathcal R
      \lesssim (u/N)g(u)^{-\sigma}+\mathcal R .
 \end{aligned}
\]
Combining gives
\[
 T_j(u)=\Delta_j P_{j-1}(u)+O\big(u g(u)^{-\sigma}/N^2\big)+\mathcal R.
\]
For an upper bound alone $T_j(u)\le\Delta_j P_{j-2}(u)+\mathcal R$ by the same comparison. Integrating therefore gives
\[
 \begin{aligned}
 \psi_j(s)&\lesssim s/(N g(s))+\mathcal R,\\
 |\psi_j(s)-\Delta_j Q_{j-1}(s)|
    &\lesssim s^2g(s)^{-\sigma}/N^2+\mathcal R .
 \end{aligned}
 \tag{15}
\]
Here $\int_0^s u g(u)^{-\sigma}\,du\lesssim_\sigma s^2g(s)^{-\sigma}$ because $\sigma<2$.

**Two adjacent intervals.** Put $F_s(x)=1-e^{-s x/a}$ for $x\ge0$. First use the whole exterior field comparison of (12), with $Z,Z'$ both exterior to $\Lambda_L$. This gives
\[
 \mathbb E[e^{-s X_L/a}F_s(Z')F_s(Z)]
     \le P_{j-3}(s)\,\mathbb E[F_s(Z')F_s(Z)]+\mathcal R.
\]
For the last product mark $p$ in $Z$ and integrate:
\[
 \mathbb E[F_s(Z')F_s(Z)]
   =\int_0^s \frac1a
       \mathbb E\!\sum_{p\in H\cap A}e^{-u Z/a} F_s(Z')\,du.
\]
In the integrand discard the strips at cost $\mathcal R$ and bound $e^{-u Z/a}$ by $e^{-u X_{L'}(p)/a}$. The previous interval $A'=\Lambda_r\setminus\Lambda_L$ is wholly outside $p+\Lambda_L$ for all remaining marks. Translate again as above. The new exterior function is
\[
      V=\sum_{z\in H\cap(-A^-)}F_s(|H\cap(A'+z)|),
\]
bounded by $Z$. Its mean divided by $a$ is at most
\[
    (s/a^2)\,\mathbb E\big[ |H\cap A^-|\, Z'\big]\lesssim s/N^2 .
\]
Use (12), then integrate $P_{j-3}(u)$ from zero to $s$. This shows
\[
 \mathbb E[e^{-s X_L/a}F_s(Z')F_s(Z)]
             \lesssim s^2 N^{-2} g(s)^{-1-\sigma}+\mathcal R .
 \tag{16}
\]
This is the error in replacing $X_r$ by $X_L$ in
$\mathbb E[e^{-s X_r/a}F_s(Z)]$. The cost of restoring $P_{j-1}$ in the separated product has the same bound by (15) and the estimate on $P_{j-2}-P_{j-1}$. In (15) the second error is now multiplied by $P_{j-1}(s)$, and $2\sigma>1+\sigma$.

**Quantitative contraction.** Suppress $s$ from the notation. The resulting recursions are
\[
 \begin{aligned}
 P_j&=P_{j-1}(1-\Delta_j Q_{j-1})
                   +O\big((1+s)^2 N^{-2}g_{j-1}^{-1-\sigma}\big),\\
 Q_j&=Q_{j-1}-\Delta_j Q_{j-1}^2/2
                   +O\big((1+s)^3 N^{-2}g_{j-1}^{-1-\sigma}\big).
 \end{aligned}
 \tag{17}
\]
The second follows by integration since $1+\sigma<3$. Indeed the integral of $(1+u)^2 (1+v u)^{-1-\sigma}$ to $s$ is bounded by $C_\sigma(1+s)^3(1+v s)^{-1-\sigma}$, by splitting at $1$ and comparing $1+vu$ to $(u/s)(1+v s)$ beyond it. The errors $\mathcal R$ have been absorbed on $s\le N/4$. The exact curves $p_i=(1+v_i s/2)^{-2}$ and $q_i=s/(1+v_i s/2)$ have the same recursions by Taylor, with second derivatives in $v$ bounded by $C s^2g_i^{-4}$ and $C s^3g_i^{-3}$ on each step up to comparability of adjacent $g_i$. At $j=3$ Taylor in $s$ gives the starting errors $O(s^2/N^2)$ and $O(s^3/N^2)$ using the second moment at $r_3$.

There is a fixed $K_\sigma$ for which
\[
          Q_i,\ q_i \ \ge\ \sigma s/g_i
                      \qquad(v_i s\ge K_\sigma,\ i\ge3)
\]
when $a$ is large. Indeed choose $K_\sigma$ with $\int_0^{K_\sigma}(1+u/2)^{-2}du>\sigma$. The initial compact-transform estimate applied at $r_i$ gives
\[
 v_i Q_i=\int_0^{v_i s}\mathbb E e^{-u X_{r_i}/a_{r_i}}\,du
                   \ge \sigma
\]
uniformly because $a_{r_i}\ge 3d\to\infty$. The curve $q_i$ satisfies the same bound directly. The multipliers of preceding errors in (17) are
\[
     1-\Delta_j Q_{j-1},\qquad
     1-\Delta_j(Q_{j-1}+q_{j-1})/2.
\]
Both belong to $[0,1]$. Once $v_{j-1}s\ge K_\sigma$ they are at most
$1-\sigma\Delta_j s/g_{j-1}\le(g_{j-1}/g_j)^\sigma$
by convexity. Thus their products from any index $i$ to $j$ are bounded by $C_\sigma(g_i/g_j)^\sigma$. Before the threshold the $g_i$ are bounded, including one crossing step because $\Delta_j s\le1/2$.

Apply this product bound first to the $Q$ equation, using $\sum_{i=3}^j g_i^{-1}\lesssim N\log(2+g_j)/(1+s)$ by a Riemann sum. It gives
\[
          g_j^\sigma |Q_j-q_j|
       \lesssim_\sigma (1+s)^2 N^{-1}\log(2+g_j).
\]
For the $P$ equation the local errors similarly cost $C_\sigma(1+s)N^{-1}\log(2+g_j)$ after multiplication by $g_j^\sigma$. The mixed errors cost at most
\[
 \begin{aligned}
 \sum_{i=4}^j C_\sigma g_i^\sigma\Delta_i p_{i-1}|Q_{i-1}-q_{i-1}|
  &\lesssim_\sigma
     \frac{(1+s)^2}{N}\sum_{i=4}^j\Delta_i g_i^{-2}\log(2+g_i)\\
  &\lesssim_\sigma \frac{1+s}{N},
 \end{aligned}
\]
since $x^{-2}\log(2+x)$ is decreasing and integrable on $[1,\infty)$. At $j=N$ we have proved
\[
    |P_N(s)-(1+s/2)^{-2}|
         \lesssim_\sigma N^{-1}(1+s)^{1-\sigma}\log(3+s).
\]
For $s>N/4$ the same estimate follows directly from (14) and the reference curve. Choosing $\sigma>2-\epsilon$ and absorbing the logarithm gives (13) at finite radius.

**Infinite and local counts.** Put $c=(a_\infty-a_\rho)/a_\infty\lesssim(\log T)/T$. For $s\le a_\infty$ compare the two cutoffs keeping the denominator $a_\infty$. With $Z=X_\infty-X_\rho$ use separation of $X_{\lfloor\sqrt\rho\rfloor}$ from the whole exterior beyond $\rho$:
\[
 \mathbb E[e^{-sX_\rho/a_\infty}(1-e^{-sZ/a_\infty})]
   \lesssim_\sigma (1+s)^{-\sigma}\min(1,cs)+\mathcal R .
\]
Here the inner mean is comparable with $a_\infty$ by sliding. Replacing $a_\infty$ by $a_\rho$ for $X_\rho$ costs $O_\sigma(c(1+s)^{-\sigma})$ by the elementary bound $0\le e^{-(1-c)x}-e^{-x}\le C c e^{-x/4}$ when $c\le1/2$. Since $c\lesssim_\epsilon a_\infty^{-1+\epsilon}$ and $\sigma>2-\epsilon$, these bounds prove (13) at infinity. For $s>a_\infty$ use (14) for the infinite count.

For the four-arm local law with observation radius $R\le S^\delta$, take $l=\lfloor R\exp(-(\log R)^{\epsilon/2})\rfloor$. Reduce the arm restrictions inside radius $S^\delta$ to the weighted restrictions as in the local corollary, at cost $O_A((\log S)^{-A})$. With weighted arms the local count lies between $X_l$ and $X_R$ except with probability $O_A((\log R)^{-A})$ for every fixed $A$. Indeed the localization error is at most $C L(R)^2 (l/R)^{1/2}+C R^2/\chi$ and $R^2/\chi\lesssim S^{-2(1-\delta)}$. Here $R$ tends to infinity and all constants may depend on the fixed terminal and radius parameters. By sliding $1-a_l/a_R\lesssim(\log R)^{-1+\epsilon/2}$. On $s\le a_R$ the comparison therefore follows by squeezing between the two full transforms with the common denominator $a_R$ and applying (13) at $R,l$. Changing the parameter of the reference curve at $l$ costs $O_\epsilon(a_R^{-1+\epsilon/2}(1+s)^{-2})$ by differentiation. For $s>a_R$ use the lower tail of the local count. Bounded observation radii are covered by enlarging the constant since the count always includes the root.

**Negative moments.** For either count $Y$ in (13), and any fixed $0<b<2$, the Mellin integral gives
\[
 \mathbb E\left[(2Y/a_R)^{-b}\right]
  =\frac{2^{-b}}{\Gamma(b)}
          \int_0^\infty s^{b-1}\mathbb E e^{-sY/a_R}\,ds.
\]
The reference value is $\Gamma(2-b)$. For any $\lambda<\min(1,2-b)$ with $\lambda>0$, use (13) up to $a_R$ with sufficiently small $\epsilon$ and use the tail exponent $\sigma>b+\lambda$ afterwards. The error below the split is at most
\[
  C a_R^{-1+\epsilon}
       \left(1+\int_1^{a_R} s^{b-2+\epsilon}\,ds\right)
\]
and the error beyond it is $O(a_R^{b-\sigma})$. The result is
\[
  \mathbb E[(Y/(2\overline B_R))^{-b}]
                  =\Gamma(2-b)+O_{b,\lambda}(B_R^{-\lambda}).
\]
In particular $2\overline B_R\,\mathbb E[1/Y]=1+O_\lambda(B_R^{-\lambda})$ for every $0<\lambda<1$. With the independent visit comparison in Section 4 of this note one may replace $\overline B_R$ by $B_R$. For a local count this is the bubble at the **observation** radius. Comparability with $B_S$ at $R=S^\delta$ alone would not authorize replacing it by the bubble at the terminal scale in a sharp equivalent. The quantitative refinement has no effect on the need to establish all other analytic inputs of the main theorem.

### Which distributional precision enters the main flow?

Here is a set of compatible numerical exponents, conditional on the other geometric and spatial estimates of Sections 5–16. It uses a strictly greater than first inverse moment. The sharp Gamma inverse constant and its rate have no role in these particular losses.

1. Take the small-count exponent $d_0=51/40$ and $\kappa=1/4$. Thus $1+\kappa<d_0<13/10$. In the local estimate for $1\le R\le s^\delta$, the comparison cost $O((\log s)^{-13/10})$ is bounded by $O(B_R^{-d_0})$ since $B_R\lesssim\log(2+R)$. The other error from edge restriction can be paid in the same way. For the dyadic sum over $Y_R\in(2^{-i-1}B_R,2^{-i}B_R]$ the bound after multiplying by $B_R^{1+\kappa}$ is $C2^{-i(d_0-1-\kappa)}=C2^{-i/40}$. This transfers to `eq:invpower` since $s=r^{1/5}$, $\delta=1/20$ and $B_s\asymp B$ throughout the window. The terminal and support checks in Section 5 remain necessary.
2. For `eq:invM`, the full unnormalised marked measure has mass $O(\Omega)$, and the $5/4$ moment of the local reciprocal is $O(\Omega B^{-5/4})$. In `eq:twoloss` the second tested mass is $O(\Omega\sqrt\tau)$, $\tau=\Omega/B$. Hence Hölder gives $O(\Omega^{4/5}B^{-1}(\Omega\sqrt\tau)^{1/5})=O(\tau^{1+1/10})$. The connected case has $O(\Omega\tau)$ in place of $O(\Omega\sqrt\tau)$ and gives $O(\tau^{1+1/5})$. A common $\gamma=1/10$ works. These estimates still require the independent two-leg summations and the stated joint tested comparisons. The quadratic refinement in Section 6 would allow weaker input here.
3. For the original mesh $d_i\asymp(b_i')^{-1/4}$, the residual size in both recursions is $O(d_i^{1+1/10})$ with $H/B=O((b_i')^{-99/100})$ absorbed. After contraction, any power below $\gamma/4=1/40$ is admissible. Choosing $1/100$ leaves room for interpolation at relative scale $O(d_i)$ and matches the original `eq:Gcrit` rate. The lower bound on $g$ that excludes a zero amplitude in `eq:udisc` is supplied by the unrefined replica inequality. The upper estimate entering `prop:narrow` only requires $g\lesssim1/B$, from the ordinary supplemented hit inequality and the first inverse moment. No differentiation of a distributional equivalent occurs.

The inverse-only approach provides some $d_0>1$, possibly very close to one. The explicit choice $51/40$ above uses the annular limit and a comparison of order $(\log s)^{-13/10}$ or better. With only the inverse-only result take any $0<\kappa<d_0-1$, set $\gamma=\kappa/(2(1+\kappa))$ and retain any rate $0<\epsilon<\min(1/100,\gamma/4)$. The local rate losses do not affect the leading coefficient three if the rest of the proof is supplied.

## 8. Evidence and remaining dependencies

- The 14 pinned-law and shifted-score modules from `PinVisitPoint`
  through `LeadingPrice` built on Lean 4.19.0 and the pinned
  dependencies. Separate checks of the 45 public theorems and 17
  definitions or structures printed their types or definitions and
  transitive axiom dependencies. All used only the standard foundations.
  `WindowMatching` passed the same checks for its four theorems. Its
  input is the single-temperature price estimate.
- The 11 retained-hit and square modules from `HitProduct` to
  `SquarePrice` built on Lean 4.19.0 and the pinned dependencies.
  Three type, definition and transitive axiom audits covered 68
  public theorems and 28 public definitions or structures. All runs
  exited 0 with only the standard axioms. These modules treat the
  ordinary full-lattice squares, with transfer to the actual six
  terms in the flow through `Thermal.Physical.six_price`.
- The nine local-path modules from `PalmMissShift` through
  `PalmLocalInverse` built with Lean 4.19.0 and pinned mathlib. Two
  dedicated audits of 55 public theorems and 19 definitions or
  structures inspected types, definitions and transitive axioms.
  Only the standard foundations occurred. `Cylinder.invlocal` uses
  actual independent full-lattice terminal draws and ordinary spin
  bubbles, with no analytically assumed rate or tail bound.
* Pinned Lake builds of 11 modules from `PalmTransformRate` to `PalmGamma` exited 0. The local full-type and transitive-axiom checks covered 59 public theorems and 10 definitions, exit 0. All reported only `propext`, `Classical.choice`, `Quot.sound`. `lake build Mathlib.Probability.Distributions.Gamma Mathlib.MeasureTheory.Measure.ProbabilityMeasure Mathlib.Topology.ContinuousMap.Weierstrass` built missing objects from the pinned local dependencies, exit 0.
* Pinned Lake builds through `PalmRate`, `PalmObserved` and `PalmDetections` exited 0. The local full-type and transitive-axiom audits for the 11 new modules exited 0. All 63 public theorems and 15 definitions reported only `propext`, `Classical.choice` and `Quot.sound`. These counts cover the cutoff, weighted limit and detector work described above.
* Pinned Lake builds of the fourteen sliding and gradient modules through `Ising4D.formal.SlidingGradient` exited 0, as did four local full-type and transitive-axiom audits. All 93 public theorems and 17 definitions used only `propext`, `Classical.choice` and `Quot.sound` or subsets. Four definitions reported no axioms. A temporary integrated manuscript with `notes/sliding-rp.tex` after `lemmas.tex` compiled with `latexmk -pdf -interaction=nonstopmode -halt-on-error`, exit 0, 135 pages, with the previously missing external references resolved in context.
* The pinned Lake builds of the five modules through `PalmGrid`, two through `PalmPower`, five through `PalmArmGap` and two through `PalmSpin` all exited 0. The first `PalmPower` type audit started before its object file had finished building and exited 1. After the build four full type, definition and transitive axiom audits exited 0. All 88 public theorems and 27 definitions reported exactly `propext`, `Classical.choice`, `Quot.sound`. A stand-alone typesetting check of `notes/sliding-rp.tex` with the manuscript preamble exited 0. The external labels `eq:mms`, `eq:slide` and citation `adc` lie outside that stand-alone source.
* Pinned Lake builds through `Ising4D.formal.PalmIteration`, `PalmMoment`, `PalmReciprocal`, and `PalmInfinity` exited 0. The three separate type, definition and transitive axiom audits covering these modules, `PalmTail` and `PalmFull` exited 0. All 52 public theorems and 14 definitions reported exactly `propext`, `Classical.choice`, `Quot.sound`.
* `lake build Ising4D.formal.PalmMesh` and `lake build Ising4D.formal.PalmAnnulus` exited 0, including the [calculus](../formal/PalmCalculus.lean), [evolution](../formal/PalmEvolution.lean), [reference curve](../formal/PalmCurve.lean) and [stability](../formal/PalmStability.lean) modules. An initial local audit script matched a line of prose beginning with “theorem” in the header comment and exited 1. Restricting that local extractor to declarations within a namespace corrected it. The two full type, definition and axiom runs exited 0 with 57 public theorems and 15 definitions. All but `radius_bracket` reported exactly `propext`, `Classical.choice`, `Quot.sound`. That lemma reported none.
* `lake build Ising4D.formal.PalmErrors` exited 0. A separate audit for its 10 public theorems and 4 definitions exited 0. All reported only `propext`, `Classical.choice`, `Quot.sound`.
* `lake build Ising4D.formal.PalmDetector` and `lake build Ising4D.formal.PalmGlobal` exited 0. A local declaration audit of [PalmCylinder](../formal/PalmCylinder.lean), [PalmWeights](../formal/PalmWeights.lean), [PalmSplit](../formal/PalmSplit.lean), [PalmArms](../formal/PalmArms.lean), [PalmDetector](../formal/PalmDetector.lean) and [PalmGlobal](../formal/PalmGlobal.lean) covered 68 public theorems and 29 definitions, structures and abbreviations. The two Lean audit runs exited 0. There were 93 declarations with exactly `propext`, `Classical.choice`, `Quot.sound`, two with proper nonempty subsets and two with no axioms.
* `lake build Ising4D.formal.PalmStep` passed on the same toolchain, including [PalmStrip](../formal/PalmStrip.lean) and [PalmEstimate](../formal/PalmEstimate.lean). A local audit of 60 public theorems and 12 public definitions and abbreviations exited 0. All 72 reported exactly `propext`, `Classical.choice`, `Quot.sound`. The explicit `CountTV` and mesh premises of the last result are mathematical hypotheses.
* `lake build Ising4D.formal.PalmTransport` passed on the pinned toolchain, including [ThreeVisit](../formal/ThreeVisit.lean), [Palm](../formal/Palm.lean), [PalmLattice](../formal/PalmLattice.lean), [ClusterInclusion](../formal/ClusterInclusion.lean), [PalmVolume](../formal/PalmVolume.lean) and [PalmLimit](../formal/PalmLimit.lean). A separate local Lean run printing theorem types, definitions and transitive axioms covered 124 public theorems and 32 public definitions and abbreviations. It exited 0. Of these declarations 148 reported only `propext`, `Classical.choice`, `Quot.sound` and the rest used proper subsets. The repository-wide audit is the durable reproduction command.
* On Lean 4.19.0, `lake build Ising4D.formal.ThreeVisit Ising4D.formal.Palm` exited 0. Running the local `lean .build/palm/verify.lean` at the initial module versions checked the types and transitive axioms of all 51 public definitions and theorems, exit 0. Forty-seven used only `propext`, `Classical.choice`, `Quot.sound`, and four used proper subsets. The public theorems transitively cover private lemmas. A temporary manuscript including [the direct proof](../proofs/three-visit.tex) immediately after `lemmas.tex` compiled with `latexmk -pdf -interaction=nonstopmode -halt-on-error`, exit 0, 126 pages. These are kernel and typesetting checks on the indicated statements.
* The algebra was checked again with `python3 -B Ising4D/checks/mergers.py`, Python 3.12.14, exit 0. The program uses rational coefficients through $k=64$ and explicit merges through $k=6$. The all-order identity and the geometric estimate on omitted mass are separate analytical steps above.
* I checked the accessible text of [Aizenman–Duminil-Copin v4](https://arxiv.org/abs/1912.07973v4) at (3.13)–(3.14), Lemma 6.3, Theorem 6.4 and Proposition A.3. The independent-supplement intersection upper bound, the visit identity and two-visit upper bound match the stated uses. Theorem 6.4 supplies unspecified positive exponents and a prescribed power separation, and it concerns events and changes of endpoints. It does not by itself supply the inverse-square log error used in (2) or the joint tested comparison across arbitrary power gaps. Section 2 of this note derives the required estimate for $\log(N/n)\ge c_0\log N$. The manuscript derives its sliding estimate on its own range, so there is no implicit identification of $L_*$ with that paper's $\xi$.
* A temporary manuscript with [the additional corollary](../proofs/moments.tex) appended immediately after `proofs/palm` compiled with `latexmk -pdf -halt-on-error -interaction=nonstopmode`, exit 0, 118 pages at the initial revision. A temporary build with [the second-moment proof](minimal-inverse.tex), [the additional corollary](../proofs/moments.tex) and [the two-mark proof](visit-comparison.tex) compiled with the same flags, exit 0, 130 pages with concurrent source changes. After the Laplace and inverse proofs were added, a separate temporary build with the inverse-tail and visit-comparison notes appended after them compiled with the same flags, exit 0, 127 pages. At this stage the alternative minimal-inverse proof intentionally shares labels with the new main proof and must be kept separate. These tests verify typesetting only. The prescribed TeX check at the final research revision governs the integrated manuscript.
* I found no counterexample to the original `prop:annular`, `thm:intersections` or `lem:invlocal` under their stated hypotheses. The actual lattice proof of the first two now uses the formal spin and equal-graph geometric inputs above. The local restriction and terminal replacement in the third need additional comparisons. The applications retaining earlier survival also require joint unnormalized domain comparisons. A defect in those comparisons would impair the price and flow calculations even if the common-root law remains valid. The two deletion and conditioning counterexamples apply to stronger variants. No quantitative density or Kolmogorov bound, sharp critical visit correction, equality of $g$ with the supplemented hit mass or susceptibility exponent is asserted here.
