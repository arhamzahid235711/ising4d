# Endpoint cancellation and the coefficient of the ordered loss

Internal mathematical audit against [the reviewed TeX](https://github.com/arhamzahid235711/ising4d/commit/b8b55c95ad7e79ece81d817a4c24822a3e17a7c7). The proofs cover [the endpoint comparison](../proofs/endpoint.tex) through `eq:TVwave`, [the rates calculation](../proofs/rates.tex) and the matching interfaces in [the flow calculation](../proofs/flow.tex). The [spatial and flow audit](audit-spatial-flow.md) treats the moment and differential steps. The two new supporting arguments are [a calculation in bubble time](pre-spatial.tex) and [an independent calculation of the spatial bubble coefficient](spectral-bubble.tex).

## Findings and hypotheses

**Scope.** Sections 1–7 reconstruct the second-order estimate and the coefficient three using the earlier comparisons as stated, with the root qualifications below. The geometry of the exposed currents, the joint total variation estimate on reduced domains, the negative moment of a local intersection and the unnormalised cost of changing the graph are substantive inputs. Sections 8–18 give a separate Lean route. Its final statements include the actual two-temperature lower comparison and the coefficient three for a specified observation window. They do not assert the original blanket endpoint total-variation estimate for arbitrary roots. See section 18 for the exact scope and [price-grid-interface.md](price-grid-interface.md) for the cutoffs.

Use the original zero-field, unit nearest-neighbour law in four dimensions, at fixed $\beta=\beta_c-t\in[\beta_c/2,\beta_c)$, in the free infinite-volume limit. Write $T=\log(1/t)$, $|x|=\|x\|_\infty$, $\langle x\rangle=1+|x|$, $G(x)=G_\beta(x)$, $\chi=\sum_x G(x)$, $B_r=\sum_{|x|\le r}G(x)^2$, $B=B_\infty$. All sites and radii have the manuscript's lattice conventions. A star weights the realised terminal by $1/\chi$, even on a reduced graph. A designated deleted endpoint has mass zero, including a repeated one. Use finite boxes first for the exact identities. Positive endpoint sums can be truncated and then exhausted. In particular the mass containing a fixed marked visit with two otherwise free endpoints is summable by the one-visit identity. All subsequent integrals of differences below are dominated by explicitly finite positive integrals.

Set
$$
 H=j^{1/100},\quad r_i=e^{j+iH},\quad r=r_0,\quad
 \eta=H/T,\quad \theta=(B-B_r)/B+\eta,\quad
 L_0=B\theta,\quad b_j=B_r^\circ,\quad p_j=w(j)(B-b_j).
$$
For a large real $j$, use the window $j+300H\le T/2\le2j$. The full-window proofs can allow the specified $O(H)$ change to the upper endpoint for $j'=j-70H$. To avoid even this convention, all steps in the new bubble-time argument take $T/2\le7j/4$, so $j'$ remains inside the original window. For the endpoint covariance take $T/2=j+400H$. Constants in estimates are independent of $j,t$ and the specified roots, apart from fixed parameters of the admitted comparisons. Denote by $\mathcal E$ an error bounded in magnitude by $C_A j^{-A}$ for every fixed $A>0$, with the choice of a finite number of intermediate thresholds allowed to depend on $A$.

| Claim at the reviewed revision | Result of this check | Required estimates and use |
|---|---|---|
| `eq:commonshift`, `eq:Pratez` | Exact identities from the deletion expansion and a same-graph switch. | $W^{ax}$ must include the independent sourceless current. The two terminal factors have a common origin. |
| `eq:plusend`, `eq:TVend` | Upper positive part $\mathcal E$, full variation $O(\theta^2)$ by controlling the mass deficit separately. | The upper uses four deterministic legs with possible coincidences. The lower uses only two separated deterministic legs and two stars. Both require the original normalisers. |
| `lem:detect`, `eq:outerno` | The excursion argument works with the labels defined below, including multiple paths of a single colour. | Both currents use a common reduced graph in the relevant annulus. The only local path comparison with two distinct roots is on the individual colours. |
| `eq:covtrans`, `eq:TVwave` | Uniform in all $\lvert f\rvert\le1$ of the endpoint **difference**, with bound $Cq\eta^2$ for the covariance in the adjacent-root law. | Two applications of the exterior test, the narrow probability comparison and the separated-root law. This is not a bound for arbitrary tests of the two endpoints. |
| `eq:Prate`, `eq:halfpriceupper` | The scalar encounter is $p_j+O(\theta^2+\eta)$ and each ordered part is at most $p_j+O(\eta)$. | No inversion of the deletion order. Only a deterministic radial sum is halved. The law must retain the mark at the old origin when rerooted. |
| `eq:twoloss`, `eq:lossconn` | Bounds hold with $\theta$ in place of $\tau$ under the mark estimates. Take $\gamma=\kappa/[2(1+\kappa)]$. | Require $\lvert a\rvert\in[r_{30},r_{80}]$. When $b$ is used also impose this on $\lvert b\rvert,\lvert a-b\rvert$. Independent copies from $a$ in the square use the same root $a$. |
| `eq:meanhalf`, `eq:threeprice` | The two arm deficits and the encounter each contribute one copy of $p_j$, up to $O(\theta^{1+\gamma}+\eta)$. | Both ordered upper bounds, a matching exact total, and a separate bound on a hit during connection. The individual $J$ need not be monotone under deletion. |
| New `prop:prespatial` | The bubble-time result and the two-sided estimates $(\log T)^{1/3}\lesssim t\chi\lesssim T^{1/3}$ follow from the listed current and comparison inputs without any spatial asymptotic. | The scale mesh is capped to keep each temperature in its window. The relative upper and lower bounds by constant multiples of $T^{1/3}$ would also require a lower estimate of order $T$ for $B$. |
| New `prop:spectralbubble` | The endpoint variation and moment estimates imply $\frac{dB}{d\log\chi}=b_*+O(T^{-0.49}\sqrt{\log T})$ and hence a bubble equivalent with the same relative error. | This separate implication avoids pointwise critical inversion. It still requires the spatial moment information and the joint endpoint estimate specified there. |

The pre-spatial bounds imply the displayed ones of the original rates section because $\theta\lesssim\tau=(B-B_r+H)/B$ and $\eta\lesssim H/B$ by $B\lesssim T$. No sharp equivalence between the actual visit sum and the spin bubble is used. For the earlier inputs see the [geometry](audit-geometry.md), [Palm](audit-palm.md) and [survival](audit-survival.md) audits.

## 1. A finite identity, followed by a one-sided comparison

For a fixed full graph and terminal labels $a,x,b,y$, a hit $z\in C_a$ of the supplemented $ax$ component gives, for any bounded test $F$ of the sum,
$$
 \sum_{P\ni z}W^{ax}(P) F(P)
   =\mathcal W^{za,zx}[F(C_z)].
$$
Indeed choose an uncoloured labelled path from $x$ to $z$, empty when $x=z$, and toggle once for the whole class of colourings with that total. Its inverse is the identical path on the identical total. On the right the sum automatically connects $a,z,x$. This includes $a=x$, with $a$ still designated. Products of factorial weights become uniform weights per labelled colouring after the common edge totals are fixed. This identity changes no tests of the sum.

The ordered charge $C(P,z;b,y)$ is a difference of two correlations after the earlier deletions. By Griffiths and the hit bound it lies between zero and $G(b,z)G(z,y)$. The total interaction is obtained by using this as $F$ and summing in $z$. Put $h^{c,z}(u)=\mathbf1_{\{u=c\}}/G(z,c)$ on the full lattice and $\pi(v)=G(v)/\chi$. Then the measure of endpoints $(x,y)$ and a connection under the weighted law rooted at $a,b$ equals
$$
 \sum_z G(a,z)G(b,z)\pi(x-z)\pi(y-z)\,
 \mathbb E^{za,zx} C(P,z;h^{b,z},h^{y,z}).                         \tag{1}
$$
Each expectation lies in $[0,1]$. This is a nonnegative decomposition of the interaction, with $P$ the component of $z$ in the re-coloured sum. It is unnecessary to assign the original connection a distinguished physical first contact. If $b=y$ the isolated-site contribution can be nonzero only at $z=b=y$. Formula (1) includes that term before any truncation.

Let $\rho_0$ be the law of $Z-Z'$ for independent $Z,Z'\sim\pi$, and $h_{ab}=w(j)\sum_zG(a,z)G(b,z)$, with $r_{30}\le |a-b|\le r_{80}$. Write $\mathcal N_{ab}$ for the pushforward of (1) by $x-y$. When the expectation in (1) is replaced by a common scalar, the pushforward of the remaining endpoint pair is precisely $\rho_0$ for **every** $z$. For a function of the actual pair $(x,y)$ the result would instead depend on $z$. This point is the source of the cancellation.

### Discarded weights in (1)

Take $R_f=t^{-1/2}T^{100}$. Require all four legs $c-z$, for $c=a,b,x,y$, to have length in $[r_{20},R_f]$ and $G(c-z)\ge j^{-M}\langle c-z\rangle^{-2}$. For any target exponent $A$, choose $M>A+210$ before invoking the deterministic-terminal comparisons. On the remaining interval $\log(2+|c-z|)\asymp j$, so these terminals satisfy the prescribed logarithmic lower bound with constants depending only on the fixed $M$. Pairwise separation among the four endpoints is unnecessary for this upper bound.

* For $a,b$, each short ball has weight at most $C r_{20}^2/r_{30}^2$ by $S_{r_{20}}\lesssim r_{20}^2$ and the other leg's distance. A leg below threshold in the finite range has squared sum $O(j^{-2M}T)$. Cauchy–Schwarz against the other leg costs at most $Cj^{-M}T$.
* For $x,y$, the short-ball cost per terminal is $C r_{20}^2/\chi$. For a leg below threshold the mass is at most $Cj^{-M}R_f^2/\chi\lesssim Cj^{-M}T^{200}$. Multiply these costs by $\sum_zG(a,z)G(b,z)\le B\lesssim T$. This accounts for the exponent in the choice of $M$.
* Outside $R_f$, the sharp decay estimate and $L_*\le Ct^{-1/2}T$ give $R_f/L_*\gtrsim T^{99}$. Indeed the sum of $G$ past $R_f$ is at most $C L_*^2\exp(-c R_f/L_*)$ and the square sum is at most $C\exp(-cR_f/L_*)$, absorbing a fixed polynomial in $R_f/L_*$. Use the first bound with $1/\chi$ for the two weighted legs and the second with Cauchy–Schwarz for $a,b$.

These estimates are for the original positive weights. There is no sum of a uniform error over an exponentially large number of unweighted sites.

### Upper comparison and scalar deficit

On the retained set the expected charge in (1) is at most $w(j)+\mathcal E$. For fixed $P$ integrate the disconnection mass after turning on the incident bonds, discarding any deleted directions. Both deterministic contact terminals are away from the isolated vertex. Relax to disconnection in $\Lambda_{r_{-4}}$ about $z$, restore the earlier holes outside radius $r$ by the one-sided partition comparison and replace each contact arm by a star on the inner restriction. This gives $U_j(P-z)+\mathcal E$ pointwise. Only now localise $P$ and replace the two remaining terminal laws by stars. The mean is $w_j(t)+\mathcal E=w(j)+\mathcal E$. Details of the gaps are recorded in §4 below.

Integrating (1) against any test $0\le f(x-y)\le1$, and enlarging the comparison sum to all sites by nonnegativity, proves
$$
 (\mathcal N_{ab}-h_{ab}\rho_0)_+(\mathbb Z^4)\le\mathcal E .
$$
At this stage a deficit of order $\theta$ is still possible. To control it sum in $x,y$ first in the exact identity. The expected charge is then $\mathbb E^{za,z*} C(P,z;h^{b,z},h^*)$. Retain all good $z$ for the two legs from $a,b$ only. No exclusion based on proximity between the random terminals is needed. The two deterministic terminals are now separated by at least $r_{30}$. Both are outside $r_{20}$ from the new origin and the finite cutoffs of the marked ranges are at most $r$.

Apply the lower comparison through the mean inner charge, the extension of disconnection to infinity and the addition of all remaining earlier holes. The inner mean is $w(j)+\mathcal E$. The multiplicative prefactor for the two price bounds is $Cw_{j'}(t)/B\le C/B^2$. For a mark at $v=z+d$ put $A_z=G(a,z)$, $D_z=G(b,z)$ and $g_d=G(d)$. The four visit weights centred at $z$ are $g_d A_v/A_z,\ g_d,\ g_dD_v/D_z,\ g_d$. After multiplication by $A_zD_z$ the products in the price expression have only the following possible forms up to fixed multiplicities.
$$
 g_d^2 A_zD_z,\qquad g_d^2 A_zD_v,\qquad
 g_d^2 A_vD_z,\qquad g_d^2 A_vD_v.                               \tag{2}
$$
In particular no uncancelled factor $1/A_z$ or $1/D_z$ remains. With $d$ fixed, the term with both arguments equal to $v$ costs at most $C L_0$ in the $z$ sum after enlarging to all $z$. The poles retain separation $|a-b|$. Whenever one argument remains $z$, use its retained distance $\ge r_{20}$ and
$$
 \sup_u\sum_{|w|\ge r_{20}}G(w)G(w-u)\lesssim L_0 .
$$
This covers even $d=b-a$ in the second term when the two effective poles coincide. Dropping the retained cutoff first would permit a cost $B$. To verify the displayed bound, the part $|w-u|\le r_{20}$ costs at most $\sup_{|w|\ge r_{20}}G(w)\,S_{r_{20}}\lesssim B/T$ by the sliding shell bound. On the rest use Cauchy–Schwarz with both squared tails bounded by $CL_0$. Outer summation over $|d|>r_{-8}$ costs another $O(L_0)$ for $g_d^2$. Thus the deficit in total mass is at most $C L_0^2/B^2+\mathcal E=C\theta^2+\mathcal E$.

For any finite signed measure $\zeta$, $\|\zeta\|=2\zeta_+(1)-\zeta(1)$. Apply this with $\zeta=\mathcal N_{ab}-h_{ab}\rho_0$. It proves the full variation estimate without a pointwise lower bound in the endpoint labels, without dividing by $w(j)$, and without estimating the deficit by $O(\theta)$.

## 2. Detecting the external event

Use $a=-b=\lfloor r_{50}\rfloor e_2$, $m=r_{80}$, $l=r_{85}$, $M=r_{90}$, $R=r_{95}$. The roots for detection can be any two sites of $\Lambda_{m/2}$. Each current has a weighted endpoint with full weight $1/\chi$. The graph may have arbitrary fixed reductions of the couplings in $[0,\beta]$. The proof below uses a common graph for both currents, which is the case at every use here. The neutral crossing estimate needs equality on the tested annulus if two different graphs are contemplated.

Let $A_u$ denote disconnection of the roots in the sum inside $\Lambda_u$. The exterior event $O$ asks for a single-colour arm from radius $m$ to $l$ in each colour, joined by a sum path entirely at radii at least $m$. All paths witnessing an event can be taken finite. Three simultaneous good events suffice.

1. Both endpoints are outside $\Lambda_{4R}$. The cost is $O(R^2/\chi)$ in full normalisation, also for a fixed reduced graph by Griffiths.
2. Every vertex in $\Lambda_M$ of either individual source component is joined to its own root by that colour inside $\Lambda_R$. Apply the single-current detour estimate at $M,R$, with no claim about detours in a sum with distinct roots.
3. Every local component of the sum in $l\le |v|\le M$ spanning $2l$ to $\lfloor M/2\rfloor$ meets an individual source component. Its failure costs at most the mean number of neutral crossings. Separately exclude any single-colour crossing from $m$ to $l$ off its own source component. Expose that single source component, add a sourceless copy in the complement, and apply the same neutral bound with radii $m,l$. Integrate over the exposed component with its original mass. No estimate needs the conditional probability of a rare event.

For item 3 the errors are bounded by $C (\log(2+R))^{16}[(l/M)^2+(m/l)^2]$. For item 2 use $C(\log(2+R))^{16}(M/R)^{1/2}$. All these errors are $\mathcal E$. These are simultaneous statements about all paths. There is no multiplier equal to the number of boundary vertices.

On the good event $O$ implies global connection, since both arms belong to their own single source components. Conversely suppose $A_R\setminus A_\infty$. Any sum path in the annulus $[m,R]$ connecting its boundaries contains a subpath in $[l,M]$ spanning $2l$ to $\lfloor M/2\rfloor$. Its restricted component in $[l,M]$ connects that subpath to a vertex of a single source component. By item 2 there is a single-colour path from this contact to its root inside $\Lambda_R$. Stopping the latter at its first hit of radius $m$ gives a single-colour arm in $[m,R]$ reaching at least $l$. It also shows that the original annular segment is connected to the corresponding root within $\Lambda_R$. The root is unique on $A_R$.

Split a global connecting path at its visits to $\Lambda_{m-1}$ and retain the excursions reaching $R$. Each has an initial and a final root label read on its two end segments up to the first hit of $R$ in the respective direction. The initial label of the first excursion is the initial root of the path. The final label of the last is the other root. Consecutive final and initial labels match because the intervening piece stays inside $\Lambda_R$ and the two roots are disconnected there. Thus an excursion with different labels at its ends exists, and it joins the two arms in the required exterior. This proves the mass bound for
$$
 (A_\infty\cap O)\ \cup\ ((A_R\setminus A_\infty)\setminus O).
$$

A second comparison controls the unbounded extent of $O$. Use $m'=r_{110}$, $l'=r_{115}$, $M'=r_{120}$, $R'=r_{125}$. Let $O'$ be the version of $O$ with all paths inside $\Lambda_{R'}$, and $O''$ the exterior event with boundaries $m',l'$. On $(O')^c$ assign labels to components in the restricted sum on $[m,R']$ containing single-colour arms from $m$ to $l$. No component has both labels. A segment spanning $m'$ to $R'$ within that annulus meets a primed middle crossing and hence is connected there to a single-colour path to its root. Following that path down to radius $m$ gives a label for the segment. Stopping it sooner at $m'$ gives an arm from $m'$ to $l'$ attached to the segment within the exterior of $\Lambda_{m'-1}$. The good events for the primed cutoffs have the same negligible cost.

On $O\setminus O'$ join the initial portions of the two witnessing arms up to their first hits of $l$ by a path in radii at least $m$. Such a path exists by extending the original connector along the arms if necessary. It must leave $\Lambda_{R'}$. Decompose it into excursions away from $\Lambda_{m'-1}$ reaching $R'$. The same initial/final label argument applies, now using uniqueness of labels on $(O')^c$ in $[m,R']$. The excursion changing labels and its attached primed arms witness $O''$. This proves
$$
 \mathcal W((O\setminus O')\setminus O'')=\mathcal E .
$$
The uniqueness assertions are different in the two arguments. The second one does not require $A_{R'}$ and neither assumes that an individual colour has a unique crossing.

## 3. Transferring a covariance between the two laws

Use $T/2=j+400H$, so $\theta\lesssim\eta$. Law 1 has roots $0,e$ in the full graph, and law 2 has $a,b$ as above. Each law has two independent weighted currents before imposing any event. Put $s=r_{-4}$, $E_1=A_s$, $E_2$ the full space, $D_i=E_i\setminus A_R$, $p_i=\mathbb P_i(E_i)$. Then $p_1=q(1+O(\eta))$, $p_2=1$ and $\mathbb P_i(D_i)\lesssim p_i\eta$. For law 1 this follows from the relative narrow estimate for $q_s-q$. For law 2 use $\mathbb P_2(D_2)\le\mathcal N_{ab}(1)\lesssim\theta$ from §1. Also $\mathbb P_i(O'')\lesssim\eta$. First move the exterior roots to $a,b$ if needed, then use that $O''$ requires a connection in law 2 up to the preceding exceptions.

For arbitrary $|f|\le1$ put $F=f(X-Y)$. This is an exterior test up to a negligible error. In each colour, outside any cutoff $N$ with root in $\Lambda_N$, read the unique odd site of radius greater than $N+2$ from the counts with both endpoints outside $\Lambda_N$. Use a fixed default if the site is absent or ambiguous. Failure requires a terminal inside $\Lambda_{N+2}$, with probability bounded by $C(N+3)^2/\chi$. In particular at the later cutoff $r_{150}$ use $C(r_{150}+3)^2/\chi$, still negligible, even though this radius is larger than $R'$. The two endpoints can coincide without causing any ambiguity because the colours are read separately.

By the first detection estimate, with negligible $L^1$ error,
$$
 \mathbf1_{A_\infty}
  =\mathbf1_{E_i}\mathbf1_{O^c}
      -\mathbf1_{D_i}\mathbf1_{O^c}.
$$
In the second summand only, replace $O$ by $O'$. The expected absolute change is bounded by
$$
 \mathbb P_i(D_i\cap O'')+\mathcal E
 \le\mathbb P_i(D_i)\mathbb P_i(O'')+\mathcal E
 \lesssim p_i\eta^2.
$$
The product bound is a separation of a local test from an exterior test with a positive logarithmic gap. The modified second summand depends only on $\Lambda_{R'}$, so its covariance with $F$ is negligible. In the first summand in law 1 separate the local $E_1$ from the **joint exterior test** of $O$ and $F$, once with and once without $F$. In law 2 $E_2$ is constant. In both laws this gives
$$
 \operatorname{Cov}_i(F,\mathbf1_{A_\infty})
      =-p_i\operatorname{Cov}_i(F,\mathbf1_O)+O(p_i\eta^2).
                                                                    \tag{3}
$$
The factor two from converting an $L^1$ error to a bounded covariance error is harmless. The earliest survival factor $p_1$ is retained in both terms. The uniform negligible errors are absorbed since $p_1\ge q\gtrsim1/B\gtrsim1/T$.

By movement of both roots in the exterior, the covariances of $F$ with $\mathbf1_O$ in the two laws differ negligibly. The unrestricted law of $X-Y$ in law 2 is also within $\mathcal E$ of $\rho_0$, by moving both roots to zero in the endpoint test only. In law 2 the negative of the left side of (3) is
$$
 \mathcal N_{ab}(f)-\mathcal N_{ab}(1)\mathbb E_2 F .
$$
The bound of §1 is $O(\theta^2)$ for its absolute value, since the same $h_{ab}$ occurs in the scalar and tested masses. Apply (3) first with $p_2=1$ and then with $p_1\asymp q$. Taking the supremum over $f$ gives
$$
 \big\|\mathbb Q(X-Y\in\cdot,A_\infty)
       -q\,\mathbb Q(X-Y\in\cdot)\big\|\lesssim q\eta^2 .
$$
No conditioning on $A_\infty$ was used in obtaining the estimate. The argument covers any signed coordinate direction $e$ by symmetry. For the positive-part upper bound with an unbounded moment weight, first truncate using exponential tails and the rough moment scale. For the full $O(q\eta^2)$ variation estimate this argument alone loses too much. After uniform sixteenth moments of $(X-Y)/\sqrt{m_2}$ have been established, Hölder bounds the quadratic comparison by $C(q\eta^2)^{7/8}$, which divided by $q$ is $O(T^{1/8-7(0.99)/4})=O(T^{-1.6075})$. Thus the weaker $O(T^{-3/2})$ is valid at that stage.

## 4. Use-site ledger for the endpoint calculation

For all annular applications here the fixed exponent in the gap theorem is $1/100$, and one may take any sufficiently small fixed gap coefficient. All logarithms of outer radii used there are comparable to $j$. Every gap of at least $cH$ thus gives $C\exp(-c'j^{1/400})=\mathcal E$. A radius adjusted by a bounded number of lattice steps or a fixed factor preserves the gap. All the outer radii for mixing are below $\rho_2=t^{-1/2}T^{-4}$ because $T/2\ge j+300H$. The remote deterministic terminals themselves may exceed $\rho_2$ with the fixed lower threshold described above.

| Invocation | Supports and logarithmic gap | Law and normaliser | Bound and multiplier |
|---|---|---|---|
| Upper charge in (1) | Test disconnection up to $r_{-4}$, restore holes beyond $r$ using radii $r_{-4},r/2$ with gap $\ge3H$, then mix with $n=2r,N=r_6$ with gap $\ge5H$. | At fixed $P,u,e$, contact graph $D_u$ in coordinates centred at $z$. Two deterministic contact weights divided by $G(z,b),G(z,y)$ separately. Interior includes all surviving reductions, outer factor full. | Test at most one, two arms, integrated total parameter at most $16\beta_c$. Error multiplies a total mass at most $B$. |
| Mean of the local functional in (1) | Paths up to $r$ using radius $r_2$, then $n=r_2,N=r_6$ with gap $4H$. | Full independent arms $za,zx$, normals $G(z,a),G(z,x)$, each changed to a star at $z$. Detour lemma uses the gradient ratio on $\Lambda_{2r_2}$ and terminals beyond $r_{20}$. | Test $U_j$ bounded by $16\beta_c$. The two errors multiply at most $B$. Use the finite critical transfer for the mean. |
| Lower scalar mass | Same gaps as the previous two rows, then price (i) with $l_1=r_{-8},s_1=r_{-4}$ and upper cutoffs infinite. Price (ii) adds the holes beyond $r$. | First pair from $z$ to $a,*$, contact weights to $b,*$, normalisers $G(z,a),G(z,b),\chi,\chi$. The graph initially deletes only the earlier sites up to $r$. | The price factor is $C/B^2$, times the two sums of order $L_0$ in (2). The separate additive error multiplies at most $B$. |
| Exterior detection and the bounded version | $m,l,M,R$ at offsets $80,85,90,95$ or $110,115,120,125$. Successive gaps $5H$. | Common allowed graph with two independent weighted arms. The one-colour comparisons use a sourceless copy after the source component is exposed. | Simultaneous path failures cost $\mathcal E$, with no sum over paths. These bounds can be integrated over an independently specified random graph. |
| Root motion for $O$, $O''$ and the joint endpoint test | $n=r_{55}$, $N=r_{75}$ or $r_{105}$, gaps $20H$ or $50H$. All root locations lie inside the smaller box. | Full graph, two independent stars, no separate recentering of the endpoints. Compare each law through two roots at zero. | Tests of absolute value at most one. Include $F$, $\mathbf1_O$ and $F\mathbf1_O$ separately, a fixed number of terms. |
| Product bound on $D_i\cap O''$ | $n=R=r_{95}, N=r_{105}$, gap $10H$. | Full graph with stars in each law. | Indicators bounded by one. The product of the two marginals is $O(p_i\eta^2)$. |
| Covariance of $F$ with $D_i\cap(O')^c$ | $n=R'=r_{125},N=r_{150}$, gap $25H$. | Same full graph and terminal law. The local test can use overlapping information about $D_i$ and $O'$. | Test at most one, endpoint recognition cost $O(r_{150}^2/\chi)$. No product decomposition within the local test. |
| First term of (3) | $n=s=r_{-4},N=r_{75}$, gap $79H$, only in law 1. | Full graph with roots $0,e$ and stars. The two tests $F,\mathbf1_O$ are kept jointly in the exterior. Law 2 needs no estimate at this $n$. | Bounded tests. The resulting factor is $p_1$ before the final passage from law 2. |

No real tilt enters the leading comparison. An exterior comparison for a real tilt would have to verify the finite tilted normaliser and its root-dependent centring separately.

## 5. The three losses, kept in the same order

The [bubble-time proof](pre-spatial.tex) is a detailed derivation with weaker spatial inputs than those used in the original rates section. Here are the finite identities, the major failure modes and the mark estimates in the original variables. All charges use the same lexicographic order.

### Two upper bounds and one exact total

For $r_{30}\le |a|\le r_{80}$ consider the response $A_P(a,h^*)$ to deletion of $P\sim\mu_0$. For each sign of $z$ the corresponding ordered sum becomes, on translating the mark to zero,
$$
 \sum_{z\ \mathrm{of\ that\ sign}}
 G(a,z)\,\mathbb E_{\mu_0}
   [\mathbf1_{\{-z\in P\}}C(P,0;h^{a-z},h^*)].
$$
Translation invariance applies to the infinite measure $\mu$, with indicators for both marked sites. The factor $\mathbf1_{\{-z\in P\}}$ is essential. Each normalised charge on the retained set of §1 has the pointwise upper bound $U_j(P)+\mathcal E$. Summing the error costs at most $2B\mathcal E$ since $\mu_0(-z\in P)\le2G(z)$. What remains is a mean of $U_j(P)$ times a weighted random visit sum, rather than a sum of errors for individual tests at all sites.

For clarity one can treat all retained $z$ of distance at least $r_{20}$ from $0,a$ in a single step. Localise $U_j$ inside $r_2$ and replace membership of $-z$ by a path to radius $r_{10}$ that stays outside $\Lambda_{r_{10}-1}$. Cap the entire sum at $j^2$ throughout the replacement and the comparison. Its original $k$th moment is at most $C_kB^k$, by the path bound with each weighted leaf costing at most $B$. Thus the tail in mean is at most $C_k j^{2-k}$. For a proof requiring only the second moment one can instead cap at $j^{A+3}$ for target accuracy $j^{-A}$. The two removals cost at most $2C B^2 j^{-A-3}$, and the mixing error multiplied by this fixed cap is still negligible. Thus either argument reaches the required accuracy before the replacement and after restoring the true membership. The cap remains in the changed test. A single false membership would require a neutral crossing off the rooted component, so no sum over tested sites is paid. Mix at $r_2,r_9$ and restore the original marginal. This gives the upper bound
$$
 2w(j)\sum_{z\ \mathrm{retained,\ of\ that\ sign}}G(a,z)G(z)+\mathcal E .
$$
For $|z|<r_{90}$ the remaining distances to $0,a$ lie between $r_{20}$ and $2r_{90}$. Cauchy–Schwarz and the shell estimate give cost $O(B\eta)$ before $w(j)$. For $|z|\ge r_{90}$ the gradient estimate allows replacement of $G(a,z)$ by $G(z)$ with total error $O(r_{80}/r_{90})$. Enlarge the resulting nonnegative sum to all $|z|\ge r_{90}$ of the given sign. This deterministic radial sum splits exactly in half. Hence both ordered parts have upper bound $p_j+O(\eta)$.

Here is an explicit example showing why the ordered integrand itself cannot be halved by symmetry. Take the four-cycle with vertices $p=0,\ r=-e_1,\ l=e_2,\ a=e_2-e_1$ in cyclic order $p,r,a,l,p$. Give every edge coupling $\beta>0$ and put $u=\tanh\beta$. The graph is transitive, so its usual susceptibility $\chi$ is a common row sum. The empty-boundary high-temperature weight is $1+u^4$ after the common factors are removed. The adjacent and opposite correlations are $(u+u^3)/(1+u^4)$ and $2u^2/(1+u^4)$. Thus
$$
 \chi=\frac{(1+u)^2(1+u^2)}{1+u^4}.
$$
Condition $P\sim\mu_p$ on $a\notin P$. The conditioning event and its intersection with $r\in P$ both have positive mass, for example by taking sourceless endpoints at $p$ and suitable even counts. The conditional law is invariant under the reflection interchanging $r,l$ while fixing $p,a$. When $r\in P$, the earlier contribution to $A_P(a,h^*)$ is $(\chi-1-u-u^2)/\chi$ since the remaining graph is the path $a,l,p$. When $l\in P$, its later contribution is $u/\chi$ whether or not $r$ was present, since $p$ has already been deleted. Thus their conditional mean difference, earlier minus later, is
$$
 \mu_p(r\in P\mid a\notin P)\,\frac{u^2(1-u^2)}{1+u^2}>0.
$$
For $u=1/2$ the two nonzero contributions are $61/180$ and $34/180$. This finite calculation rules out a symmetry shortcut. It does not refute the claimed asymptotic matching on the full lattice.

To obtain the matching total, use the exact finite identity
$$
 \sum_{P\ni0}W_D^{xy}(P)G_{D-P}(a,z)
   =\sum_L W_D^{az}(L)G_{D-L}(x,0)G_{D-L}(0,y).
$$
Both sides equal the mass of $x\nleftrightarrow a$ with $0$ in the $x$ component under sources $xy,az$, by exposing the two components in opposite orders. For repeated endpoints a root remains designated. For a deleted endpoint the corresponding term is zero. In finite volume use nonnegative terminal weights $h$ for $x,y$ and $k$ for $z$, held fixed on every graph. Define the marked mass $\mu_0^h(P)=\mathbf1_{\{0\in P\}}\sum_{x,y}h_x h_y W_D^{xy}(P)$, of total mass $u^2$ where $u=G_D(0,h)$. Write $v=G_D(a,k)$. Subtracting the integrated identity from $u^2 v$ yields exactly
$$
 \sum_P\mu_0^h(P) A_P^D(a,k)
 =2u I_D(a,k;0,h)-\sum_L W_D^{ak}(L)A_L^D(0,h)^2 .
$$
This is the equation `eq:finiteordered` in the [bubble-time proof](pre-spatial.tex). With $h=k=1/\chi$ from the full subcritical lattice, $u,v$ tend to one in exhausting free boxes. For the marked sum use $h_xh_yG(x,0)G(0,y)$ to truncate the two endpoints. For the arm use $k_zG(a,z)$. All complementary rows are bounded by one with these weights. At fixed endpoints use the subcritical current tails, and for each fixed cluster use free convergence on its complement. The result is
$$
 \mathbb E_{\mu_0} A_P(a,h^*)=
    2P(0,a)-\sum_L W^{a*}(L) A_L(0,h^*)^2 .                      \tag{4}
$$
The squared term is bounded by an average of squared probabilities of hitting the relevant set with a single supplemented arm, with the roles of the roots reversed. This is the first place where the simultaneous-loss estimate below is needed. The contribution of the marked site zero itself is at most $G(a)=\mathcal E$. Since $P(0,a)=p_j+O(\theta^2+\eta)$ by the scalar comparison, (4) and both ordered upper bounds imply that each ordered part equals $p_j+O(\theta^{1+\gamma}+\eta)$.

In detail let $L_<, L_0^{\rm mark}, L_>$ be the mean costs before, at and after zero. If $P(0,a)\ge p_j-e_I$, the square loss is at most $e_S$, the term at zero at most $e_0$, and $L_<\le p_j+e_<$, $L_>\le p_j+e_>$, then
$$
 L_< \ge p_j-(2e_I+e_S+e_0+e_>),\qquad
 L_> \ge p_j-(2e_I+e_S+e_0+e_<).
$$
Each lower bound uses the opposite upper estimate. Only the lower encounter estimate is needed at this step. In the mean disconnection the uncertainty in the two trimmed losses, their product and the depleted interaction is additive by the triangle inequality.

### Two marked losses

Require $r_{30}\le |a|\le r_{80}$. In the connected-pair argument also require $r_{30}\le |b|,|a-b|\le r_{80}$. These are restrictions on the three roles $0,a,b$. In particular the assertion would be false if $a=0$ were allowed in the first estimate. In that case $f_a(P)=1$ for every $P$ containing the origin, whereas $\theta\to0$ on the narrow sequence. The duplicate arm from $a$ used to square the probability does have the same root as the first arm.

As in the rates section, $P$ has law $\mu_0$ or the supplemented $W^{0*}$, and the independently generated other set $D$ is either $L\sim W^{a*}$ or the union $U$ of the two root components in a sum with law $\mathbb P^{a*,b*}$. Define $I_0=\{a\leftrightarrow b\}$ in this second sum. Work with the underlying currents when restricting a component inside a box. Put on each mark $v\in P\cap D$ the weight of the original joint sample. Restrict marks to $|v|\le R_f$ and distance at least $r$ from each specified root. Denote this integration by $\mathcal M_D$. The corresponding omitted **first moment** is negligible by separation of the roots, the single-visit bound and the exponential tail. For a mark within the small ball about a third root both relevant factors are $O(r_{30}^{-2})$, so even the crude volume $Cr^4$ suffices.

For $m_0=r^{1/100}$ let $Z_v$ be the reciprocal of the number of common sites reached from $v$ by paths of each pair inside $v+\Lambda_{m_0}$. On the marked event the cardinality is between one and $|P\cap D|$. The latter is the count on the entire lattice. Truncating the set of marks in the integral does not change the denominator $|P\cap D|$ used to recover a hit probability.

The following two bounds require quite different inputs.
$$
 \mathcal M_D(1)\lesssim L_0,\qquad
 \mathcal M_D(Z_v^{1+\kappa})\lesssim L_0 B^{-1-\kappa}.          \tag{5}
$$
The crude product $2G(v)(G(a,v)+G(b,v))$ sums to $O(L_0)$ by the tail convolution estimate. Omit the term involving $b$ when $D=L$. For the second bound, switch at $v$ in each supplemented arm. For a sum with two source pairs, apply the tested visit comparison with $F=Z_v^{1+\kappa}$ and the independent other side held fixed. The residual with $(1-r_1)(1-r_2)$ enters with a minus sign. The product of single-colour variation errors, for two roots $c,c'$ possibly both zero, costs at most
$$
 C m_0^8\langle v-c\rangle^{-2}\langle v-c'\rangle^{-2}.
$$
Indeed the mass of a hit in the local box is at most the summed single-visit estimate. On retained marks one distance factor is at most $r^{-2}$ and the other sums with an independent visit weight at cost $O(T)$ by Cauchy–Schwarz. This absorbs all such errors before taking any reciprocal moment. After one replacement the visit weights of the changed side are still bounded by the same $G$ envelopes, so the next comparison works in exactly the same way. A lower-threshold failure is handled on each term separately before replacing a terminal. On the remaining switched pairs, use the full local reciprocal estimate with $s=r^{1/5}$ and $s^{1/20}=m_0$. Here $B_s\asymp B$ by sliding, and $s\le\rho$. This gives (5) without a negative-moment assertion for arbitrary depleted laws.

Hölder in (5) gives $\mathbb E f_a(P)\lesssim L_0/B=\theta$. To square, introduce an independent copy $L'$ of $L$ and put $H'=\{L'\cap P\ne\varnothing\}$. The marked mass of $H'$ for the first arm equals the mean of $\mathbf1_{H'}\sum_{v\in P}^{\rm retained}G(a,v)$ by the one-visit identity. The squared weighted row sum has mean $O(L_0^2)$. Indeed each path through $0,v,w$ can be summed from the leaves using
$$
 \sup_u\sum_{|v-a|\ge r}G(a,v)G(v,u)\lesssim L_0 .
$$
This includes both possible orders of the marks as well as coincident marks. Therefore $\mathcal M_L(\mathbf1_{H'})\lesssim L_0\sqrt\theta$ and
$$
 \mathbb E f_a(P)^2
 \le \mathcal M_L(Z_v\mathbf1_{H'})+\mathcal E
 \lesssim (L_0 B^{-1-\kappa})^{1/(1+\kappa)}
           (L_0\sqrt\theta)^{\kappa/(1+\kappa)}
 =\theta^{1+\kappa/[2(1+\kappa)]}.
$$

### A visit during an encounter

Subtract the exact two disjoint visit masses on $I_0^c$ from the upper bound $G(a,v)+G(b,v)$ on the union visit. The first difference is
$$
 G(a,v)-\sum_K W^{b*}(K)G_{K^c}(a,v)G_{K^c}(v,h^*) .
$$
In the second term the $b$ component has been exposed and the visit to $v$ is required of the other component, on its complement. Expanding the two surviving factors and dropping the subtracted product of losses gives at most
$$
 I(a,v;b,h^*)+G(a,v) I(v,h^*;b,h^*).
$$
Exchange $a,b$ for the other two terms. If $v$ belongs to the exposed component, the complementary visit term vanishes by the deleted-endpoint convention.

For either interaction use the comparison to the probability mass of a hit of independent supplemented components. Mark their intersection at $y$ and divide by its total multiplicity. After switching the two visits, including the upper bound $2G(v)$ on the visit by $P$, the two products to sum are, apart from fixed constants,
$$
 G(v)G(a,y)G(v,y)G(b,y),\qquad G(v)G(a,v)G(v,y)G(b,y).          \tag{6}
$$
For every retained $v$ with $|v|,|v-a|,|v-b|\ge r$ the following estimates suffice.

* The full sums in (6) cost at most $B^2$ by summing $v$ first in the first product and $y$ first in the second, with Cauchy–Schwarz. The tail $|y|>3R_f$ costs $\mathcal E$ since one of the two factors in the relevant inner or outer square sum has exponentially small square norm. On the finite range a bad leg at $y$ costs at most $Cj^{-M}T^2$ by the same two square summations with the inverse-square envelopes. No small denominator is introduced on such a term.
* A short leg $|v-y|<r^{1/4}$ costs $O(r^{-2}r^{1/2})$ in the first inner sum since $|v|\ge r$. For $y$ within $r^{1/4}$ of $a$ or $b$ bound the pair $G(a,y)G(b,y)$ by the same summed cost, using separation of $a,b$. In the second product apply this argument to $v,b$ using $|v-b|\ge r$. The remaining sum costs at most $B$ in each case.
* On all other legs the local reciprocal at $y$ earns $C/B$ by the full-lattice estimate. To bound the sum of the first product use the restricted $v$ convolution of cost $CL_0$ and then the unrestricted convolution with separated poles $a,b$ of cost $CL_0$. For the second sum the unrestricted $y$ convolution has poles $v,b$ separated by at least $r$. Use the tail convolution with cutoff $r/2$ for one leg at a time, then the restricted $v$ convolution. A factor-two change in cutoff costs $O(B/T)$ in the bubble.

This proves $\mathcal M_U(\mathbf1_{I_0})\lesssim L_0^2/B$. Hölder with (5) now bounds $\mathbb P(I_0,U\cap P\ne\varnothing)$ by $C\theta^{1+\kappa/(1+\kappa)}$. The common exponent $\gamma=\kappa/[2(1+\kappa)]$ suffices in both simultaneous-loss estimates.

### The remaining graph and the coefficient

Take $r_{40}\le |a|,|b|,|a-b|\le r_{60}$ and $W=P_{<0}\setminus\Lambda_{r_{70}}$. For fixed $P$ the difference between the responses to all earlier holes and to $W$ is at most a hit mass in **$W^c$** of $P\cap\Lambda_{r_{70}}$ by the supplemented $a*$ arm. The enlarged target includes all sites of $P$ in this box. Divide the marked sum by the number of hits on this whole target. Away from its boundary, the local intersection at a hit indeed lies in that target.

Before using a reciprocal the averaged marked mass is bounded by $2G(v)G(a,v)$. The balls of radius $r_{20}$ about the two poles cost $\mathcal E$. The strip of width $r_{70}^{9/10}$ at the boundary costs $O(r_{70}^{-1/10})$ since its volume is $O(r_{70}^{39/10})$ and each leg there is $O(r_{70}^{-2})$. The remaining sum costs $O(B\eta)$. At a retained mark, switch on the hit in the reduced graph. The deleted set is at distance at least $r_{70}^{9/10}/2$ from the mark, so a local test about $v$ of radius $m_0$ admits the one-sided comparison with the full lattice holding $P$ fixed. After this replacement average over $P$ by the two-pair tested visit comparison of (5). The $C/B$ gain follows by the full local reciprocal estimate. Thus trimming the earlier holes changes the mean response by $O(\eta)$.

This establishes $\mathbb E[1-m_W(a)]=p_j+O(\theta^{1+\gamma}+\eta)$. Each individual deficit is bounded by $f_a(P)$, hence their product has mean $O(\theta^{1+\gamma})$ by Cauchy–Schwarz. Finally $I_{W^c}(a,h^*;b,h^*)\le I(a,h^*;b,h^*)$ by the coefficient comparison. For the other direction count the connected source components in the full graph avoiding $W$. Their internal weights are unchanged when deleting $W$, while the squared complementary partition ratio increases by Griffiths. Averaging the missing mass costs at most the probability of $I_0$ with a hit of the independent $P$ estimated above. Therefore
$$
 \begin{aligned}
 \mathbb E J_{W^c}(a h^*, b h^*)
 &=\mathbb E m_W(a)m_W(b)-\mathbb E I_{W^c}(a,h^*;b,h^*)\\
 &= 1-\underbrace{(p_j+p_j)}_{\text{two deficits}}
       -\underbrace{p_j}_{\text{encounter}}
       +O(\theta^{1+\gamma}+\eta).
 \end{aligned}
$$
The ordered upper estimates do not force the coefficient without (4). Conversely (4) alone would not bound the earlier part. The sign of the response of $J$ to general deletions has played no role.

## 6. Use-site ledger for ordered losses and the two scale changes

The scales and fixed parameters of §4 continue to apply. A nonnegative local test of the marked component means a test on its paths within the prescribed box. Such tests are lifted to the original currents before switching. Each use of the local inverse bound after switching employs the full-lattice law of **four independent currents** from the mark. Uniformity on a fixed reduced graph is needed only for the one-sided comparison preceding that step.

| Invocation | Domains, terminals, cutoffs | Test and resulting multiplier |
|---|---|---|
| Ordered upper estimate at $z$ | Translate by $-z$, use a deterministic contact to $a-z$ with full denominator $G(a,z)$ and a star, arbitrary fixed earlier holes, the same $r_{-4},r,2r,r_6$ as §4. | The original visit indicator is retained. Pointwise error sums against at most $2B$. Localise the resulting $U_j$ at $r_2$. |
| Sum of weighted visits after rerooting | Two original independent stars from zero. Test the exterior of $r_{10}-1$ by paths reaching $r_{10}$, mix with $n=r_2,N=r_9$. | $j^2$ cap, cost $C_k j^{2-k}$ in the original marginal, $O(j^2\mathcal E)$ during the comparisons. This also handles the original main range that used $r_{20}$ instead of $r_{10}$. |
| Local inverse at $v$ or $y$ | Radius $m_0=r^{1/100}$, $s=r^{1/5}$, $s^{1/20}=m_0$. The distance of each fixed terminal is at least $r^{1/4}$. On retained legs $G\ge j^{-M}\langle d\rangle^{-2}$ with $\log(2+d)\asymp j$. Mix at $m_0,s$ if replacing deterministic legs, with capped logarithmic gap $j/10$. | Local test $Z_v^{1+\kappa}\le1$ or $Z_y\le1$. Use only the full-lattice terminal law at this stage, with $B_s\asymp B$. Errors in (5) multiply at most $CB$, and in (6) at most $CB^2$. |
| Changing the graph at the mark of a trimmed earlier deletion | Graph $W^c$ fixed before sampling the new supplemented arm. Restore outside $v+\Lambda_{r_{70}^{9/10}/2}$ for the test on $v+\Lambda_{m_0}$. The two switched arms go to $a$ and a star. | One-sided domination with relative cost $1+\mathcal E$ before averaging over $P$. $G(a,v)$ is the full prefactor. The local reciprocal then gives $C/B$ on a total weight $O(B\eta)$. |
| Shift of exterior test in the flow | Common graph $W^c$ for both weighted currents or full graph if $W$ is empty. Apply detection as in §2 and the upper sandwich at $d=r_{95},l=r_{100},s=r_{110}$ with roots $a,b$ inside $\Lambda_d$. | The strengthened exact sandwich in [adaptive.tex](../proofs/adaptive.tex) uses a third current after fixing the supplement on the edges incident to the local first component. The shifted-root application is in the bubble-time note. No distinct-root detour estimate for the sum is needed. |
| Hit estimate in that same shift | Independent supplemented arms on $W^c$. Marks in $\Lambda_{r_{100}}$, excluding the boundary strip of width $r_{100}^{9/10}$ and the two $r_{20}$ balls. Restore reductions outside $v+\Lambda_{m_0^2/2}$ for the test inside $v+\Lambda_{m_0}$. | If $\lvert v\rvert<r_{20}$ the holes are distant automatically. Otherwise the probability under $\mu_0$ of a hole in the larger test box is at most $C m_0^8 r_{20}^{-2}$ for each retained $v$. The crude weight $G(a,v)G(b,v)$ dominates independently of the domain. On the complement the local reciprocal gives $C/B$ on $O(B\eta)$. |
| Thermal comparison | Full graph, two stars. Price (i) at $l_1=r_{-8},s_1=r_{-4},s_2=r_{95},l_2=r_{100}$. The earlier scale is $d=\exp(j'-4(j')^{1/100})$. | Cost $Cq_d\eta+\mathcal E$ since the squared shell sum is $O(B\eta)$. At a common narrow comparison temperature, $q_d\lesssim q(j)$ by (relative) narrow matching at $j,j'$. Transfer the finite tests at both temperatures, using $q(j)\gtrsim1/B$. |
| Quartic comparison | At fixed $P,u,e$ compare $D_u(P_{<0})$ to $D_u((P_{<0}\cap\Lambda_r)\cup W)$. For the upper bound restore the intermediate holes with gaps at least $3H$ and $9H$ from the two test supports. For the reverse bound use price (ii) on the removed band and price (i) with the thermal cutoffs. | Test $A_{r_{-4}}\cap O^c$ of two weighted currents. Each reverse cost averages to $Cw_{j'}(t)\eta+\mathcal E=O(\eta/B)$. Bond integration and assignments have total parameter at most $16\beta_c$. |
| Transmission of both tests | $n=r,N=r_{70}$, inner roots $0,e$, outer roots moved to $a,b$ with offsets $50,50$, admissible since $\log(N/(1+\lvert a\rvert))\ge19H$ while the logarithmic gap is $70H$. The inner and exterior reductions are the two separated parts of the preceding graph, or absent in the thermal comparison. | Each factor has at most full mass with stars, so successive errors are $\mathcal E$. More generally a test of the two restrictions need not factor. The test used here actually factors after the separation. |
| Averaging over $P$ in the fourth-order term | Two independent stars generating $P$ from zero. Localise its earlier holes to $r_2$, read membership beyond $r_{70}$ by paths reaching $r_{60}$, and apply full-graph mixing at $n=r_2,N=r_{55}$. | $U_j(P)$ is bounded by $16\beta_c$, and the whole exterior mass as a function of the deleted set is at most one. No unweighted sum over possible domains occurs. |

The key error in the second flow is additive, of size $O(B^{-1}(\theta^{1+\gamma}+\eta))$. The thermal error is relative to $q(j)$ and of size $O(\theta^{1+\gamma}+\eta)$. A relative bound for $w(j)$ would require a separate lower estimate. The new replica estimate `eq:visitlower` together with narrow matching supplies one if those inputs are accepted. This argument does not need it at the transmission step.

## 7. Why the separation from spatial matching matters

The full proof of the conditional implications is in [pre-spatial.tex](pre-spatial.tex). These are the changes to the dependency graph.

1. The scalar argument in §1 uses only the mass comparison after integrating the two random terminals and its matching scalar upper bound. The four fixed legs in (1) are needed for the stronger endpoint theorem, not for the scalar comparison.
2. The sharper shell bound $O(B/T)$ is available before spatial matching. Thus short ranges cost $O(BH/T)$ in the sums and $O(H/T)$ after the inverse gain. The convolution bound $O(L_0)$, including its near-pole part, survives even if $L_0<1$. Replacing it by $O(1+L_0)$ would leave a gap when $B$ diverges slowly.
3. To stay within the temperature window, move to the first critical bubble increment at least $(b'_i)^{3/4}$ or to the logarithm of $\lfloor\exp(3j_i/2)\rfloor$, whichever occurs first. The latter choice can produce much smaller increments. One needs only $d_i\lesssim (b'_i)^{-1/4}$. Sliding gives $j_{i+1}-j_i\gtrsim j_i^{3/4}$ and hence $j_i\gtrsim i^4$. The two errors $d_i^{1+\gamma}$ and $j_i^{-0.99}$ are summable even after multiplication by $(b'_i)^\epsilon$ for each $0<\epsilon<\gamma/4$. This last fact is used instead of bounding the entire step error by $C d_i^{1+\gamma}$.
4. Multiplying the absolute-error contraction by $(b'_{i+1})^\epsilon$ gives the power rate since $(1+d_i)^\epsilon(1-d_i/2)\le1$. Either the new replica lower bound or the support-bridge inequality excludes zero. The new bound gives $u_i\ge (3-\sqrt3)/8-O(j_i^{-0.99})$ directly by narrow matching. The absolute sum of the adjusted logarithmic increments gives a finite real limit, and its exponential is strictly positive. Interpolation in the original comparison window reaches every sufficiently small $t>0$. In the integration of $F'(t)$, $ut$ and $t$ share the same narrow $j$ for $e^{-H}\le u\le1$, so their bubbles differ by relative $O(\eta)$. The remaining integration interval has negligible length and the inverse ratio is bounded by monotonicity.

The original conditional Lean theorem on the recurrence can be used for its qualitative conclusion on this mesh. The hypotheses remain analytical obligations. With $u_i=b'_iw(j_i)$, $v_i=q(j_i)$, $B_i=b'_i$ and $d_i=B_{i+1}/B_i-1$, both error series are absolutely summable by item 3. The pivotal premise follows with error $Cj_i^{-0.99}$ by $u_i=B(t_i)g(t_i)+O(j_i^{-0.99})$, $q(t_i)=v_i(1+O(j_i^{-0.99}))$, and $4B(t_i)g(t_i)\ge(8\beta q(t_i))^4$, for example taking $c=(2\beta_c)^4/4$ on a sufficiently late tail. Positivity of $v_i$ is the lower comparison $q(j_i)\gtrsim1/b'_i$. All other positivity and small-step premises follow from boundedness of $u_i$, monotonicity and divergence of the critical bubble, and the upper step estimate. This supplies a mapping of the assumptions on paper. It does not instantiate the model in Lean.

If the second-order endpoint argument fails while the preceding current estimates stand, the bubble-time relation $t\chi\sim B^{1/3}/(8Q)$ would still follow from this proof. The information $c\log T\le B\le CT$ alone leaves the exact temperature exponent and amplitude unresolved. Conversely a valid endpoint estimate can determine the bubble without the recurrence. The separate [spectral calculation](spectral-bubble.tex) gives
$$
 \frac{dB}{d\log\chi}
   =2\chi\,\operatorname{av}_e\,q^{-1}\mathbb E_{\mathbb Q_e}
       [G(X-Y)\mathbf1_{A_\infty}]
   =\frac{2}{\chi}\operatorname{av}_e(G^3)(0,e)
       +O(T^{-0.49}\sqrt{\log T}).
$$
The short differences in this formula require a two-pole convolution bound. The variation estimate in §3 applies only on the complementary range after controlling the test's supremum there. Fourier inversion is used only for the summable cubic convolution. Scaling $k=p/\sqrt\chi$ produces the measure factor $\chi^{-2}$ and the continuum integral is $(8\pi^2D_*^2)^{-1}$. The factor two from differentiating the square gives $b_*=(4\pi^2D_*^2)^{-1}$. This checks the coefficient independently of the direct pointwise inversion and uses no higher-order appendix.

## 8. Model-specific Lean results and the lattice passage

The following references are to [Ordered.lean](../formal/Ordered.lean), [Triple.lean](../formal/Triple.lean) and [Endpoint.lean](../formal/Endpoint.lean), in the corresponding subnamespaces of `IsingCurrent`. Take any finite ferromagnetic system with the source conventions of §1, including zero couplings. For ordered claims give the vertices any total order. All weights here include their original denominators. No conditional probability on a vanishing source event appears.

### Ordered charges and the matching total

Write $R_S(x,h)=G_{D\setminus S}(x,h)$, $u=R_\emptyset(o,h)$ and $d(S)=u-R_S(o,h)$. For the fixed kernels $W_D^{xy}$ let
$$
 U_o^h(P)=\sum_x h(x)W_D^{ox}(P),\qquad
 M_o^h(P)=\sum_{x,y}h(x)h(y)\mathbf1_{\{o\in P\}}W_D^{xy}(P).
$$
The total weights are $u$ and $u^2$. The proof of `current_marked_rooted` changes the second mass to the two currents with root $o$, retaining their whole sum component. A fixed label is still tested for deletion when the source parity cancels. The three parts $A,M,C$ of the integrated charge of $R_S(a,k)$ under $M_o^h$ are its earlier, central and later costs. For $h,k\ge0$, `current_ordered` and `current_middle_le` give
$$
 A+M+C=2u I_D(a,k;o,h)-\int d(L)^2\,dU_a^k(L),
 \qquad 0\le M\le u^2 G_D(a,o)R_\emptyset(o,k).
$$
Only the inequality needs nonnegative terminal weights. `current_two_sided` takes the two distinct upper bounds for $A,C$, a lower bound for $uI_D$ and an upper bound for the square as premises. It returns the lower estimates with the opposite upper error, as in §5. `current_three` uses an arbitrary unit-mass averaging weight and an arbitrary rule for assigning holes to each sampled set. Its four inputs are exactly the error bounds on the two mean deficits, the mean product of deficits and the mean depleted encounter. For fixed finite boxes $M_o^h$ need not have unit mass. One may normalise the **averaging** weight by $u^2$ if $u>0$, or apply the scalar implication after taking limits. Neither choice changes the weights in any row on the depleted graph.

### Exchange with two other components

The separate [quadratic-loss argument](quadratic-loss.tex) uses a joint error. Write $p(S)=R_S(a,k)$, $q(S)=R_S(b,l)$, $I(S)=I_{D\setminus S}(a,k;b,l)$ and $J(S)$ for the corresponding disconnection mass. Subscript $0$ denotes the empty deletion. Set
$$
 L(S)=(p_0-p(S))(q_0-q(S))+I_0-I(S),\qquad
 H(K,L')=U_a^k(K) U_{b,D\setminus K}^l(L').
$$
Here $L'$ runs over the components on the already depleted graph. The arbitrary-mass forms of `current_transfer` and `current_joint` are
$$
 \int J\,dM_o^h=2u\int J\,dU_o^h-u^2J_0+\sum_{K,L'}H(K,L')d(K\cup L')^2 ,
$$
$$
 \int L\,dM_o^h +q_0\int d^2\,dU_a^k+p_0\int d^2\,dU_b^l
    =2u\int L\,dU_o^h+\sum_{K,L'}H(K,L')d(K\cup L')^2 .
$$
The finite-sum implication assumes that two successive exposures commute with the deleted set updated. `depleted_exchange` proves this premise for actual current kernels by `cluster_exchange`, including when there are pre-existing holes. `depleted_visit` proves the square row on that same depleted graph. No estimate of a simultaneous hit is hidden in either theorem.

### A finite comparison with an infinite reference kernel

Embed the finite graph injectively into an additive commutative group and write the embedded points as $x,y,z$. Take any probability $\pi$ on this group and a weight $w\ge0$ with $wG_D(s,t)\le \pi(t-s)$. In the application $w=1/\chi$ and this follows from Griffiths. Write $Q(z,x,y)$ for the switched mass in `contact`, including $w^2$. It sums over $z$ to $w^2 I_D(a,x;b,y)$ and satisfies
$$
 0\le Q(z,x,y)\le F(z,x,y):=w^2 G_D(z,a)G_D(z,x)G_D(b,z)G_D(z,y).
$$
The identity `integrate_contact` sums $Q$ over $x,y$ to a quantity $S(z)$ given by the row charge of $R_\cdot(b,w)$ against the two arms from $z$ to $a$ and a weighted terminal. This is the version of `eq:Pratez` without division by any fixed terminal correlation.

Take $c,\tau\ge0$, $R(z)=c G_D(z,a)G_D(b,z)$ and $R=\sum_z R(z)$. On an arbitrary set of good triples suppose $Q\le(c+\tau)F$. Independently, on any retained set of sites suppose $R(z)-S(z)\le C(z)$. Write
$$
 \epsilon=\tau\sum_{\rm good} F+\sum_{\rm bad}F,\qquad
 \delta=\sum_{\rm retained} C(z)+\sum_{\rm omitted}R(z).
$$
For a difference test $|f|\le1$ put $N(f)=\sum Q(z,x,y)f(x-y)$ and $\rho(f)=\mathbb E f(Z-Z')$ under independent copies of $\pi$. Then `current_variation` with `mass_deficit` gives
$$
 |N(f)-R\rho(f)|\le 2\epsilon+\delta .
$$
Indeed the common shift embeds the two translated finite vertex sets into the whole group. For a nonnegative test we can add the omitted pairs, then test with $1+f$ and $1-f$. There is no approximation of an individual translated finite sum by equality.

For the total weighted pair measure $T(f)$ and its disconnected part $D(f)$, put $m=T(1)$. Define $\ell(d)=\sum_v(\pi(v)-\pi(v+d))_+$. `total_translation` controls $|T(f)-m\rho(f)|$ by $2(\ell(b-a)+1-m)$. `current_defect` concludes
$$
 |mD(f)-D(1)T(f)|\le 2m(2\epsilon+\delta)+2R(\ell(b-a)+1-m).
$$
This is the separated-root part of the argument. The exterior-event transfer to adjacent roots and the estimates on $\epsilon,\delta$ are separate analytical steps.

For the lattice the last translation cost has a short independent bound. Reflection symmetry and monotonicity in each nonnegative coordinate at fixed transverse coordinates give
$$
 \ell(e_i)=\chi^{-1}\sum_{v:v_i=0}G(v).
$$
Telescope along each line. By the axial inequalities and the definition of $\chi$,
$$
 G(v)\lesssim \min\{\langle v\rangle^{-2},\,\chi\langle v\rangle^{-4}\}.
$$
For the second bound use $G(v)\le G(|v|e)$ and sum the lower bound $G(w)\ge G(|v|e)$ on $|w|\le |v|/4$. Sum over the three-dimensional plane, splitting at $\sqrt\chi$, to obtain $\ell(e_i)\lesssim\chi^{-1/2}$. The cost is even and subadditive by translation. Consequently $\ell(d)\lesssim\|d\|_1/\sqrt\chi$, negligible throughout the endpoint window for $|d|\le r_{80}$. This argument applies to the unconditional endpoint test only. The test including the exterior event still requires a joint comparison.

### Passing these finite identities to the lattice

At fixed subcritical temperature, take increasing free boxes and restrict a single order on the lattice. For fixed $x,y$ the mass of a supplemented component leaving $\Lambda_n$ is bounded by $\sum_{v\notin\Lambda_n}G(x,v)G(v,y)$, uniformly in volume and in finitely many prior holes. The same bound holds for the switched component at $z$ with arms to $x,y$ by retaining only configurations visiting $z$ before switching. Thus fixed-component truncation is uniform. The condition that a component is a prescribed finite set depends only on edges incident to that set. Its mass has a limit by local current convergence. Each remaining correlation for fixed finite holes converges by Griffiths. Weighted one-arm terminal tails are dominated by $\chi^{-1}G(o,x)$. The two-terminal marked tails are dominated by $\chi^{-2}G(o,x)G(o,y)$ by the visit identity. For the triple formulas these bounds apply successively since the next remaining row is at most one. Ordered parts at nonnegative star weights are bounded by the whole telescoped cost, itself at most one. This gives the stated lattice identities by truncation.

For the endpoint inequalities, the entire $F$ sum is dominated by the infinite four-leg sum of mass at most $B$, and $m\to1$. A finite box meeting the supports of all retained labels need not itself obey the infinite-volume price estimates. Instead, at fixed $j,t$ the retained triples and sites of §1 form finite sets. At each fixed triple $Q$ converges by the preceding component argument. At each fixed site $S$ converges by the summable four-leg bound. All retained limiting four-leg weights are positive. Thus the upper price tolerance and the scalar deficit bound on each retained site may first be increased by any positive slack. The resulting inequalities hold for all sufficiently large boxes at this fixed $j,t$. Take their limits, then send the slack to zero, and only then let $j$ increase. This order avoids any assumption of a uniform lower price at a free boundary. The exhaustion and translation estimates in this paragraph are paper arguments.

## 9. Interaction monotonicity and the simultaneous losses

These results use finite edge and vertex sets, arbitrary repeated labels, source addition modulo two and nonnegative edge strengths, including zero. The norm of a terminal row can be any nonnegative number, including zero. A row on a reduced graph uses the same terminal weights. Symbols in this section follow [the derivative proof](interaction-derivative.tex) and [the six-square reduction](connected-hit.tex).

### Dependence on a bond

In [Interaction.lean](../formal/Interaction.lean), `Interaction.interaction_signed` identifies the signed current sum with $-U_4/2$ for **all real** couplings. The positive spin partition function justifies the identity at zero and across zero. `coefficient_hasDerivAt` differentiates it along any path of couplings with specified coordinate derivatives. For nonnegative couplings at the differentiation point, `six_marks` proves the pointwise identity `eq:sixmarks`, with the parity constraint on all six occurrences. `separated_sum` exposes the component of $p$ by `eventMass_outside`. `coefficient_eq` recombines the differentiated spin expression into the two orientations in `eq:iderv`. In particular `interaction_hasDerivAt` gives the derivative for an arbitrary vector of perturbations and `side_nonneg` proves that each coefficient is nonnegative. The path derivatives themselves need no sign.

The linear path argument in `interaction_mono` proves $I_J\le I_L$ if $0\le J\le L$. The vertex-deletion version `after_antitone` assigns zero whenever a designated occurrence disappears, even if the binary source cancels. `weighted_antitone` sums this with fixed nonnegative terminal weights. This replaces the use of an all-order correlation inequality for monotonicity of this particular interaction. It supplies neither the analogous claim for disconnection nor a bound on higher derivatives. The statement for fixed sites in free limits follows on paper by spin convergence in the four-point identity. Fixed nonnegative weights then pass by nonnegative summation.

An independent finite check `python3 -B Ising4D/checks/interaction_derivative.py` exited 0. It compares the differentiated spin formula and the two oriented sums in exact rational arithmetic. It covered all $4^6$ assignments on a four-cycle and on a disconnected graph, with 3024 and 1080 strictly positive derivatives, and all 720 distinct orders of six sites on the larger graph, all positive. This tests signs, multiplicities and deletion conventions. Only the argument and its formalisation cover arbitrary size.

### Exact exposure and the two terms lost to deletion

[ClosedFactor.lean](../formal/ClosedFactor.lean) proves `closed_factor` for an exposed set $S$ of the uncoloured total, with no positive total crossing its boundary. Exposure requires stability under changes away from the incident edges. Given $S=K$, projection onto $K$ must send the two source vectors $A+B,C+D$ to $A,C$. The signed test is an arbitrary bounded function of both outside counts. The identity in the proof of `prop:connectedhit` follows by splitting the factorial weights and inserting an auxiliary pair with the complementary sourceless partition functions. `disconnection_components` gives the joint mass $D(K,L)=W^a(K)W_K^b(L)$ for specified components at fixed terminals. Here the subscript $K$ denotes deletion.

In [ConnectedHit.lean](../formal/ConnectedHit.lean) the exposed set `cover` is the union of components touching $P$. Its law in two sourceless currents is `coverMass`. Write $d_P(a)=p_0-p(P)$, $d_P(b)=q_0-q(P)$ for the two row losses. Define
$$
 R(P)=d_P(a)d_P(b)+I(\varnothing)-I(P),
 \qquad F_K(P)=\mathbf 1_{K\cap P\ne\varnothing}.
$$
The identity `weighted_balance` is `eq:hitbalance` for $\int R(C)\,d\mathrm{coverMass}_P(C)$, with both terminal weights allowed to be signed. For nonnegative weights `weighted_hit` gives `eq:hitchain`. In particular the product of deficits and the connected hit fit in the same three terms. `subset_bound` controls $R(V)$ by those terms for every $V\subseteq P$. The signs follow from the two-point Griffiths inequality and `weighted_antitone`.

[Simultaneous.lean](../formal/Simultaneous.lean) proves `arm_avoiding` from `clusterMass_antitone` in [ClusterInclusion.lean](../formal/ClusterInclusion.lean). It compares the mass of each fixed surviving component $L$ avoiding $K$, with couplings erased only off its interior. This implies `depleted_hit`, the inequality `eq:depletedhit`
$$
 d_K(b)+\sum_L W^b_K(L) F_L(P)\le f_b(K\cup P)\le f_b(K)+f_b(P),
 \qquad f_b(P)=\sum_L W^b(L)F_L(P).
$$
The term $d_K(b)$ cancels a cost already present in `weighted_balance`. Thus `costs_le` proves `eq:hittree` without comparing arbitrary hit events by monotonicity. The finite kernel hypotheses `Positive`, `Avoiding` and `Exchange` used in the intermediate sums are all discharged for the current kernels.

For roots in three labelled roles $a,b,c$ let $S_{ij}=\int f_j^2\,dW^i$, $\Sigma=\sum_{i\ne j}S_{ij}$ and $u=\int dW^c$. For every rule $V(P)\subseteq P$, `current_six` and `current_marked_six` prove `eq:ordinarysix` and `eq:markedsix`
$$
 2\int R(V(P))\,dW^c(P)\le\Sigma,
 \qquad
 \int R(V(P))\,d\mu_c(P)\le u\Sigma+2q_0S_{ac}+2p_0S_{bc}.
$$
The second inequality uses `Triple.current_joint` before bounding any marginal. Each term on the right involves only the original full graph. Consequently only the ordinary independent-arm case $b=a$ in `eq:retainedhit` is needed to deduce `eq:quadraticloss`. The random graph comparison in that calculation drops out. Lattice passage at fixed subcritical temperature is as in §8. The scale-dependent bound on these six squares is a separate obligation.

### The six ordinary squares

The last subsection of [connected-hit.tex](connected-hit.tex) gives a finite formulation with $W^c,W^a$ using arbitrary nonnegative terminal weights $h,k$. These kernels can have different total masses. [HitSquare.lean](../formal/HitSquare.lean) defines the price as the inverse of the number of common vertices, using zero for the inverse at zero. The identity `square_eq` marks a second hit while retaining a first hit on $K$. The equality `atSite_eq` applies `Ordered.current_marked_cluster` to each of the two visited components. Their new unnormalised laws are $U_v,W_v$ of masses $u_v=G(c,v)G(v,h)$ and $w_v=G(a,v)G(v,k)$. No inverse price is taken until both visited components contain $v$.

Let $g(v)\ge0$, $G(z,h)\le M$ and $\sum_v G(z,v)g(v)\le L$ for $z=c$ and for $g(z)>0$. For any errors $e_{vK}$ suppose the switched mark is bounded above by
$$
 g(v) U_v[F_K(P)] + e_{vK}.
$$
Here $P$ is the component of $v$ in the sum of the first two switched arms. `previous_sum` recovers the first hit in its original law before absorption. `second_le` proves the second moment bound $2ML^2$ for the score $\sum_{v\in P} g(v)$ by `clusterMass_two_visit` and the leaf assumptions. The conclusion `current_square` is
$$
 S_{ca}\le 2 M L^2 + 2\sum_K W^a(K)\sum_v e_{vK}.
$$

[HitDetector.lean](../formal/HitDetector.lean) proves `lem:twospheres` with a height function whose jumps across an edge are at most one. If $K$ lies at heights $\ge R$ and $v$ at height $\le d\le R$, the exterior detector $D$ uses only edges above or at height $d$. Every true hit is detected. A false positive requires a component meeting $K$, avoiding $v$ and reaching $d$. In `outside_bound` the cover of $K$ is exposed, preserving both source correlations as upper factors. `event_bound` then pays $u_v C_v(d,R)$, where $C_v$ is the sum of squared correlations between the two spheres.

In [HitLocal.lean](../formal/HitLocal.lean) the test $Z$ integrates the inverse local intersection over the second pair with its unnormalised law $W_v$, so $0\le Z\le w_v$. The statistic `law` is the joint distribution of the full component at $v$, the component restricted to a specified edge set and the detector. `current_estimate` proves `eq:hitsquare` using the scalar and geometric bounds above plus two assumptions on each retained $(v,K)$
$$
 U_v[Z]\le u_v g(v),\qquad
 u_v U_v[\mathbf 1_D Z]\le U_v[D] U_v[Z]+u_v\tau_{vK},
 \qquad \tau_{vK}\ge0 .
$$
These are exactly `Inverse` and `Mixing`. The error `markError` is $u_v g(v) C_v(d,R)+\tau_{vK}$ on the retained set and $u_v w_v$ elsewhere, with no probability denominator. The bound handles $u_v=0$ separately.

For the lattice choose $m=r^{1/100}$, $N=r^{1/10}$, $d=\lfloor r^{1/8}\rfloor$, $R=\lfloor r^{7/16}\rfloor$. In addition to the discards in `eq:retainedhit`, discard $K$ within the enlarged ball at $v$ for cost $\lesssim B R^4/r^2$. The new exterior error costs $\lesssim d^3/R$ before the weighted sum. Both bounds are smaller than any power of $1/j$. The local first inverse moment and `eq:betterend` at $m,r^{1/5}$ give the first input with $g(v)=C G(a,v)/B$ on eligible sites. The other input uses `eq:bettercov` at $m,N$ on the first pair with $\tau_{vK}=u_v w_v\mathcal E$. Their product-law use is justified because the two arms from $v$ are independent before the test is applied. The leaf bound gives $L=O(\theta)$, $M=1$. Thus the simultaneous losses need only full-graph mixing and the first local inverse moment, together with the shell and discard estimates. These scale-dependent inputs are paper obligations. The finite theorem alone gives no power bound in $j$.

## 10. Lattice passage and exact charge identities now checked in Lean

The order, simultaneous-loss and charge statements below have since been proved for the actual summable lattice law. The endpoint limit discussion in §8 is a separate argument. All modules here use the finite free volumes directed by inclusion and the spin kernel `IsingLattice.G`. The assumptions for the lattice theorems are $0\le\beta$ and $\sum_v G_\beta(v)<\infty$ (Lean's `Summable`). These assumptions hold throughout the subcritical interval used in the candidate. They impose no quantitative relation to $t$, $T$ or $B$. Write $\chi=\sum_vG(v)$ and $h^*=1/\chi$. A finite free row in these proofs has total at most one and need not have total one.

### Probability measures and depleted rows

* [ArmLimit.lean](../formal/ArmLimit.lean) defines `finiteArm` as the sum over $x\in K$ of $W_S^{ox}(K)/\chi$ when $o\in K\subseteq S$, zero otherwise. In the limit `ordinaryLaw` uses the two current cylinder law for sources $\varnothing,ox$ on all edges incident to $K$. The equality of the prescribed component is a test on this window. `finiteArm_tendsto` gives convergence at each $K$. With the first terminal fixed at $o$ in the marked mass one gets $W_S^{o*}(K)\le\chi\mu_{o,S}(K)$, even when $K$ is not contained in the volume. The marked masses converge in $\ell^1$ to `palmLaw`. This domination at fixed temperature prevents loss of ordinary mass at infinity. In particular `ordinaryLaw_mass`, `ordinaryLaw_visit` and `finiteArm_tv_tendsto` give total one, $W^{o*}(v\in K)=G(v-o)$ and convergence in $\ell^1$. `finitePalm_bounded` and `finiteArm_bounded` allow uniformly bounded tests varying with volume and converging on each component.
* [DepletedLimit.lean](../formal/DepletedLimit.lean) works in `IsingLattice.Depleted`. For any $F\subset\mathbb Z^4$, use `survive S F` equal to $S\setminus F$. The finite row at $a$ is the spin sum over the surviving labels divided by $\chi$. The finite disconnection `finiteApart` is the sum of the two-current disconnected masses at $a,x$ and $b,y$ divided by $\chi^2$, with all four labels required to survive. `finiteInteraction` is the product of the two rows minus this disconnection. `row_in`, `apart_in` and `interaction_in` prove equality with finite current formulas on the ambient $S$ with erased incident edges and terminal masks. `freeRow` and `freeInteraction` take the suprema of the two nondecreasing systems. `freeApart` takes their corresponding difference. The limits are `row_tendsto`, `interaction_tendsto`, `apart_tendsto`. All three are in $[0,1]$. Only the first two are proved antitone in the set of holes. `freeRow_empty` gives one, and `freeApart_empty` identifies the full weighted sum of $J$.
* [LatticeLoss.lean](../formal/LatticeLoss.lean) in `IsingLattice.Loss` proves `ordinary_six_limit`, `marked_six_limit` and `simultaneous` for the actual $W,\mu$ of the first item. The hypothesis `Inside T` means precisely $T(P)\subseteq P$ for every finite $P$. There is no free mixing field. The six quantities `second` use the hit mass of independent full arms. For either law each test $R(T(P))$ is the limit of the bounded test on the corresponding finite component. `point_identity` and `mean_identity` give the two-deficit expansion
$$
 \mathbb E_{\mu_o}J_{T(P)^c}
 =1-I(a,b)-\mathbb E_{\mu_o}d_{T(P)}(a)-\mathbb E_{\mu_o}d_{T(P)}(b)
      +\mathbb E_{\mu_o}R(T(P)).
$$
Here and below $I(a,b)$ has both terminal weights $h^*$. The remainder is between zero and $\Sigma+2S_{ao}+2S_{bo}$ by the marked inequality of §9. The numerical three-price inference `three_price` still requires estimates of the two mean deficits and the full $I(a,b)$.
* [OrdinaryResponse.lean](../formal/OrdinaryResponse.lean) proves `freeInteraction_response` in the depleted namespace, namely $I(a,b)=\mathbb E_{W^{a*}}d_P(b)$. For each fixed finite $P$, `deficit_le_hit` and `hit_union_sum` bound $d_P(b)$ by $f_b(P)$ and then by $\sum_{v\in P}G(v-b)$. Integrating visits gives $\mathbb E_{W^{a*}}|P|=\chi$ in `size_eq`. Summing the finite upper estimates over $b$ first gives `freeInteraction_summable` and $\sum_b I(a,b)\le\chi^2$. These are absolute summability bounds at fixed temperature.

### Translation, the interaction and the two ordered parts

[ArmTransport.lean](../formal/ArmTransport.lean) proves that `ordinaryLaw` is translation covariant, translating the finite domain as well as its labels first. At each finite set $P$ the identity `palmLaw_eq_ordinary` gives
$$
 \mu_o(P)=\mathbf1_{o\in P}\chi^{-1}\sum_{a\in P} W^{a*}(P).
$$
For $0\le f(P,z)\le1$ at $z\in P$, with $f(P+z,z)=f(P,0)$, `ordinary_transport` gives
$$
 \sum_P W^{0*}(P)\sum_{z\in P}f(P,z)
   =\chi\sum_P\mu_0(P)f(P,0).
$$
The involution is $(P,z)\mapsto(P-z,-z)$. Its tested sum is absolutely convergent by `ordinary_transport_summable`. Thus the susceptibility factor comes from an actual change of variables.

In [ChargeSum.lean](../formal/ChargeSum.lean), `IsingLattice.Charges.freeRow_shift` translates a depleted row on arbitrary sets. `earlier_shift` translates lexicographic predecessors. `siteCharge` is $C(P,z;a,h^*)$ and `starCharge` is $\chi^{-1}\sum_a C(P,z;a,h^*)$. The latter includes the isolated-site contribution in the original row difference. Its summability follows from the bound by $G(a-z)$. The theorem `summed_response` proves
$$
 \sum_b I(0,b)=\chi\sum_P W^{0*}(P)\sum_{z\in P} C(P,z;h^*,h^*).
$$
The remaining factor $\chi$ is supplied by the preceding transport theorem. With [CouplingG.lean](../formal/CouplingG.lean)'s definition $g=\sum_b I(0,b)/\chi^2$, `g_charge` proves `eq:gw` exactly. There is no rate assumption in this identity. In particular it does not identify $g$ with the mean of a truncated charge.

[LatticeOrder.lean](../formal/LatticeOrder.lean) in the same namespace proves the exchange identity
$$
 \mathbb E_{\mu_o}m_P(a)=\mathbb E_{W^{a*}}m_L(o)^2,
 \qquad
 \mathbb E_{\mu_o}d_P(a)=2I(a,o)-\mathbb E_{W^{a*}}d_L(o)^2
$$
in `exchange` and `matching`. The earlier and later sums both use the full set of predecessors in one order. `mem_earlier` unfolds that order as lexicographic in the four coordinates. `ordered_prices` proves the two lower bounds in §5 from the separate upper bounds and an interaction lower bound. The central contribution is bounded by $G(o-a)$ from `insertion`, which also holds with any already deleted set. Put $W=P_{<o}\setminus B_0$. The omitted response is $m_W(a)-m_{P_{<o}}(a)$. With both upper bounds at most $p+\epsilon$, $I(a,o)\ge p-\epsilon$ and mean omitted response at most $\epsilon\ge0$, `mean_half` gives
$$
 |\mathbb E_{\mu_o}d_W(a)-p|\le4\epsilon+G(o-a)+S_{ao}.
$$
Repeating the same assumptions at $b$ and taking $|I(a,b)-p|\le\epsilon$, `ordered_three` proves the error bound $9\epsilon+G(o-a)+G(o-b)+\Sigma+3S_{ao}+3S_{bo}$ in the signed estimate with main term $1-3p$. No random depleted graph is asserted to be symmetric.

## 11. An alternative omission proof and the weighted test

[ordered-cutoff.tex](ordered-cutoff.tex) supplies details of the following reduction. The original proof of the omitted response uses an inverse hit count in the depleted graph. An exact change of order avoids that step. Delete $W$ first. For each $z\in E=P_{<o}\cap B_0$ the new preceding holes are $W\cup E_{<z}$. The order agrees with the original predecessors on every $Q_z\subseteq B_0$. Thus a pointwise bound
$$
 m_F(a)-m_{F\cup\{z\}}(a)\le G(z-a) u(P,z)
 \qquad(z\in P,\ z\notin F,\ F\cap Q_z=P_{<z}\cap Q_z)
$$
with $0\le u\le1$ bounds both ordered sums and the omission. In [Omission.lean](../formal/Omission.lean) this bound is exactly `Envelope`. The identities `omission_eq_sum`, `local_before` and `fresh_before` have no estimate as premise. The hypothesis `Ranges` requires this bound, $Q_z\subseteq B_0$ for $z\in B_0$, $I(a,o)\ge p-\epsilon$, the two half-space score estimates and the estimate on their earlier part in $B_0$. These scores mean $L_a(A)=\mathbb E_{\mu_o}\sum_{z\in P\cap A}G(z-a)u(P,z)$. In `ranges_three`, the hypotheses at both $a,b$, the full interaction estimate and six ordinary squares $\le s$ give precisely `eq:threeledger` with $12s$.

[ChargeTransport.lean](../formal/ChargeTransport.lean) sets $o=0$. For a finite retained $K\subset A$ write $Y=\sum_{z\in K}G(z-a)\mathbf1_{-z\in P}$. Given $u(P,z)\le V(P-z)$ on retained visits with $|V|\le M$, `transport` proves that the retained score is at most $\mathbb E[YV]$. In `reroot` the visit of the old root is kept exactly. In `exceptional`, a bound $d$ on all finite subsums of $\sum_{z\in A\setminus K} G(z-a)G(z)$ gives omitted cost at most $2d$. The bound `visits_second` is $\mathbb E Y^2\le6B^2$, from the common-pair second moment including coincident marks. The single scalar comparison
$$
 \mathbb E[(Y\wedge C)V]\le w\mathbb E[Y\wedge C]+\delta
$$
with $C>0, w\ge0$ then gives `score_budget`, namely $L_a(A)\le 2w\sum_{z\in K}G(z-a)G(z)+\delta+6MB^2/C+2d$. At the application $M=O(1)$, $C=j^{A_0+3}$ and the local comparison error is included in $V$ before re-rooting. The normalization for every estimate is the full susceptibility, including when the remaining graph is empty.

### Pole bounds and the actual ordered sums

[HalfBubble.lean](../formal/HalfBubble.lean) proves `eq:striphalf` of [ordered-cutoff.tex](ordered-cutoff.tex). For $a\in\Lambda_L$, integers $R\le U$ with $U>0$ and a finite set $K$ in either strict lexicographic half, both $K$ and $K-a$ outside $\Lambda_R$, the upper bound is
$$
 D(K)\le (B-B_R)/2+B_U-B_R+250 I^2(2L+1)/U,
 \qquad G(x)(1+|x|)^2\le I .
$$
The two unshifted square sums use inversion only after removing their individual intersections with their negatives. A strip bound controls these intersections. The proof uses neither differentiability of $G$ nor reversal invariance of any charge. `poles_band` controls $D(K)$ by $B_U-B_R$ if both poles have distance in $(R,U]$.

[ChargeMix.lean](../formal/ChargeMix.lean) uses the pointwise assumption `ChargeUpper` at a displacement $x$. For every $F\subseteq\mathbb Z^4$ avoiding zero this requires $D_x(F,0)\le G(x)V(F\cap\Lambda_r)$. Here $V$ is a functional on hole sets, valued in $[0,M]$. Given a common finite admissible set $A$, `clipped_envelope` takes $Q_z=z+\Lambda_r$ on $A$, $\varnothing$ elsewhere, and $u=\min(1,V((P-z)_{<0}\cap\Lambda_r))$ on $A$ and $1$ elsewhere. The shifted charge uses the exact infinite-volume identity in `shift_addCost`. `price_split` takes three eventual bounds on finite edge windows. A single-arm inner/exterior TV bound $\delta$, an inner detector failure $\eta$ and an exterior excess $\xi$ for the union of the arms give a product comparison error $\Delta=2\delta+4(\eta+\xi)$ on all tests of the two observed parts of the Palm cluster. Only a finite exterior observation $E\supseteq -A$ is required. In `mixed_score`, take $\delta$ of `eq:chargecov` equal to $MC\Delta$, and $w'= \mathbb E V(P_{<0}\cap\Lambda_r)$.

[OrderedUpper.lean](../formal/OrderedUpper.lean) uses `Retained` separately at each root. It requires $|a|\le L$, both pole distances greater than $R$ on $A$, $|z|+r\le J$ for $z\in A\cap\Lambda_J$, $-A\subseteq E$, `ChargeUpper` for $a-z$ throughout $A$, and $D(T)\le d$ for every finite $T$ disjoint from $A$. Also $J+L\le U$ and $R\le U$, $U>0$. In the scale application use $R,L,J,U$ at offsets $20,60,70,90$. `ordered_upper` proves both half estimates with leading term $p=w(B-b)$ and the omission estimate with leading term zero. Their common error is
$$
 |w'-w||B-b|+w'(|B_R-b|+2(B_U-B_R)+500 I^2(2L+1)/U)
   +MC\Delta+6MB^2/C+2d .
$$
If this is $\le\epsilon$ at both roots, $P(a,0),P(a',0)\ge p-\epsilon$ and $|P(a,a')-p|\le\epsilon$, `ordered_bound_three` proves `eq:threeledger` with the six ordinary squares plus $3S_{a0}+3S_{a'0}$ in place of $12s$. The triangle estimate, both ordered upper bounds and the matching subtraction now refer to the actual lattice laws. The scale bounds on the premises are separate obligations.

## 12. The incident derivative and the two terminal tests

[Contact.lean](../formal/Contact.lean), [ContactContinuous.lean](../formal/ContactContinuous.lean) and [ContactIntegral.lean](../formal/ContactIntegral.lean) work with arbitrary finite graphs, $\beta\ge0$, prescribed $p\notin F$ and any real endpoint weights $h,k$. `incidentPath` varies each bond touching $p$ from zero to $\beta$. `edgeRate_deriv` removes the edges incident to $F$ and tests survival of every label before combining sources. `contact_deriv` sums both assignments once for each incident edge. `incidentPath_isolated` proves the correction for $u=0$, including the repeated label $x=y=p$. `event_continuousOn` dominates the series for any fixed total-count event by a fixed upper profile on the parameter set. This proves continuity even with zero strengths. The finite `chargeexact` is
$$
 \sum_{x,y}h(x)k(y)\big(G_{F^c}(x,y)-G_{(F\cup\{p\})^c}(x,y)\big)
   =\int_0^\beta \mathrm{contact}(u)\,du + h(p)k(p).
$$
`charge_le_localCost` permits the detector confined to any height cutoff for $h,k\ge0$. This is an upper bound for the same holes, prior to changing the exterior graph.

[ChargeVolume.lean](../formal/ChargeVolume.lean) specializes the second test to $h^*$, the inverse full susceptibility. `finiteCost_bounds` dominates every finite insertion cost at zero by $G(x)$ as soon as $0$ is present. For any bounded real first weight $h$ and any prescribed $F$, `testedCost_tendsto` passes to $\sum_x h(x)D_x(F,0)$. `starCost_tendsto` identifies the weighted case with the actual `starCharge` in the proof of `g_charge`.

[FiniteModification.lean](../formal/FiniteModification.lean) proves in `IsingLattice.Cylinder.Modified` existence of individual and joint cylinder limits for any two nonnegative profiles $\kappa,\nu$ on all unoriented edges, no summability required. The source bit patterns are arbitrary. On a finite edge window $H$, the one-current law acting on $f$ is the sum against factorial weights on $H$ times the free spin correlation for $A+\partial n_H$ with those bonds zeroed, divided by the sourceless sum with $f=1$. The denominator is at least one by the all-zero count. `tested_tendsto` allows uniformly bounded tests with pointwise limits. `joint_tendsto` treats every bounded joint test of the two counts, `tested_project` and `joint_project` give consistency, and `joint_const` recovers the original cylinder law. This proves the fixed-temperature limits alone. It gives no rate in the separation between two observations.

[ChargeWindow.lean](../formal/ChargeWindow.lean), [ChargeEdge.lean](../formal/ChargeEdge.lean) and [ChargeDensity.lean](../formal/ChargeDensity.lean) put $p=0$, $0\le u\le\beta$ and delete arbitrary $F$. The height is the maximum norm. `windowTerm_tendsto` concerns the mass at $a,x,b,y$ with disconnection tested in $\Lambda_d$, and includes all four survival tests. The mass is at most $G(x-a)G(y-b)$, enabling the two sums for any bounded weights $h,k$. For $\sum G<\infty$ and $|h|\le M,|k|\le N$, `density_eq` and `density_tendsto` identify the local integrand of `eq:localcost` on any volume containing the incident edges and pass to the free current law. `incident_card` gives eight unoriented edges. `density_bound` gives $16MN\chi^2$, hence $16$ for two star weights. The finite identity retains both assignments even for bonds with zero as their right endpoint.

[ChargeIntegral.lean](../formal/ChargeIntegral.lean) passes the detector integral through the free-volume limit by domination. `charge_le_cLocal` bounds the weighted true cost at $0\notin F$ by the local integral plus $h(0)/\chi$ for bounded nonnegative $h$ and second terminal $h^*$. Here
$$
 U(\beta,d,F)=c_{\rm loc}(F,d,h^*,h^*),\qquad
 w(\beta,d,r)=\mathbb E_{\mu_0}U(\beta,d,P_{<0}\cap\Lambda_r).
$$
`U_bounds` gives $0\le U\le16\beta$. This $w$ uses the current $\beta$ throughout. A comparison with a different temperature costs the absolute difference of the prices times the bubble increment.

## 13. Derivation of the ordered upper bounds from spin and Palm inputs

### Arbitrary holes, two coupled tests

[Held.lean](../formal/Held.lean) defines `Held` for every nonnegative function bounded by $t$ of one current on an indicated bond set. The endpoint-summed mass in the first graph is at most the corresponding mass in the second plus $t\delta$. `Held.joint` changes the first arm with the original second arm integrated into the test, then changes the second arm with the replacement first arm integrated into the test. It requires mass at most one only for these two integrated arms. In particular the original remote arm can have larger mass. `Held.localJ_le` applies this to the indicator of disconnection inside the detector, a test of both currents. [HeldGap.lean](../formal/HeldGap.lean) composes the single-arm restoration and product comparisons.

[ChargeHeld.lean](../formal/ChargeHeld.lean) and [ChargePrice.lean](../formal/ChargePrice.lean) pay $\delta+\epsilon$ per orientation and incident edge before integration. For $0\notin F$, $x\ne0$, each $0\le u\le\beta$ and sufficiently large finite volumes containing the incident edges, the two comparisons in `Trial` are at all roots $|a|_1\le1$. The first changes the terminal $1_x/G(x)$ to $h^*$, the second keeps $h^*$. Both change holes $F$ to $F\cap\Lambda_r$ while continuing the interpolation at $u$. Every terminal carries its actual survival mask. The remote diagonal at zero vanishes. Uniform estimates therefore yield
$$
 D_x(F,0)\le G(x)\big[U(\beta,d,F\cap\Lambda_r)+\tau\big],
 \qquad \tau\ge16\beta(\delta+\epsilon).
$$
The estimates in `Trial` are simultaneous for all $u$ in each sufficiently large volume. The volume threshold may depend on the fixed $\beta,x,F$.

[ChargeRestore.lean](../formal/ChargeRestore.lean) and [ChargeAnnulus.lean](../formal/ChargeAnnulus.lean) derive `Trial` from annular spin profiles and a partition gap. The detector uses the box of radius $d$. The exterior deletion is beyond radius $r$, the first grid starts at $m\ge r+1$. For $0<\beta_0\le\beta\le\beta_c$, the moved-root cost is bounded by $C_0=\sum_{z\in\Lambda_1}1/G_{\beta_0}(z)$ using the ferromagnetic chain inequality. The restoration cost $\epsilon$ equals `gapError` at $d,r$. The remote cost is $\delta=C_0\epsilon+121 Z^4\rho$ from the two series with scalar rate $\rho$ and count bound $Z$. The exterior root in the product comparison is **zero** even when the inner root moves. Its full row has mass at most one. There is no division of the restoration error by $G(x)$ after shifting the root.

### Explicit omitted ranges and the remote grid

[PoleCut.lean](../formal/PoleCut.lean) and [PoleRetained.lean](../formal/PoleRetained.lean) use $R+P<|a|\le L,\ L+D\le W,\ r\le W,\ P,D>0,\ 1\le N\le2^n$, with $\xi\ge0$. Retain $R<|z|,|z-a|\le N$, requiring both distances in that interval, $G(a-z)(1+|a-z|)^2\ge\xi$, and excluding $W<|z|\le W+r$. Thus every retained mark in $\Lambda_{W+r}$ has its whole $r$-window there. Every finite subset of the complement has pole sum bounded by
$$
 d_*=\frac{2I^2(1+40R(R+1))}{P^2}+\frac{2I\chi}{N^2}
   +1000rW^3(I/D^2)^2+\frac{\xi}{2}(81+625n+B).
$$
For the last bound use $2G(z)/(1+|z-a|)^2\le G(z)^2+(1+|z-a|)^{-4}$ and sum dyadic shells. The tail estimate here uses the infrared bound. If $N=t^{-1/2}T^{100}$ it is only the displayed polynomial error. Higher requested powers require increasing the cutoff or invoking the additional exponential decay estimate. The finite-volume comparison over all sufficiently large volumes is performed after choosing $N$.

[ChargeGrid.lean](../formal/ChargeGrid.lean) states every grid input in `PriceGrid`. The two `Grid.Mesh` fields include a coarse spin lower bound, the temperature restriction, and partition bounds at the critical temperature. `Grid.Plan` supplies the scalar charges, tolerances and separations. If their exterior starts at $M\le R$, the weak point-terminal bound suffices whenever
$$
 0\le e\le\log(2+M),\quad c\le\xi\log^e(2+M),\quad \log^e(2+M)\le D_{\rm grid}.
$$
`PriceGrid.terminal` applies the remote gradient comparison at the actual displacement, however far beyond $M$. `PriceGrid.profiles` instantiates both series, and `PriceGrid.retained` proves all of `Retained` with deletion cutoff $W+r$ and the error $d_*$. The inner observation of the Palm cluster is $\Lambda_r$, the exterior observation $\Lambda_N\setminus\Lambda_R$. No price, mixing or deletion comparison for currents is a field of `PriceGrid`.

[OrderedGrid.lean](../formal/OrderedGrid.lean) proves `PriceGrid.upper_ordered` with the error in §11 specialized to $w'=w(\beta,d,r)+\tau$, the price bound $16\beta+\tau$ and $d=d_*$. The extra premises are the spin summability and infrared estimates, numerical cutoff inequalities, cap $C>0$, and the **joint** Palm product estimate `Split` with error $\Delta$ on the two observation sets. The three figures are the two ordered upper estimates and the omission upper estimate, with no assumption about symmetry of the depleted laws.

### Matching now needs three lower estimates only

[OrderedMatch.lean](../formal/OrderedMatch.lean) proves the following sharper implication in `signed_three`. Use a common leading term $p$, common deletion window $K$, and any $a,b$. Suppose both ordered means are at most $p+\epsilon$, the omission is at most $\epsilon$, and $P(z,0)\ge p-\delta$ for each $z\in\{a,b,a-b\}$. If $S_{xy}$ is the ordinary hit square with first arm rooted at $x$ and second at $y$, and $S$ the sum for the six ordered pairs, the error
$$
 E=\mathbb E_{\mu_0}J_{P_{<0}\setminus K}(a,b)-(1-3p)
$$
satisfies
$$
 -3\epsilon-\tfrac12(G(a-b)+S_{ab})
 \le E\le 4\epsilon+5\delta+G(a)+G(b)+S+3S_{a0}+3S_{b0}.
$$
Indeed apply the exact ordered total at $a-b$ to obtain $P(a,b)\le p+\epsilon+(G(a-b)+S_{ab})/2$. Translation of both the ordinary hit square and the interaction is proved from the lattice laws. The mean retained deficit at $a$ is at most $p+\epsilon$ by positivity of the omission, and at least $p-2\delta-2\epsilon-G(a)-S_{a0}$ by the later upper bound and the matching subtraction. The same proof applies at $b$. Insert all three bounds in the exact mean identity for survival. Nonnegativity of the simultaneous loss gives the first inequality and the six-square upper bound with its two Palm corrections gives the second. Thus an upper price for the mutual interaction is redundant once the ordered proof is available at all three displacements. Establishing the separate lower prices and the smallness of the hit squares remains essential.


## 14. Summing shifted lower costs, and using the same grid twice

[PoleWeight.lean](../formal/PoleWeight.lean) fixes two roots $c,d$ and puts $F_c(z)=G(z-c)$, $p_z=F_c(z)F_d(z)$. Both $c-z$ and $d-z$ must satisfy the `eligible` test of §13. The sum of $p_z$ over any finite set of excluded marks is at most
$$
  D=2\left[\frac{I^2(1+40R(R+1))}{P^2}+\frac{I\chi}{N^2}
    +\frac{\xi}2(81+625n+B)\right],
 \qquad R+P<|c-d|,\quad 1\le N\le 2^n .
$$
[LossWeight.lean](../formal/LossWeight.lean) uses $R>0,\ 2R<|c-d|$. The lower comparison at one retained mark is allowed to pay the loss
$$
 L_s(z)=\sum_{u\notin\Lambda_s}G(u)^2
       (F_c(z)+F_c(z+u))(F_d(z)+F_d(z+u)).
$$
For every finite set of retained marks the sum of these losses is at most
$$
 H_s=4(B-B_s)(B-B_R+A),\qquad
 A=I^2(1+40R(R+1))/R^2.
$$
To verify this hold $u$ fixed. The unshifted product sums to at most $B-B_R$ by averaging the two squares. For either mixed product the unshifted factor is still far, so the other factor's near box costs at most $A$ by the infrared row bound. With both arguments shifted the two near boxes are disjoint. Their total costs at most $2A$. Thus the four costs add to $4(B-B_R)+4A$, including $u$ arbitrarily close to the separation. The outer summability follows from the pointwise majorant $4G(u)^2$. This proves the summed estimate used below `eq:Pratez` independently of the relative price paid at each mark.

[PoleLower.lean](../formal/PoleLower.lean) gives the retained pole sum in volumes containing $d+\Lambda_N$. Use $|c-d|\le L$, $0<J\le N$, $4L\le J$. For any comparison bubble $b$ this sum is at least $B-b-E_{\rm pole}$ with
$$
 E_{\rm pole}=|B_J-b|+I\chi/N^2+
      C_{\rm grad}LI(81+625n)/J+D .
$$
Here $C_{\rm grad}$ is `gradientCost` from the sliding estimate. Only on the band $J<|z-d|\le N$ compare $F_c(z)F_d(z)$ with $F_d(z)^2$. The error is bounded sitewise by $(C_{\rm grad} LI/J)(1+|z-d|)^{-4}$. Next pay the actual bubble tail at $N$, then remove all discarded marks.

[InteractionLower.lean](../formal/InteractionLower.lean) proves `MarkRegion.interaction_lower`. Given $w_0,\alpha,\gamma\ge0$, the required `UniformLower` in [MarkComparison.lean](../formal/MarkComparison.lean) is, for every $u>0$, eventually in all large volumes and every retained $z$,
$$
 w_0p_z-\text{siteMass}(z)\le(\alpha+u)p_z+\gamma L_s(z).
$$
The two full endpoint weights are integrated in `siteMass`. Its exact sum is the actual finite interaction. The conclusion is
$$
 P(c,d)\ge w_0(B-b)-\delta,\qquad
 \delta=w_0E_{\rm pole}+\alpha(B-B_R)+\gamma H_s .
$$
The thermodynamic limit precedes $u\downarrow0$. There is no upper marked price hypothesis in this deduction.

[ThreeGrid.lean](../formal/ThreeGrid.lean) combines these bounds. The `PriceGrid` in §13 also supplies the single-arm comparison for the Palm component, using the constant terminal on both sides. Take detectors with `PathScales` at $(r,m)$ and `GapScale` at $(l,R)$ with $M<l$. These require the actual earlier crossing and partition budgets. The joint Palm price comparison costs
$$
  \Delta=242 Z^4\rho+4[K\,\text{pathProfile}(r,m)+\text{gapError}(l,R)].
$$
The excess from a further observation cutoff disappears at fixed temperature. `PriceGrid.three` then proves the signed conclusion in §13 with the stated $\delta$ and `gridError`, for a common grid, three pairs satisfying `UniformLower` and the listed scalar cutoffs. Establishing `UniformLower` from contacts, extending disconnection and adding the earlier holes is the additional step in §§16–18.

## 15. Temperature, finite marks and global coupling

[ChargeTemp.lean](../formal/ChargeTemp.lean) proves integrability of the free detector density and compares temperatures by the proportional parametrization $u=\beta s$ with $0\le s\le1$. If every pair of masked star rows at $|a|_1,|b|_1\le1$ has local joint event masses differing by at most $\delta$ uniformly at the same $s$ on the same holes, then
$$
 |U(\beta,d,F)-U(\beta',d,F)|\le16\beta\delta+16|\beta-\beta'|.
$$
The last term accounts for the lengths of the integration intervals. [PriceTemp.lean](../formal/PriceTemp.lean) costs the change in the outer Palm law. Suppose the last price difference is at most $\eta$ on every $F\subseteq\Lambda_r$. Take `PathScales` at $(r,l)$ with $r\le l$ uniform at the two temperatures, and assume the two weighted-arm laws differ by at most $\epsilon$ on *joint* count tests bounded by one in $\Lambda_l$. Then
$$
 |w(\beta,d,r)-w(\beta',d,r)|\le
   \eta+16\beta'[\epsilon+4K\,\text{pathProfile}(r,l)] .
$$
`inner_project` verifies equality of the local paths after projection to the smaller observation graph. The price comparison uses the detector miss bound separately at the two temperatures.

[PriceShift.lean](../formal/PriceShift.lean) proves finite `localCost` invariance under graph isomorphisms respecting the masks, weights and radii. [MarkLimit.lean](../formal/MarkLimit.lean) verifies that the finite lexicographic earlier set in [MarkPrice.lean](../formal/MarkPrice.lean) becomes the true `earlier` set intersected with $\Lambda_r$ after the entire graph is centred at the mark. `markPrice_eventually` gives convergence to $w(\beta,d,r)$ simultaneously on any prescribed finite set of marks for fixed $\beta,d,r$. The set can depend on temperature, since exhaustion is performed first.

[GlobalPrice.lean](../formal/GlobalPrice.lean) proves a direct upper bound under `GapScale` at $(d,r)$ and summable $G_\beta$. The same restoration argument applies to both star rows, each with mass at most one. Thus `U_restore` costs $32\beta\,\text{gapError}(d,r)$ for arbitrary exterior holes. The exact charge identity for $g$ and the bound on the global charge now give
$$
 g(\beta)\le w(\beta,d,r)+32\beta\,\text{gapError}(d,r)+\chi(\beta)^{-2}.
$$
Both star terminals at the deleted origin contribute the last term. The global lower bound requires further work.

## 16. A signed lower comparison at each retained mark

[SignedPin.lean](../formal/SignedPin.lean) and [SignedContact.lean](../formal/SignedContact.lean) use the lower sign of the joint comparison. At a mark $z$, a pin at $b$ has mass $1/G(b-z)$ on its endpoint. For the corresponding finite-volume row from $z$ define
$$
 d_S(z,b)=1-G_S(z,b)/G(b-z).
$$
If $G(b-z)>0$, this lies in $[0,1]$ and tends to zero along free exhaustion. Let the arbitrary edge changes be supported in the inner window of radius $m$, let the mask lie in that window, and let $b$ be unmasked. For any current test in the window with $0\le F\le t_0$, `signedPin_of_comparison` bounds the masked weighted-row integral by its masked pinned counterpart plus $t_0(\epsilon+d_S(z,b))$. Indeed the product comparison supplies the weighted integral times $1-d_S(z,b)$, and the weighted integral is at most $t_0$. Both rows vanish for a missing inner root. In `SignedPin.local` the test includes the second masked row of the **joint** disconnection detector. The row cap is one even with the prescribed holes. Sum both orientations of the incident edges and integrate the strength in $[0,\beta]$ to obtain the cost $16\beta(\epsilon+d_S(z,b))$. Reversing the two rows of the detector leaves the earlier holes fixed.

[SignedMark.lean](../formal/SignedMark.lean) takes $r+1\le m$, detector $d\le m$, retained poles beyond $R\ge4m$ with $G(x)(1+|x|)^2\ge\xi>0$, and the path and pin comparisons of [PinPath.lean](../formal/PinPath.lean). For the first pin $a$ the complemented local test costs $16\beta(\text{pinError}+d_S(z,a))$. The second pin comparison holds for each earlier set inside the $r$-box. Thus the total cost is
$$
 16\beta[\text{pinError}+\epsilon+d_S(z,a)+d_S(z,b)] .
$$
[PinIdentity.lean](../formal/PinIdentity.lean) multiplies back $G(a-z)G(b-z)$ and proves the exact identity with `Endpoint.siteMass` using all earlier holes and the global price. The removed isolated diagonal is zero because $b\ne z$. After subtracting, `pinDeficit` is precisely the signed difference of local and global costs under the first pinned measure, multiplied by this product of the two ambient correlations. [PinDeficit.lean](../formal/PinDeficit.lean) proves `PinRemainder.lower`. A bound $(\zeta+u)\,\text{poleWeight}+\delta\,\text{lossWeight}$ on that deficit, for each $u>0$ eventually in free volume, gives `UniformLower` with $\alpha=16\beta(\text{pinError}+\epsilon)+\zeta$ and the same $\delta$. No depleted probability is inverted. Uniform convergence here is over a finite set of marks after fixing temperature and the far cutoff.

[MarkedLeg.lean](../formal/MarkedLeg.lean) and [MarkedComparison.lean](../formal/MarkedComparison.lean) address the moving pin in the two remaining relative-price estimates. For a remote pin $x$ measured in units $G(x)$ and a second mark $v$, the multiplier $2+G(v-x)/G(x)$ need not be bounded. `MarkedLeg.pair` and `MarkedLeg.side` keep the multiplier on both the survival term and errors. The ambient factor $G(x)$ cancels its denominator before summation. These local estimates alone do not bound the full `pinDeficit`. Summing the shifted products, paying discarded legs, and retaining the earlier disconnection in the average remain necessary.

The physical radii, equations and current assembly status are recorded in [price-grid-interface.md](price-grid-interface.md). [RatePins.lean](../formal/RatePins.lean) constructs the signed pin products for any two fixed positive offsets, using the smaller temperature distance $s$ for all rows and the larger distance $t$ for both radii. [RateGrid.lean](../formal/RateGrid.lean) constructs the two complete meshes in `PriceGrid`. [RateDiscard.lean](../formal/RateDiscard.lean) bounds both actual omitted masses by $1/\sqrt{B(t)}$ with the ordered boundary strip counted. [RateRegion.lean](../formal/RateRegion.lean) checks the remaining radius inequalities at the three pole pairs. These are Lean consequences of the earlier spin and grid infrastructure.

## 17. The two physical comparisons at the same price

[RateResponse.lean](../formal/RateResponse.lean) now checks the implication in [price-grid-interface.md](price-grid-interface.md) under two inputs on the actual current laws. Section 18 supplies both. [RateTime.lean](../formal/RateTime.lean) pays the dyadic count in the shift estimate. [RateScore.lean](../formal/RateScore.lean) clips the exterior score at $T^6$. The mixed error is multiplied by $T^6$ and its complement costs $6B(s)^2/T^6$. Since $B(s)\le T^2$ in this window, both terms are at most constants times $1/\sqrt{B(t)}$. [RateUpper.lean](../formal/RateUpper.lean) then closes the two separate ordered upper errors. [PinRadius.lean](../formal/PinRadius.lean) separates the cutoff for the shifted loss from the cutoff on the earlier holes. This is needed because extending the local disconnection test detects intersections in a slightly larger set than the remote earlier holes.

[RateLower.lean](../formal/RateLower.lean) writes $x=B(s)/B(t)-1$ and $y=1/\sqrt{B(t)}$. Each exterior bubble divided by $B(t)$ costs at most $x+y$ by the physical cutoff theorem. The normalised near-pole cost is at most $y$. Thus the two terms left by the retained estimate, after bounding their coefficients by a fixed constant, cost at most
$$
 (x+y)y + 4(x+y)(x+2y)\le16(x^2+y).
$$
[RateMark.lean](../formal/RateMark.lean) proves the retained estimate from the stated deficit. [RateRaw.lean](../formal/RateRaw.lean) pairs each sign of the ordered comparison with the matching interaction lower estimate. [SquarePrice.lean](../formal/SquarePrice.lean) supplies all six ordinary squares at this scale. [RateResponse.lean](../formal/RateResponse.lean) combines them. No positive slope for the ordinary bubble is assumed. Pinned Lake builds and transitive axiom checks passed for these declarations. The mixed pinned disconnection and remote-hole deficit in `WindowRemainder` is proved next.

## 18. Paying both shifted losses on the lattice

[WindowRemainder.lean](../formal/WindowRemainder.lean), `actual_remainder`, now supplies the signed deficit in section 17. Put $R_i=\lfloor e^{T/2-iT^{1/100}}\rfloor$, $T=\log(1/t)$, $\beta=\beta_c-s$, $0<s\le t$ and $\log(1/s)\le 3T/2$. All spin factors in this section are at $\beta$. Write $B=B(t)$ for the ordinary spin bubble at $\beta_c-t$. There is one finite $K\ge0$, for all sufficiently small positive $t$, all such $s$, and all pairs of lattice sites $c,d$ with $|c-d|\ge R_{350}$. At every eligible mark $z$ for the cutoffs in [the interface](price-grid-interface.md), its signed deficit is at most
$$
 (T^{-2}+u)G(c-z)G(d-z)+K B^{-2}\,\text{lossWeight}(\beta,c,d,R_{400},z).
$$
Here for each $u>0$ the estimate holds on **all** sufficiently large finite free volumes, simultaneously at those marks, after fixing the temperatures and roots. [PinRadius.lean](../formal/PinRadius.lean) transfers this to `actual_lower`. The bound is one-sided. It is the missing sign for the total mass, after which two upper estimates for a test and its complement suffice.

### A mixed pin and a second moment

Translate to $z=0$, write $x=c-z$, $y=d-z$, and let $\nu_x$ be the finite two-current measure with terminals $x$ weighted by $1/G(x)$ and a free terminal weighted by $1/\chi$. Its total mass is at most one. Let $P$ be the whole sum component of zero. Set
$$
 H_y(v) = G(v)\left(2+\frac{G(v-y)}{G(y)}\right),\qquad
 Y_y(P)=\sum_{v\in P} H_y(v).
$$
[PinThree.lean](../formal/PinThree.lean) multiplies the mass for $v,w\in P$ by $G(x)$ and switches at zero. This gives three visits $0,v,w$ under a supplemented current from $x$ to a weighted endpoint. Summing that endpoint leaves six chains. In [PinChainBound.lean](../formal/PinChainBound.lean) the eligibility of $x$ gives $1/G(x)\le T^8(1+|x|)^2$. For a chain from $x$ to $0$ via the two marks, bound the squared distance by eight times the sum of the three squared leg lengths, with one added to each length before squaring. Infrared control absorbs the selected leg. The shorter chains reaching $0$ earlier require only the two-leg version. With $D_x(v)=G(v)+G(v-x)$, the resulting bound on $\nu_x(v,w\in P)$ is
$$
 6T^{10}[D_x(v)D_x(w)+D_x(v)G(w-v)+D_x(w)G(v-w)].
$$
This argument allows coincident visits. By [ObstacleKernel.lean](../formal/ObstacleKernel.lean), each leaf sum $\sum_v H_y(v)G(v-q)$ costs at most $T^{14}$ uniformly in $q$ and in the finite volume. Thus [PinTrioMoment.lean](../formal/PinTrioMoment.lean) gives $\int Y_y^2\,d\nu_x\le T^{40}$.

Write $U(P)$ for `localMark` at cutoffs $R_{430},R_{425}$ with the actual earlier holes. For a nonnegative exterior test $F\le Y_y$ depending on $P$ only outside $R_{390}$, [PinTrim.lean](../formal/PinTrim.lean) proves
$$
 \int U(P)F(P)\,d\nu_x\le
    \text{markPrice}\int F(P)\,d\nu_x+T^{-48}.
$$
Indeed [PinCovariance.lean](../formal/PinCovariance.lean) applies to $\min(F,T^{100})/T^{100}$ with error $T^{-150}$. The omitted contribution is at most $16\beta T^{40-100}$, paid before any division. The finite mark price tends to $w(\beta,R_{430},R_{425})$. [NarrowW.lean](../formal/NarrowW.lean) and [WindowMatching.lean](../formal/WindowMatching.lean) bound it in the limit by $C/B$.

### Two different mechanisms

1. Extend the disconnection detector at $R_{395}$ to the full graph, keeping the earlier holes inside $R_{385}$. [PinAveraged.lean](../formal/PinAveraged.lean) bounds this loss in $\nu_x$ mean by
   $C B^{-2}\sum_{|v|>R_{400}}G(v)H_y(v)+T^{-4}$.
   The first factor $1/B$ comes from a paired local reciprocal. The second comes from the mean of the earlier charge. [ObstaclePrice.lean](../formal/ObstaclePrice.lean) pays any nearby earlier hole by a convolution of the two shifted majorants, one additional infrared factor and the volume of the obstacle box.
2. Restore the earlier holes outside $R_{385}$. Before taking absolute bounds enlarge the omitted set only in the two positive side costs. Conditional on $P$, the set in those costs is $P\setminus\Lambda_{R_{385}}$. For $m=\lfloor e^{T/20}\rfloor$, $N=\lfloor e^{T/10}\rfloor$, keep only $|v|>R_{385}+N$ with the thresholds of [UniversalKeep.lean](../formal/UniversalKeep.lean). Then $Q_v=P\cap(v+\Lambda_m)$ is contained in the exterior set and the $N$-box at $v$ misses every earlier near hole. The reciprocal is tested against this *actual* $Q_v$ before averaging. [RemovalRow.lean](../formal/RemovalRow.lean) compares the opposite arm after its random near deletion and preserves the missing-endpoint mask. [RemovalSite.lean](../formal/RemovalSite.lean) bounds each retained term by
   $J H_y(v)[\text{earlyPinPrice}\,\text{singleInverse}(Q_v)+E]$
   with $J=\text{rootCost}(\beta_c/2)$ and $E=\text{firstError}(t)$ decreasing faster than every inverse power of $T$. The earlier graph uses $R_{425}$, the old detector $R_{430}$, the inner comparison $R_{428},R_{426}$ and the two pin windows $R_{420},R_{410}$. [RemovalFrame.lean](../formal/RemovalFrame.lean) supplies all these inputs before the sample is drawn. [RemovalPrice.lean](../formal/RemovalPrice.lean) bounds the raw discarded mass by $T^{-7}$ after summing both orientations and every possible incident root. A displaced weak leg is discarded with its corresponding shifted weight.

[RemovalSum.lean](../formal/RemovalSum.lean) and [RemovalBond.lean](../formal/RemovalBond.lean) sum the second estimate over the actual visits and integrate over the incident coupling. Let $F$ be the retained sum with weights $H_y(v)$ and reciprocal factors, as in [LeadingScore.lean](../formal/LeadingScore.lean). The integrated upper bound is
$$
  2J\,U(P)F(P)+32\beta[J E\,Y_y(P)+2\,\text{raw}(P)].
$$
[LeadingPrice.lean](../formal/LeadingPrice.lean) applies the trimmed covariance and the separate inverse estimate [RetainedPrice.lean](../formal/RetainedPrice.lean). [RemovalAverage.lean](../formal/RemovalAverage.lean) then gives an upper bound of
$C B^{-2}\sum_{|v|>R_{400}}H_x(v)H_y(v)+T^{-4}$
for the second loss in mean. The first loss fits this same envelope. [PinRemoval.lean](../formal/PinRemoval.lean) restores the factor $G(x)G(y)$, cancelling the shifted denominators before summation. The resulting product is bounded by four times the four-term loss weight. [PinRemainderWindow.lean](../formal/PinRemainderWindow.lean) transfers back to the arbitrary mark.

### Consequence independent of the recurrence

[PhysicalResponse.lean](../formal/PhysicalResponse.lean), `actual_response`, discharges both inputs in section 17. For all the above $t,s$, and all $a,b$ with $|a|,|b|,|a-b|\in[R_{350},2R_{350}]$, let $I$ be the ordinary normalised interaction and $J_W$ the normalised disconnection on the graph depleted by the earlier points of the rooted Palm component **outside** $R_{330}$. Then `actual_triple_defect` gives
$$
 \left|1-\mathbb E J_W-3I\right|\le
    C\left[(B(s)/B(t)-1)^2+B(t)^{-1/2}\right].
$$
This estimate keeps the same full star normalisation in every row. It uses neither an exchange of earlier and later deletion order nor a spatial limiting amplitude. These statements concern the specified physical windows. The small error in the proof of the temperature recurrence still requires choosing a mesh. The direct Lean checks, Lake builds and printed theorem types passed for `actual_lower`, `actual_remainder`, `actual_response` and `actual_triple_defect`. Their transitive axiom lists contained `propext`, `Classical.choice` and `Quot.sound`.
