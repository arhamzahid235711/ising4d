# Audit of the spatial and discrete implications through the susceptibility

This audit uses the labels of the source at `b8b55c9`. All temperature limits are taken in the free infinite-volume, zero-field, unit nearest-neighbour measure on $\mathbb Z^4$. The bounds below are uniform for all sufficiently small $t=\beta_c-\beta>0$, $T=\log(1/t)$. Random endpoints in a full arm from $a$ have law $G(a,x)/\chi$. A depleted arm uses the **same** weight $1/\chi$ and can have mass less than one. In formulas with $G(x)$ use the subcritical measure unless a superscript $\circ$ is present.

## Scope and findings

* The latest [bounded cut criterion](#a-bounded-cut-criterion-on-the-actual-lattice) obtains the positive spatial and bubble amplitudes from ordinary bounded tests. The Lean reduction supplies its own sharp-length, infrared and moment estimates. The remaining endpoint comparisons and the disconnection amplitude needed for the susceptibility are explicit hypotheses.
* I checked the differentiation, moment induction, matching and inversion in [endpoint.tex](../proofs/endpoint.tex) from `eq:TVwave` and [spatial.tex](../proofs/spatial.tex). The original route to the moment bounds uses additional local comparisons listed below. The separate [cosine argument](spatial-bridge.tex) removes the need for them at this stage. It also weakens the required estimate to a family of bounded tests. It gives a positive limiting spatial amplitude and explicit power errors **conditionally**.
* I checked the passage in [flow.tex](../proofs/flow.tex) from its stated inputs to the two scale changes, including the domains and errors in the short extensions, and from those scale changes to the continuous-temperature asymptotic. I did not find a coefficient or summability failure in these implications. The estimates on which they depend remain obligations, in particular the uniform switching estimates, inverse moment, retained survival and ordered loss bounds. The argument does not certify their hypotheses.
* I obtain a permissible exponent $\gamma/4$ for the discrete convergence and its interpolation, where $\gamma\in(0,1)$ is the fixed exponent in the scale changes. With the draft's spatial rate, $\min(\gamma/4,1/100)$ works in [thermal.tex](../proofs/thermal.tex). Only the limiting discrete implication is present in [Flow.lean](../formal/Flow.lean). See the exact premise map below.
* The second pass gives a conditional route using early endpoint domination (S1) and only the one-sided bounded cosine test (S2). This suffices for the qualitative spatial and bubble amplitudes. Two-sided control gives power errors. The proof explicitly orders the critical, Fourier and smoothing limits.
* The alternative scale argument below uses a mark retained through a second hit. It gives simultaneous-loss bounds of order $\theta^2$ from the first local inverse moment and the indicated geometric inputs. Together with the new lower bound on $Bg$, a fixed temperature mesh then gives the conditional bubble-time rate $99/200$. These refinements have separate proofs and premises from the original discrete implication.
* None of these implications establishes the susceptibility law without the indicated estimates. No bound from the field, mass, finer bubble, visit-correction or higher-order appendices is used. This is an internal mathematical check.

## Exact derivative and the endpoint requirement

Write $V=X-Y$ in the law $\mathbb Q_e$ of independent weighted arms from $0,e$, $e$ one of the eight signed coordinate directions. Let $A=A_\infty$ be disconnection in the sum, $q=\mathbb Q_e(A)$ independent of $e$. With $D=M_2/\chi^2$, $M_{2m}=\sum_x x_1^{2m}G(x)$ and $m_{2m}=M_{2m}/\chi$, the identity to use is

$$
\frac{d}{d\chi}\sum_v\phi(v)G(v)
=\frac{1}{8q}\sum_e \mathbb E_{\mathbb Q_e}[\phi(V)\mathbf1_A].
$$

For the derivation, differentiate $G(0,v)$ first. Each undirected bond gives two disconnection terms, one for each assignment of its ends to $0,v$. Write these as oriented bonds $(u,u+e)$ with $u$ paired to $0$. Translating $u$ to zero yields $X=-u,\ Y=v-u$, so $v=Y-X$. The change of variables $(u,v)\leftrightarrow(X,Y)$ is bijective at fixed $e$. Inversion and averaging over $e$ yield the stated sign even for noneven $\phi$. Summing the two free terminals with the unweighted disconnection mass gives $\chi^2$ times expectation in $\mathbb Q_e$. Divide by $\partial_\beta\chi=8q\chi^2$. For bounded $\phi$ and each fixed polynomial moment, compact subcritical intervals have a summable majorant from the two products in `eq:bondrule` at the upper temperature parameter $\beta$, by exponential decay. This justifies the infinite-volume differentiation and the weighted sums. Strict positivity of $q$ for $\beta$ sufficiently close to $\beta_c$ follows from `eq:ag-bound` and $B/\chi\to0$. Hence $\chi$ is an admissible coordinate. The preliminary bounds give $\log\chi=T+O(\log T)$ and $q\gtrsim1/T$.

The required covariance in the draft is the signed mass $\mathbb Q_e(V\in\cdot,A)-q\mathbb Q_e(V\in\cdot)$, in the norm dual to tests of modulus at most one. `eq:TVwave` bounds its norm by $C q (H/T)^2$, where $T/2=j+400H$ and $H=j^{1/100}$. It extends to all eight directions by lattice symmetry. A bound only on the event probability, or separate control of the $X$ and $Y$ marginals, would not give this.

### The draft's moment argument, with the required error scales

Here are the extra inputs used in `eq:m2first`. Set $\eta=H/T\asymp T^{-0.99}$. In the original law let $s=r_{-4}$, $R=r_{95}$, $E=A_s$, $D_1=E\setminus A_R$, where $r_i=\exp(j+iH)$. Then $\mathbb Q_e(E)=p_1=q(1+O(\eta))$ by `eq:qnarrow` and $\mathbb Q_e(D_1)\le p_1-q\lesssim q\eta$. The exterior event $O$ is that of `lem:detect` with $m=r_{80},l=r_{85},M=r_{90},R=r_{95}$. Up to a negligible event, $A_R\setminus A\subset O$. The second law starts at $a=-b=\lfloor r_{50}\rfloor e_2$. The proof needs the upper signed-mass comparison `eq:plusend` there, with $h(a,b)\lesssim\eta$ from `eq:sharpconv` and `eq:wupper`. All failures called negligible in this audit cost $O_A(T^{-A})$ for every fixed $A$.

The unrestricted law has $V=Z-Z'-e$ with $Z,Z'$ independent of law $G/\chi$. At the second pair of roots replace the bounded shift by $a-b$, still $o(\sqrt\chi)$ by the gap. The bound $\mathbb P(|Z|\le c\sqrt\chi)\lesssim c^2$ implies $m_2\gtrsim\chi$. The sharp-length estimate gives $L_*^2\lesssim \chi T$. Outside $\|V\|_2>T^{102}\sqrt{m_2}$ the polynomially weighted mass of any fixed power of $\|V\|_2/\sqrt{m_2}$ is negligible by summing the exponential tail. Inside, that power has only polynomial cost. This is why **negligible** TV errors and negligible exceptional probabilities can be used at this point with those powers. The $q\eta^2$ error is not in that class.

For the upper moment derivative replace $A$ by $E$. Factor the test $E$ from the endpoints by `eq:bettercov` using inner cutoff $r_{-4}$ and exterior $r_{150}$. For the lower derivative subtract $D_1$ and $E\cap O$, allowing overcounting. Factor $D_1$ at $r_{95}$ from the endpoints at $r_{150}$. For $E\cap O$ factor $E$ from the joint test of $O$ and the endpoints using inner $r_{-4}$ and exterior $r_{79}$. Then move the roots to $a,b$ by `eq:rootmove` with inner $r_{51}$ and exterior $r_{79}$. Endpoint data are visible there outside the negligible event of a terminal within the cutoff plus two. Each invocation uses the full graph, the terminal $*$ and a logarithmic gap at least $cH$ with fixed parameters. The largest cutoff is below $\rho_2$ by a logarithmic gap $\ge 150H-4\log T$. The cutoffs may be shifted one lattice step away from the supports. All errors are negligible even after the polynomial truncation, the finite number of telescoping products and division by $q$.

By detection, $O$ in the second law implies connection outside another negligible event. The positive part in `eq:plusend` is dominated by the unrestricted second law, so the one-sided second moment comparison after truncation costs at most $2h(a,b)m_2+\mathcal E m_2$. Multiplying back by $p_1$ preserves the survival cost. Since $\mathbb E_{\mathbb Q_e} V_1^2=2m_2+(e_1)^2$ with $e_1$ the first coordinate, this proves $dM_2/d\chi=(2+O(\eta))m_2$ under the specified comparisons.

For each fixed $k>1$, the upper bound by $E$ alone, followed by independence in the unrestricted terminal law, gives

$$
\frac{dM_{2k}}{d\chi}
 \le (2+O(\eta))m_{2k}+C_k m_2^k.
$$

The only terms with the largest moment are $Z_1^{2k}$ and $(Z_1')^{2k}$. All odd terminal powers vanish, all other products are bounded by the earlier induction hypotheses including the unit shift. As $d\log m_2/d\log\chi=1+O(\eta)$, the ratio $R_k=m_{2k}/m_2^k$ satisfies $dR_k/d\log\chi\le -(k-1)R_k/2+C_k$ on a tail. Integrating yields `eq:unifmom`, including the power $16$ needed next.

For the signed mass in `eq:TVwave`, its variation is bounded by $(1+q)$ times the unrestricted difference law. The $L^8$ norm of $\|V\|_2^2/m_2$ against this majorant is bounded. Hölder then gives the bound $C(q\eta^2)^{7/8}$ on the covariance of any test bounded by $\|V\|_2^2/m_2$. Relative to $q$ the exponent is $1/8-0.99\cdot7/4=-1.6075<-3/2$. Consequently

$$
\frac{d\log D}{d\log\chi}=\frac{1}{4m_2}+O(T^{-3/2}).
$$

The $1/4$ comes from the eight-direction average of $(e_1)^2$. The integral of this absolute bound from $\log\chi$ to infinity is $O(T^{-1/2})$, since $m_2\gtrsim\chi$ and $T\sim\log\chi$. Finiteness of the limiting logarithm gives $D_*>0$ and $D=D_*+O(T^{-1/2})$.

### A weaker sufficient hypothesis, independent of the moment comparison above

The [separate proof](spatial-bridge.tex) only requires

$$
\sup_{\|k\|_2\le T/\sqrt\chi}
 \left|\frac{1}{8q}\sum_e
     \operatorname{Cov}_{\mathbb Q_e}(\cos(k\cdot V),\mathbf 1_A)\right|
 \le C T^{-1-\delta}
$$

for some $0<\delta\le1$. With this premise the sharp-length shell bound $(L_*^2/\chi)^{m+1}\lesssim_m T M_{2m}/\chi^{m+1}$ controls the tail after a smooth cutoff. The higher-moment drift gives bounded $D$ and $M_{2m}/\chi^{m+1}$, and $D-D_*=O_\epsilon(T^{-\delta+\epsilon})$ for every $0<\epsilon<\delta$. This also yields the critical inverse-square amplitude and $B/T$ with exponent $\delta/20$. Under the full `eq:TVwave`, the same cutoff strengthens the weighted covariance to $O_\epsilon(qT^{-1.98+\epsilon})$. This conditional implication does not justify a first-order error $O(q H/T)$, which is neither covered by the hypothesis nor absolutely integrable after division by $q$ in $\log\chi$ time.

## Uniform inversion in the draft

For fixed $k$ let $u=\|k\|_2^2>0$, $C=\widehat G(k)$, $c(k)=\tfrac14\sum_{i=1}^4\cos k_i$. The independent difference has averaged cosine $c(k)(C/\chi)^2$. The derivative identity gives the error in `eq:FourierODE` first by `eq:TVwave`, then by applying `eq:weightedTV` to the cosine minus one and using $m_2\lesssim\chi$. The error is $O(\min(T^{-1.98},T^{-3/2}u\chi))$, uniformly. At $J=\log(1/u)$, $s=u\chi\in[J^{-1/4},J^{3/2}]$, the preliminary bounds alone yield $T\sim J$ uniformly. With $y=u C$, the equality $y'=\partial_\chi C$ is at fixed $k$. Taylor's fourth-order remainder, the moment bound and coordinate symmetries give $y=s(1-Ds/2+O(s^2))$ for small $s$. Thus $1/y-1/s=D_*/2+O(J^{-1/4})$ at the left endpoint. For a fixed sufficiently small $s_1>0$, $y\ge s/2$ up to $s_1$. Beyond it $y'\ge-CJ^{-1.98}$ since $c(k)\ge0$, so the possible drop is $O(J^{-0.48})$, proving $y\gtrsim\min(1,s)$. The derivative error of $1/y-1/s$ integrates to

$$
 O(uJ^{1/4}+J^{-3/2}\log J+J^{-0.48}).
$$

This proves `eq:match`. Substitution $s=\|p\|_2^2$ gives the fixed-$p$ limit. The $p=0$ assertion is exact. In fact the $T^{-1.98}$ term alone suffices on this interval since the integral of $s^{-2}$ from $J^{-1/4}$ to $1$ is $O(J^{1/4})$.

For $R=\|x\|_2$, $N=\log R$, choose $\chi=R^2N^{5/4}$ by strict increase and divergence. Then $T\sim2N$ and $tR^2\lesssim N^{-1/4}$, requiring no logarithmic susceptibility exponent. The convolution bound in `eq:logconv` is valid by bounding the nonsingular leg in a small ball at each pole, using the inverse-square bound on both legs on the other shells up to $\sqrt\chi$, then bounding one leg by $C/\chi$ and summing the other. At $\beta_c-at$, $0<a\le1$, the preliminary upper bound and $1/t\le8\chi(\beta_c-t)$ make the logarithm $O(1+\log N+|\log a|)$. Integration yields the error $O(N^{-1/4}(1+\log N))$ in $R^2G$ on this annulus.

Smooth at scale $1/M$ in rescaled coordinates, $M=N^{1/100}$. Since $|x|\ge R/2$, the gradient bound applies for $R/M$ displacements once $M$ is large. The normalising Riemann sum error is $O(M/R)$, using support volume $O(M^{-4})$ and gradient $O(M^5)$. Fourier inversion of the smooth test at subcritical temperature is absolutely summable against $G$. The kernel $\widehat G(p/R)$ is periodic on the entire integral. The four frequency costs are

| Euclidean frequency | Estimate |
|---|---|
| $\|p\|_2<M^{-1}$ | Both kernels bounded by $C/\|p\|_2^2$, cost $O(M^{-2})$. |
| $M^{-1}\le\|p\|_2\le M^2$ | $J\sim2N$ and $N^{1.23}\le s\le N^{1.29}$, inside the matching interval. Kernel $2/(D_*\|p\|_2^2)$ up to relative $O(N^{-1/4})$, integrated error $O(N^{-1/4}M^4)$. |
| $M^2<\|p\|_2\le\pi R$ | Infrared bound and smooth-test decay $(1+\|p\|_2/M)^{-l}$ give $O(M^{4-l})$. |
| $\|p\|_2>\pi R$ | Use $\chi/R^2=N^{5/4}$ for the periodic kernel, giving $O(N^{5/4} M^l R^{4-l})$. The continuum tail has the stronger inverse-square bound. |

Taking $l=8$ suffices. The continuum transform convention gives $(4\pi^2\|v\|_2^2)^{-1}$ for the inverse of $\|p\|_2^{-2}$ by integration of the heat kernel. Its average can be replaced by the value on the unit sphere to cost $O(M^{-1})$. The resulting $G^\circ$ coefficient is $1/(2\pi^2D_*)$. Squared and summed, the shell area $2\pi^2$ gives $2b_*$ per logarithmic radius with $b_*=(4\pi^2D_*^2)^{-1}$. Unit variations of $\|x\|_2^{-4}$ are summable off zero. Changing to the cube costs $O(1)$, and integrating the power error gives $O((\log R)^{1-1/100})$. For $R=t^{-1/2}T^{-100}$, $B_R^\circ-B_R\lesssim tTR^2$, and $B-B_R=O(\log T)$ by the dyadic upper bound to $\sqrt\chi$ and $C\chi/\chi$ beyond. Hence the coefficient per $T$ is $b_*$, with power $1/100$. This derivation is independent of the later visit bubble comparison.

## Second pass through the endpoint and spatial claims

This part records a second attempt to break the argument, including the implications that would survive loss of the quoted rates. The alternatives in this section are conditional deductions. They do not assume the susceptibility exponent or the existence of the spatial amplitude. They use the established spin estimates listed in the paper and the exact weighted derivative above. The endpoint comparisons themselves still require the current estimates.

### Where the endpoint errors are spent

Take $j+400H=T/2$, $H=j^{1/100}$, $\eta=H/T\asymp T^{-0.99}$, and $r_i=\exp(j+iH)$. Set $s=r_{-4}$. All finite test radii below lie below $\rho_2$ by a logarithmic gap at least $249H$ for large $j$, except for the explicit upper range of the deterministic legs. Use fixed gap exponent $1/100$ and any sufficiently small fixed lower-gap coefficient in the annulus estimates. The near and exterior tests always use disjoint edges. A negligible error means $O_A(T^{-A})$ for each fixed $A$. The initial laws are two independent single currents with terminal weight $1/\chi$ from each root. Call the two laws $1$ and $2$, with roots $(0,e)$ and $(a,b)$ respectively, where $a=-b=\lfloor r_{50}\rfloor e_2$. Take $p_1=q_s$, $p_2=1$, $E_1=A_s$, $E_2$ the whole space, $D_i=E_i\setminus A_{r_{95}}$. The letter $D_i$ in this ledger denotes events.

| Comparison | Radii, domains and weights | Test, multiplier and issue checked |
|---|---|---|
| Early survival in law 1 | Use the no-holes, no-bond-integral part of the disconnection price with $l_1=r_{-8}$, $s_1=s$, $s_2=l_2=\infty$, full graph, two stars. The earlier scale is $j'=j-70H$, $s'=\exp(j'-4(j')^{1/100})$. | $0\le p_1-q\le C\eta q_{s'}+\mathcal E$. Iterate three times at these same temperatures, since each preceding logarithmic shell interval adds $O(H)$ shells. $q\gtrsim T^{-1}$ absorbs $\eta^3$ and the errors into $O(\eta q)$. No critical transfer or limiting arm is used. |
| Early test against endpoint label | Full graph, inner $n=2r$, outer $N=r_6$. Read each endpoint beyond $N+2$ as the unique odd vertex of that current there. | Cost $O((N+3)^2/\chi)$ per label. The product of the inner event and a bounded function of both labels is covered by full near-mixing. Division by $q$ costs at most $CT$. This is the only endpoint separation needed for the single-test reduction below. |
| Far encounter upper comparison | See [the weighted-label proof](averaged-endpoint.tex). In coordinates centred at the common mark $z$, impose length $[r_{20},t^{-1/2}T^{100}]$ and lower threshold $j^{-M}\langle\cdot\rangle^{-2}$ only on $a-z,b-z$. Fix the earlier holes, the incident direction and the common bond strength. Restore holes beyond $r$ for the nonnegative local test at $s$, using the partition gap to $r-2$. Contact gap at $2r,r_6$, inner reductions only. Localise $P$ inside $r$ to $r_2$, then use the full gap at $r_2,r_6$. | Test $0\le f(X-Y)\le1$ with the unused endpoint label fixed in the first comparison. The two contacts keep normalisers $G(z,b),\chi$, the arms forming $P$ keep $G(z,a),\chi$. Each exterior star starts at $z$. Its difference law uses exactly $Z-Z'$. Each error multiplies at most $16\beta_c$ and $\sum_zG(a,z)G(b,z)\le B$. No independence of the marked charge from both labels is assumed. |
| Far encounter lower comparison | Same two deterministic legs, separated by at least $r_{30}$, one per pair. Begin with holes up to $r$ about $z$, local disconnection at $s$. Extend to infinity with $l_1=r_{-8}$ and add earlier holes beyond $r$. | Use the lower comparison only for $f=1$. Each step keeps $w_{j'}(t)/B\lesssim B^{-2}$. After the two denominators cancel, the summed prices cost at most $C B^{-2}(B\eta)^2$. The outer sum uses $|v-z|>r_{-8}$. In the inner convolution either one untranslated leg is at least $r_{20}$ or both end arguments equal $v$ and the poles are separated. This controls the missing mass, which cannot be obtained from an upper comparison alone. |
| Detector in both laws | $O$ uses $m,l,M,R=r_{80},r_{85},r_{90},r_{95}$. $O'$ restricts the arms **and the connector** to $\Lambda_{R'}$. The second detector $O''$ uses $m',l',M',R'=r_{110},r_{115},r_{120},r_{125}$. Full graph, two stars. | Terminals inside $4R'$ cost $O((R')^2/\chi)$. On the good events any crossing of the middle annulus is joined there to a single source component, which connects to its own root inside $\Lambda_{R'}$. On $(O')^c$ each component of the sum restricted to $m\le|v|\le R'$ has at most one colour label. An excursion reaching $R'$ with different labels at its ends gives two new single arms from $m'$ to $l'$ joined outside $m'-1$. One such excursion is forced by the first and last labels. This shows $(O\setminus O')\setminus O''$ is negligible without assuming uniqueness of a crossing. |
| Cost of the discarded part of $D_i$ | $D_i$ is an inner test on $\Lambda_R$. Separate it from $O''$ at $n=R$, $N=r_{105}$. For the outer law alone move both roots to $0$ using $n=r_{60}$, $N=r_{105}$, then to $a,b$ by the same comparison. | A witnessing single arm off its source component is negligible by the neutral crossing bound. Thus $\Pr_i(O'')\lesssim\eta$ by the encounter upper bound and $\Pr_i(D_i)\lesssim p_i\eta$. Only their product, up to the joint mixing error, gives $\Pr_i(D_i\cap O'')\lesssim p_i\eta^2$. Marginal control does not justify this step. |
| Remaining covariance | Separate $D_i\cap(O')^c$ inside $R'$ from the labels at $N=r_{150}$. In the other term separate $E_i$ from the joint exterior label and $O$ test at $n=2r$, $N=r_{70}$. Compare exterior laws at $r_{60},r_{70}$ through roots $0,0$. | Each indicator and bounded test has norm at most one. Moving the roots works for the full joint exterior test because $O$ has no explicit root dependence. Thus the covariance in each law is $-p_i\operatorname{Cov}_i(f,\mathbf1_O)+O(p_i\eta^2)$. In law 2 the encounter comparison and the unrestricted difference comparison give $O(\eta^2)$. Returning to law 1 retains $p_1\asymp q$. All negligible errors remain negligible after division by $p_1$. |

The upper comparison is available at the actual $w_j(t)$, with the same-temperature bound $w_{j'}(t)\lesssim1/B$ on the lower comparison. In particular the endpoint proof on this narrow scale does not require the comparison to $w(j)$. It can use the [exterior proof of the change of cutoff](exterior-price.tex). For the latter proof the hit in the annulus is essential. Replacing it by any hit of the two source components somewhere in the lattice would destroy the short-shell estimate.

**Errata and scope.** The sentence extending the upper comparison to four deterministic terminals in the draft is unnecessary for the weighted-label argument. The restriction on the sign of the test in the restoration step is essential. The law of one endpoint as seen from the exterior can be used only after the nearby endpoint mass has been bounded. In the two-detector argument $O'$ must include a restriction on the connector in the sum. The proof of the first detector requires the path to its assigned root in its *single* colour. The moment identity involves the average over all eight orientations. These are specifications of the uses of the lemmas. I found no contradiction in the ensuing covariance, differentiation or spatial inversion under these specifications.

### What a single bounded test can prove

Here is a reduction with fewer endpoint premises on the narrow temperature range. Use $z=\log\chi$, $V=X-Y$, and define positive probability measures and their difference by

$$
 \mu=\tfrac18\sum_e q^{-1}\mathbb Q_e(V\in\cdot,A_\infty),
 \qquad \rho=\tfrac18\sum_e \mathbb Q_e(V\in\cdot),
 \qquad \nu=\mu-\rho.
$$

In this section only, $\mu$ denotes the conditional difference law and $\rho$ the unrestricted one. The temperature is always the one corresponding to $\chi=e^z$. The early survival and endpoint separation in the first two rows above give

$$
  \mu(f)\le(1+C\eta)\rho(f)+\mathcal E
              \qquad(0\le f\le1). \tag{S1}
$$

Indeed $A_\infty\subset A_s$, and the early event has probability $p_1=q(1+O(\eta))$. In particular $\|\nu\|\lesssim\eta$ since $\nu$ has total mass zero. The positive part satisfies $\nu_+(f)\le C\eta\rho(f)+\mathcal E$ for nonnegative bounded $f\le1$, by restricting to the sites of positive signed mass. The negative part satisfies $\nu_-\le\rho$. For nonnegative tests with fixed polynomial growth in $\|v\|_2/\sqrt\chi$ the upper comparisons remain true, with a negligible additive error, by truncation at $\|v\|_2=T^2\sqrt\chi$. Here the pointwise bound $\mu\le q^{-1}\rho\lesssim T\rho$ and the sharp exponential bound with $L_*\lesssim T\sqrt\chi$ give a tail smaller than each inverse power of $T$. In particular (S1) makes no claim of pointwise domination by a constant times $\rho$.

Set $k_T=T^{-1/6}/\sqrt{m_2}$, where $m_2=\sum_v v_1^2G(v)/\chi$ at the current temperature. In addition to (S1), it suffices for a qualitative positive amplitude to have the **one-sided** estimate

$$
          \nu\big(\cos(k_T v_1)\big)\ge -C T^{-1.98}. \tag{S2}
$$

It suffices that this hold for every sufficiently large $z$, with the same $C$. There is no test of an unknown limiting amplitude in (S2). In particular the cosine estimate in [the spatial bridge](spatial-bridge.tex) with $\delta=0.98$ implies (S2), since $m_2\gtrsim\chi$.

To prove this let $U_n=M_{2n}/\chi^{n+1}$, $U_1=D$, $D^\uparrow(z)=\max(1,\sup_{z_0\le y\le z}D(y))$. We have $D\gtrsim1$ by the inverse-square upper bound and $\Pr(\|Z\|_\infty\le c\sqrt\chi)\le C c^2$. The exact derivative gives

$$
 D'=\frac{1}{4\chi}+\nu(v_1^2/\chi),
 \qquad
 U_n'=-(n+1)U_n+\mu(v_1^{2n}/\chi^n),
$$

where primes here are in $z$. The unrestricted fourth moment is $2U_2+6D^2+3D/\chi+1/(4\chi^2)$ in these units. By (S1), for large $z$,

$$
 U_2'\le-\tfrac12 U_2+C(1+D^2),\qquad
 U_2(z)\lesssim1+(D^\uparrow(z))^2.
$$

Use $0\le x^2-2(1-\cos x)\le x^4/12$ for all real $x$. Thus

$$
 v_1^2/\chi=2T^{1/3}D(1-\cos(k_Tv_1))+R_T(v),
 \qquad 0\le R_T(v)\le C T^{-1/3}D^{-1}v_1^4/\chi^2.
$$

Constants integrate to zero against $\nu$. The sign in (S2) therefore gives an **upper** bound on $D'$. The remainder needs only $\nu_+$ for this direction. Altogether,

$$
 D'\le C T^{-1.98+1/3}D
     +C T^{-0.99-1/3} D^{-1}\big(1+(D^\uparrow)^2\big)
     +C/\chi+\mathcal E.
$$

Where $D=D^\uparrow$, this is at most $C T^{-1.3}D^\uparrow$. On each compact interval $D$ is continuously differentiable, so its running maximum is locally absolutely continuous. It is constant locally away from contact with $D$, and its derivative at contact is at most the positive part of $D'$ wherever both derivatives exist. Integration of the bound for $\log D^\uparrow$ gives a finite upper bound since $T\sim z$. Now the same displayed inequality bounds $(D')_+$ everywhere by $C T^{-1.3}$. The lower bound on $D$ implies $\int_{z_0}^\infty(D')_-<\infty$ as well, by integration on each finite interval. Consequently $D\to D_*\in(0,\infty)$. This argument gives a rate for a possible increase from the current value, but no rate for a future decrease.

**Quantitative variants.** With $D$ bounded, all fixed $U_n$ are bounded by induction in the moment equation using (S1). The coefficient of $U_n$ in the resulting upper derivative is $-(n+1)+2(1+O(\eta))\le-(n-1)/2$ for $n\ge2$ on a tail. Every term with lower moments is bounded. For $l=2,3$, Hölder with $\|\nu_-\|\lesssim\eta$ and $\nu_-\le\rho$ yields

$$
        \int (v_1^2/\chi)^l\,d|\nu|
              \lesssim \eta^{1-l/24}.
$$

The positive part uses the corresponding test in (S1). This use of moments through order $48$ comes after bounding $D$. If (S2) is two-sided, the previous Taylor remainder now costs $O(T^{-1/3-0.99(1-2/24)})$. Hence $|D'|\lesssim T^{-1.2}$ and $D-D_*=O(T^{-1/5})$. If one also has the same two-sided bound at $2k_T$, replace $2(1-\cos x)$ by

$$
 \Theta(x)=\tfrac83(1-\cos x)-\tfrac16(1-\cos 2x)
           =4\sin^2(x/2)+\tfrac43\sin^4(x/2).
$$

The remainder $x^2-\Theta(x)$ is nonnegative since $\arcsin u\ge u+u^3/6$ for $0\le u\le1$ and $\arcsin|\sin(x/2)|\le|x|/2$. It is bounded by $C\min(x^4,|x|^6)$ by Taylor's inequality and the estimate for $|x|\ge1$. Thus one can also assume only $|\nu(\Theta(k_Tv_1))|\le C T^{-1.98}$. Its upper bound first gives bounded $D$ by the same fourth-moment argument. For the full derivative the sixth-order error costs $O(T^{-2/3-0.99(1-3/24)})$. The exponent exceeds $3/2$, giving the draft's $|D'|\lesssim T^{-3/2}$ and $D-D_*=O(T^{-1/2})$.

These claims concern $D$. The stronger variation estimate against **all** quadratically growing tests in the original proof needs its own endpoint control. In particular a lower bound of order $-\eta$ instead of (S2) gives no integrable bound here. Convergence of the signed integral of $\nu(v_1^2/m_2)$ in $z$ would be an equivalent formulation of convergence of $\log D$, since the extra term $1/(4m_2)$ is integrable. I have not used that integral as an independent input.

### From a positive limit to the two spatial conclusions under (S1)

First fix $0<s_0<s_1<\infty$. At $u=\|k\|_2^2$, $J=\log(1/u)$ and $s=u\chi$, the equation for $y=u\widehat G(k)$ on this interval has error $O(J^{-0.99})$ by (S1). The data at small fixed $s_0$ give $1/y(s_0)-1/s_0=D_*/2+O(s_0)+o(1)$ as $J\to\infty$, by bounded $U_2$ and convergence of $D$. Here and below $k$ remains fixed as $\chi$ varies along a given interval. For $s_0$ small enough $y(s_0)\ge s_0/2$ and $y'\ge-CJ^{-0.99}$. Thus $y$ stays positive uniformly for this fixed interval. Integrating the error in $1/y-1/s$ first at fixed $s_0,s_1$, then sending $s_0$ to zero, proves the mass Fourier limit at every fixed $p$. This uses $s=\|p\|_2^2$ and $p=0$ is immediate.

**Bubble alone.** The derivative is $dB/dz=2\chi\sum_v G(v)\mu(v)$, with exchange of summation justified by the two-product bound on compact subcritical intervals. The unrestricted kernel satisfies

$$
 \rho(v)\lesssim\chi^{-2}\big(1+\log_+(\chi/\langle v\rangle^2)\big).
$$

This is the two-pole convolution estimate in [the spectral calculation](spectral-bubble.tex). In particular, for $1\le h\le\sqrt\chi$,

$$
 \chi\sum_{|v|\le h} G(v)\rho(v)
       \lesssim (h^2/\chi)(1+\log(\chi/h^2)).
$$

For $\nu_+$, first use $|\nu|\le C T\rho$ up to $h=\sqrt\chi/T^2$, which costs $O(T^{-3}\log T)$. Beyond $h$, $\chi G(v)\lesssim T^4$ so (S1) costs $O(\eta)+\mathcal E$, using $\chi\sum_v G(v)\rho(v)\lesssim1$ by the last display and the pointwise bound outside $\sqrt\chi$. For $\nu_-$ use $\nu_-\le\rho$ up to $h^2=\chi\sqrt{\eta/\log T}$, then use $\|\nu_-\|\lesssim\eta$ with $\sup_{|v|>h}\chi G(v)\lesssim\chi/h^2$. The total error is $O(\sqrt{\eta\log T})$. Hence

$$
 \frac{dB}{dz}
 =2\int_{[-\pi\sqrt\chi,\pi\sqrt\chi]^4}
        c(p/\sqrt\chi)\left(\frac{\widehat G(p/\sqrt\chi)}{\chi}\right)^3
                   \frac{dp}{(2\pi)^4}
       +O(\sqrt{\eta\log T}).
$$

The absolute integrand extended by zero has the integrable majorant $C\min(1,\|p\|_2^{-6})$. Fixed-frequency convergence and the radial integral give $b_*=1/(4\pi^2D_*^2)$ as the limit. Since $z\sim T$, integration proves $B/T\to b_*$. This route to the susceptibility amplitude uses no pointwise spatial inversion.

For a rate let $D-D_*=O(T^{-\lambda})$ and $a=\min(\lambda,0.495)$. The preceding Fourier comparison extends to $\frac12 J^{-a}\le s\le 2J^a$, with error $O(J^{-a})$ in $1/y-1/s-D_*/2$. Indeed on the small-$s$ part $y\ge s/2$ by Taylor. Beyond a fixed small $s$ the decrease is $O(J^{a-0.99})=o(1)$. Integrating the difference of reciprocal derivatives costs $O(uJ^a+J^{a-0.99})$, which fits. On $T^{-a}\le\|p\|_2^2\le T^a$ this gives the cubic integral up to $O(T^{-a})$, including the error in $c(p/\sqrt\chi)$. The two tails cost $O(T^{-2a})$ and $O(T^{-a})$ by the same majorant. Thus the relative bubble error is $O(T^{-a}+T^{-0.495}\sqrt{\log T})$. For the one-sided (S2) alone this power estimate is unavailable.

**Critical spin amplitude.** A fixed-$p$ limit alone does not justify taking the mass to zero. Under (S1) one can perform this step at a smooth spatial test by integrating $\partial_\chi G=\mu$. Let $R=\|x\|_2\to\infty$, $N=\log R$ and take the same nonnegative $\varphi(v)=M^4\psi(M(v-x/R))$ as in the draft, initially with fixed $M\ge4$. Write

$$
 L_R(X)=R^{-2}\sum_v G_{\chi=X}(v)\varphi(v/R)
$$

and $L_R(\infty)$ for its free critical value. For $2\le W\le N^3$,

$$
 0\le L_R(\infty)-L_R(W R^2)
 \lesssim \frac{1+\log W}{W}+\frac{\log N}{N^2}+\mathcal E. \tag{S3}
$$

Indeed for $X\ge WR^2$, $\rho_X(\varphi(\cdot/R))\lesssim R^4 X^{-2}(1+\log(X/R^2))$. The support is at distances comparable to $R$ and $\sum_v\varphi(v/R)\lesssim R^4$. The derivative on $X/R^2\in[W,N^3]$ is bounded by twice this expression times $R^{-2}$ plus the (S1) error $O_A(R^{-2}M^4 N^{-A})$. Summing the errors by integration costs $O_A(M^4N^{3-A})$, negligible also for $M=N^{1/100}$. For $u=X/R^2>N^3$ use $\mu_X\lesssim(\log X)\rho_X$. This costs at most

$$
 C\int_{N^3}^\infty (2N+\log u)(1+\log u)\,\frac{du}{u^2}
       \lesssim N^{-2}\log N.
$$

This last split prevents integrating a merely logarithmically small absolute error over an infinite temperature parameter range.

At fixed $W,M$, let $R$ tend to infinity first. Fourier inversion of the smooth test uses $R^{-2}\widehat G(p/R)$ with $\chi=WR^2$. It converges pointwise to $W/(1+D_*W\|p\|_2^2/2)$ and is bounded by $W$. The rapidly decreasing Fourier transform of the test permits integration, uniformly in the direction $x/R$ since its phase has modulus one. Next send $W\to\infty$. The limiting kernel is bounded by $2/(D_*\|p\|_2^2)$, locally integrable in four dimensions, and (S3) tends to zero. Last send $M\to\infty$ using the spatial gradient estimate for $G^\circ$ to replace $L_R(\infty)$ by $R^2G^\circ(x)$ at cost $O(1/M)+O(M/R)$. The inverse continuum transform then gives $R^2G^\circ(x)\to1/(2\pi^2D_*)$ uniformly in direction. There is no interchange of an unbounded $W$ with a fixed-frequency convergence statement.

With $\lambda\ge1/5$ use $W=N^{1/10}$ and $M=N^{1/100}$. On $M^{-1}\le\|p\|_2\le M^2$, $s=W\|p\|_2^2$ lies between $N^{0.08}$ and $N^{0.14}$, in the preceding quantitative matching interval. The relative error to the massless kernel is $O(N^{-0.08})$, integrating to $O(N^{-0.04})$. The low and high tails are bounded as in the inversion table, with $W$ replacing $N^{5/4}$ outside $\pi R$. Together with (S3) this recovers the draft power $1/100$. Summing the squared result gives the corresponding critical bubble estimate, or compare to the subcritical bubble at $T/2=j+400H$ using the collar bounds.

### Which implications require which estimates

* For the scalar susceptibility amplitude after the [comparison in bubble time](pre-spatial.tex), (S1) and the one-sided scalar (S2) suffice by the derivative of the bubble. This is the weakest sufficient additional endpoint test identified in this audit **when the early survival and mixing estimates are available**. The same two conditions also give qualitative pointwise spatial matching by (S3).
* Two-sided control of the one cosine in (S2) gives a positive power in the same implications. Two cosines or the one bounded test $\Theta$ give the original rate for $D$ as well. No arbitrary growing test follows solely from knowing a bounded test.
* If the independent early survival comparison is unavailable, [the cosine bridge](spatial-bridge.tex) derives the moment bounds from the sharp-length shell and a shrinking ball of frequencies. [The direct cosine bubble calculation](cosine-bubble.tex) then avoids pointwise spatial inversion. These are alternatives with different hypotheses. A cosine defect at one frequency without (S1) does not supply the same derivative bound in the present argument.
* If neither type of estimate is proved, the fixed-mesh argument in [thermal-mesh.tex](thermal-mesh.tex) still gives the conditional bubble-time consequences under its own hypotheses. No limit for $B/T$, no pointwise spatial amplitude and no positive amplitude in temperature follow here from that argument alone.

## Flow comparison ledger

Here $j$ is large, $H=j^{1/100}$, $r_i=e^{j+iH}$, $r=r_0$, $j+300H\le T/2\le 2j$, $b_j=B_r^\circ$, $\Delta=B-b_j$, $\tau=(B-B_r+H)/B$ and $p_j=w(j)\Delta$. Throughout this part the draft has already obtained $B\asymp b_j\asymp j\asymp T$ and the critical shell lower bound from §14. Write $\mathcal E$ for errors smaller than each fixed inverse power of $j$. The extrema of the radii below can be shifted by a bounded number of lattice steps. The largest $r_{100}$ is strictly below $\rho_2$ by a logarithmic gap $\ge 200H-4\log T$. All uses of `thm:gap` and `thm:nearmix` have exponent parameter $1/100$ and a fixed lower-gap constant. For gaps in a power of $r$ one can instead use a fixed positive fraction of $j$ as log gap.

### From the exterior test to actual disconnection

Use $a=-b=\lfloor r_{50}\rfloor e_2$, $O$ as above. Write $W=P_{<0}\setminus\Lambda_{r_{70}}$ for $P\sim\mu_0$ or take $W=\varnothing$. The graph is $W^c$, and both terminals have weight $1/\chi$. It is important that the exterior test has no explicit dependence on the two starting sites. `lem:detect` gives both inequalities comparing $\mathcal W^{a*,b*}_{W^c}(O^c)$ and the global $J_{W^c}$, up to $\mathcal E$ and the **mass** of a connection in $\Lambda_{r_{95}}$. Here is the detail behind the bound in `eq:extshift`.

1. Use the second half of `lem:sandwich` with smaller radius $r_{95}$, intermediate $r_{100}$ and, if needed, upper $r_{105}$. The proof uses only that both roots are inside the smaller box. Subtract the resulting lower bound on disconnection from the product of the two arm masses in $W^c$. Apply `eq:hole` before its union bound. This gives an upper bound on the local connection by the hit mass of independent supplemented components in $W^c$ with a mark restricted to $\Lambda_{r_{100}}$.
2. Divide a hit by its number of such marks. At $v$ the unrestricted marked mass is at most $G(a,v)G(b,v)$ by `eq:one` and Griffiths. Within $r_{20}$ of either pole the sum is $O((r_{20}/r_{50})^2)$. The boundary strip of width $r_{100}^{9/10}$ costs $O(r_{100}^{-1/10})$. Outside these regions the total is $O(H)$ by Cauchy–Schwarz on the shells $[r_{20},2r_{100}]$. No polynomial test multiplier is needed.
3. Use $m_0=r^{1/100}$ for the local intersection at $v$. If $|v|<r_{20}$ then $W$ is far from $v$ by construction. Otherwise the probability over $P$ that $W$ meets $v+\Lambda_{m_0^2}$ is at most $C m_0^8 r_{20}^{-2}$ by the $\mu_0$ visit bound $2G$. The marked mass majorant holds for every $P$, so this exception can be summed at cost $O(Hm_0^8 r_{20}^{-2})$. No normalisation by the depleted mass occurs.
4. At other $v$, switch each supplemented visit to two arms from $v$. The test of the locally reached sets on $v+\Lambda_{m_0}$ is bounded by one and the local reciprocal bounds the global reciprocal from above since this whole box is in the marked domain. For each of the four currents use `eq:sgdom` with the tested edges in this box, all reductions beyond $m_0^2/2$ and the partition estimate on translated boxes. Enlarging to full couplings costs a factor $1+\mathcal E$. For the two fixed legs to $a,b$ divide by **full** $G(v,a),G(v,b)$ respectively. The distances are from $r_{20}$ to $2r_{100}\ll_*\rho_2$ and their lower bounds follow from `eq:coarselow`. Apply `eq:betterend` with $n=m_0$, $N=r^{1/5}$ and the two fixed terminals, keeping the two weighted ones. The local inverse bound `eq:invpower` for the resulting four weighted arms gives $C/B$. Errors from this stage are $\mathcal E$ times the full marked weight, hence negligible after the $O(H)$ sum.

Thus `eq:extshift` follows with error $O(H/B)$ averaged over $P$. Pointwise-in-$P$ control of the local comparison is only used outside the exceptional set depending on $v$.

### Thermal transmission

For $s_1=r_{-4}$ and $s_2=r_{95}$ apply the undepleted clause of `prop:price`(i) with $l_1=r_{-8}$ and $l_2=r_{100}$, no bond integral. The shell square sum is $O(H)$, giving `eq:qshort` with the earlier $q_d$ where $j'=j-70H$ and $d=\exp(j'-4(j')^{1/100})$. Compare at $\widetilde T/2=j+400H$. Both $j,j'$ are narrow there with $C_0=500$ eventually. Use `eq:qnarrow` there and `eq:criticalw` at both temperatures. It follows that $q_d\lesssim q(j)$, absorbing $\mathcal E$ with $q(j)\gtrsim b_j^{-1}$. At the very top of the original window $T/2$ can exceed $2j'$ by $140H$, within the allowed $O(H)$ extension. For every subsequent application to the recurrence or its interpolation one may simply restrict to $T/2\le3j/2$ and avoid this extension.

By detection, $q_\infty$ equals the mass of $A_{r_{-4}}\cap O^c$ up to $O(q(j)H/B)+\mathcal E$. Factor and move the exterior roots by `thm:gap` with $n=r_{-4}$, $N=r_{79}$, two full weighted currents and $a,b$ exterior roots for the product law. The log root margin is at least $28H$ out of $83H$, so the allowed fixed fraction can be $1/4$. The outer test is bounded by one. The result is $q(j)$ times the exterior probability plus negligible error. Use `eq:extshift` with $W=\varnothing$ and `eq:Prate` to obtain

$$
 q(t)=q(j)[1-p_j+O(\tau^{1+\gamma}+H/B)]+\mathcal E .
$$

Here $\tau^2=O(\tau^{1+\gamma})$ since $\tau$ is bounded and $0<\gamma<1$. The averaging of $q(j)$ against the exterior error retains a thermal survival factor.

### Fourth-order transmission

The exact representation `eq:gw` has an additional term $1/\chi^2$ from the isolated origin in `eq:chargeexact`, negligible here. In the remaining bond integral, $D$ has the earlier holes of $P$, while $D'$ has the earlier holes inside $\Lambda_r$ and beyond $\Lambda_{r_{70}}$. Both have strength $u\in[0,\beta]$ on surviving bonds at zero. A missing neighbour gives zero contact mass in both. The integral has bounded total coefficient $16\beta$ including both assignments at each neighbour.

* To bound $J_D$ above, relax to $A_{r_{-4}}\cap O^c$ by detection. Restore the intermediate sites by `eq:sgdom` on the tested **union** of inner $\Lambda_{r_{-4}}$ and exterior of $\Lambda_{r_{79}}$. The log partition cost splits by telescoping over these two parts, applied on the intermediate graphs. The restored reductions have distances between $r-1$ and $r_{70}+1$. Both gaps are at least $3H$, so this costs $1+\mathcal E$, independent of their number. Any newly admissible terminals only improve the upper bound on this nonnegative test.
* To bound $J_D$ below, `prop:price`(ii) gives the upper bound on $J_{D'}-J_D$ averaged and integrated over the bond. Use $\mathcal V=\Lambda_{r_{70}}\setminus\Lambda_r$ and all weighted arms, at cost $O(w'H/B)+\mathcal E$ where $w'=w_{j'}(t)$. By detection, the excess of the tested $D'$ mass over $J_{D'}$ is at most the loss from $r_{-4}$ to $r_{95}$ plus $\mathcal E$. `prop:price`(i) with the same $l_1,l_2$ as before gives $O(w'H/B)+\mathcal E$. Together $w'\lesssim 1/B$ makes this $O(H/B^2)+\mathcal E$. No monotonicity of $J$ under deletion is asserted.
* In $D'$, for each fixed $P$ use the unnormalised `thm:gap` for each of the two currents with $n=r$, $N=r_{70}$, inner roots $0,e$, exterior roots $a,b$, $h^*=1/\chi$ throughout. The inner and outer defects respect the one-step margins in the theorem. The exterior root margin is at least $19H$ out of $70H$, hence fraction $1/4$ suffices. All masses are at most one. After the bond integral the result is the product of $U_j(P)$ and $\mathcal W^{a*,b*}_{W^c}(O^c)$, plus $\mathcal E$.
* The two bounded functions of $P$ use the same underlying two independent weighted full currents from zero. Localise the first at $r_2$. For the second, test membership of $P$ beyond $r_{70}$ by paths in the exterior to a boundary at $r_{61}$. Section 9(iii) controls the probability of **any** discrepancy there. These tests are separated by `eq:bettercov` with $n=r_2,N=r_{60}$, for the full weighted currents. Keep the cap $16\beta$ on the first and one on the second, hence the product expectation factors up to $\mathcal E$. This argument cannot be replaced by fixing an atypical exterior and assuming a conditional independence law.

By `eq:criticalw` the first mean is $w(j)+\mathcal E$. For the second use `eq:extshift` and `eq:threeprice`. The resulting scale change is

$$
 g(t)=w(j)(1-3p_j)+O\big((\tau^{1+\gamma}+H/B)/B\big)+\mathcal E .
$$

The $O(H/B)$ error in `eq:extshift` is multiplied by $w(j)\lesssim1/B$. This accounts for its size in the quartic estimate. This check is contingent on the actual two ordered upper estimates, their matching total and simultaneous loss estimates feeding `eq:threeprice`. In particular no inference by reflection of the deletion order is used here.

## Discrete sequence and paper-to-Lean map

Write $b_i=b_{j_i}$ in this subsection, corresponding to $b_i'$ in the manuscript. Start with $j_0$ sufficiently large. Let $j_{i+1}$ be the log of the first integer radius whose critical bubble reaches $b_i+b_i^{3/4}$. The overshoot is $O(1)$ by the inverse-square upper bound, since a unit shell contributes $O(1/R)$ at radius $R$. A dyadic shell contributes between fixed positive constants by `eq:Gcrit`, so $j_{i+1}-j_i\asymp j_i^{3/4}$. It follows that $b_i\asymp j_i$, $d_i=b_{i+1}/b_i-1=b_i^{-1/4}+O(b_i^{-1})$ and $d_i\to0$. In fact $b_i^{1/4}$ has increments bounded above and below by positive constants, by the mean value theorem. Thus $d_i\asymp(i+1)^{-1}$ and for each $\sigma>0$

$$
 \sum_{l\ge i} d_l^{1+\sigma}=O_\sigma(b_i^{-\sigma/4}),\qquad
 \sum_{l\ge i}d_l b_l^{-\sigma}=O_\sigma(b_i^{-\sigma}).
$$

Take $T_i=2(j_i+400j_i^{1/100})$, $t_i=e^{-T_i}$, $u_i=b_iw(j_i)$, $v_i=q(j_i)$. The narrow bounds, `eq:criticalw` and the shell sum to $\sqrt\chi$ give

$$
 B(t_i)=b_i+O(j_i^{1/100}),\qquad
 B(t_i)g(t_i)=u_i+O(b_i^{-0.99}),\qquad
 q(t_i)=v_i(1+O(b_i^{-0.99})).
$$

Here errors in $q_{r_{-4}}(t_i)$ can be divided by $v_i$ since $v_i\gtrsim1/b_i$ by `eq:wupper`. The estimate on $g$ uses the **additive** narrow error $O(j_i^{1/100}/b_i^2)$ and boundedness of $u_i$. For the step from $i$ to $i+1$, use the two scale changes at $j_i,t_{i+1}$. The lower window bound holds by construction and $T_{i+1}/2\le3j_i/2$ eventually. At that temperature

$$
 p_{j_i}=u_i d_i+O(b_i^{-0.99}),\qquad \tau=O(d_i).
$$

Since $0<\gamma<1$, $H/B=O(b_i^{-0.99})=O(d_i^{1+\gamma})$. Multiply the quartic formula by $b_{i+1}$, and divide the thermal formula by $v_i$. The negligible errors remain negligible under both multipliers. The quartic leading term becomes $(1+d_i)u_i(1-3u_i d_i)$ and its quadratic correction is $O(d_i^2)$. In the thermal formula move the bounded factor $1+O(b_{i+1}^{-0.99})$ across. This proves, conditionally on the two scale changes,

$$
 e_i:=u_{i+1}-u_i-d_i u_i(1-3u_i)=O(d_i^{1+\gamma}),\quad
 f_i:=v_{i+1}/v_i-1+d_i u_i=O(d_i^{1+\gamma}).
$$

The following table matches **every** premise of `IsingFlow.positive_amplitude` in [Flow.lean](../formal/Flow.lean). Reindex a single sufficiently late tail by $\mathbb N$. The assumptions with universal indices then have the required force.

| Lean argument | Identification and reason, conditional on the estimates cited |
|---|---|
| `u v B d` | $u_i,v_i,b_i,d_i$ just defined. The bubble is the critical truncated sequence $b_i$, distinct from the actual subcritical $B(t_i)$. |
| `err` | $\lvert B(t_i)g(t_i)-u_i\rvert$. Nonnegativity is automatic and is stronger than required. |
| `C`, `hu`, `hC` | A fixed finite upper bound from `eq:wupper`, and nonnegativity from the finite critical disconnection tests defining $w(j_i)$. |
| `hd`, `hsmall` | $d_i>0$ by construction. Bounded $u_i$ and $d_i\to0$ imply $3d_i u_i\le1$ on the common tail. |
| `hv` | $v_i\gtrsim b_i^{-1}>0$ from `eq:wupper`. |
| `hB`, `hscale` | $b_i\ge1$ from the origin. The step equality is the definition of $d_i$. |
| `hd2` | Convergent square sum by the first tail bound with $\sigma=1$. |
| `hquartic` | `IsingFlow.defect u d` is exactly $e_i$. Its absolute sum converges by the tail bound with $\sigma=\gamma$. |
| `hthermal` | The required sequence is $f_i$, absolutely summable by the same bound. |
| `htop` | $\sum d_i$ diverges by the harmonic lower comparison, or by telescoping $\log(1+d_i)\le d_i$. |
| `c`, `hc` | $c=(2\beta_c)^4/4>0$. |
| `he` | `err` tends to zero by the additive estimate at $t_i$. |
| `hpiv` | By `prop:pivlower`, $\beta_i\ge\beta_c/2$ and $q(t_i)\ge v_i/2$ eventually give $c v_i^4\le B(t_i)g(t_i)\le u_i+\mathrm{err}_i$. The bridge input is required here. |

The Lean conclusion is $u_i\to1/3$ and existence of a real $Q>0$ with $v_i b_i^{1/3}\to Q$. The rates, the lattice-to-sequence inputs and the following interpolation are additional arguments.

### Excluding zero and proving a rate

Let $X_i=|u_i-1/3|$. Since $0\le3d_i u_i\le1$,

$$
 X_{i+1}\le (1-3d_i u_i)X_i+|e_i|,\qquad
 |u_{i+1}-u_i|\le3d_i u_i X_i+|e_i|.
$$

Summing gives $\sum d_i u_i X_i<\infty$ and convergence of $u_i$. The logarithmic increment $\log(v_{i+1}/v_i)=-d_i u_i+O(d_i^{1+\gamma})$ is legitimate since the ratio is positive and tends to one. If $\sum d_i u_i$ were finite, then $v_i$ would converge to a positive number. The pivotal lower comparison would give $\liminf u_i>0$, contradicting $\sum d_i=\infty$. Hence $\sum d_i u_i=\infty$, forcing the limit of $u_i$ to be $1/3$ by the weighted summability. Since $u_i\ge1/6$ eventually, $\sum d_i X_i<\infty$ and

$$
 \log\frac{v_{i+1}b_{i+1}^{1/3}}{v_i b_i^{1/3}}
     =d_i(1/3-u_i)+O(d_i^{1+\gamma})
$$

has absolutely summable increments. The logarithm converges to a finite real value, giving a strictly positive finite amplitude.

For the power rate let $a=\gamma/4$. On the tail $X_{i+1}\le (1-d_i/2)X_i+C d_i^{1+\gamma}$. The quantity $d_i^\gamma b_i^a$ is bounded and $a<1/2$. Choose $C'$ large enough to cover the initial value and $C\sup_i d_i^\gamma b_i^a/(1/2-a)$. The inductive estimate $X_i\le C'b_i^{-a}$ propagates since $(1+d_i)^{-a}\ge1-a d_i$. This proves even the endpoint exponent $a$ in this conditional calculation. The two tail bounds above then give the same $O(b_i^{-a})$ error for the limiting logarithm and therefore the same relative power error for $v_i b_i^{1/3}$.

### Interpolation and the final constants

For $t_{i+1}\le t\le t_i$, Griffiths bounds $B(t)$ between the two endpoint values. Put $x=(B(t)-b_i)/b_i$. Then $|x|=O(d_i)$ uniformly and $\tau=O(d_i)$ by `eq:criticalw` at $j_i,t$. Both scale changes apply at the fixed $j_i$ for this entire interval. Expanding them gives

$$
 B(t)g(t)=u_i\big[1+(1-3u_i)x\big]+O(d_i^{1+\gamma}),\qquad
 B(t)^{1/3}q(t)=v_i b_i^{1/3}
       \big[1+(1/3-u_i)x+O(d_i^{1+\gamma})\big].
$$

The relative error on the second line uses the lower bound on $v_i$. No monotonicity of $g$ or $q$ was assumed. Thus $B(t)g(t)=1/3+O(B(t)^{-a})$ and $q(t)B(t)^{1/3}=Q+O(B(t)^{-a})$. For the critical disconnections, put $n_i=\lfloor\exp(j_i-4j_i^{1/100})\rfloor$. The $n_i$ increase strictly on the tail and $B^\circ_{n_i}=b_i+O(j_i^{1/100})$ by the dyadic upper bound. Monotonicity of the disconnection events in the same pair of limiting arms and $b_{i+1}/b_i=1+O(d_i)$ then imply $q_n^\circ(B_n^\circ)^{1/3}=Q+O((B_n^\circ)^{-a})$.

With $B=b_*T(1+O(T^{-\theta}))$, put $\epsilon=\min(a,\theta,1/2)$ and $A=b_*^{1/3}/(8Q)$. The derivative formula yields $F'(t)=A^{-1}T^{-1/3}(1+O(T^{-\epsilon}))$ **for all** sufficiently small $t$. For the original draft $\theta=1/100$. The separate cosine argument may instead use $\theta=\delta/20$ and the rate in `eq:cosine-D`, for instance with $\epsilon'=\delta/2$ there. The uniform error permits integration from zero since $F(0+)=0$ by divergence of $\chi$. Precisely, at $ut$ with $0<u\le1$ the main ratio after dividing by $T^{-1/3}$ is $(1+\log(1/u)/T)^{-1/3}$, which differs from one by at most $\log(1/u)/(3T)$. Its error factor is $O(T^{-\epsilon})$ uniformly and $\int_0^1\log(1/u)\,du=1$. This gives $F(t)=A^{-1}tT^{-1/3}(1+O(T^{-\epsilon}))$. Taking the reciprocal and using $\xi_2^2=D\chi/2$ by coordinate symmetry proves the three formulas in `thm:main` with that power. Also $t\chi=(8Q)^{-1}B^{1/3}(1+O(T^{-\epsilon}))$.

## What would fail with weaker information

* Separate endpoint marginal bounds or the one-sided upper encounter estimate alone do not control the signed cosine defect. Without either a valid spatial argument or an independent bubble-to-temperature relation, the amplitude in temperature has no derivation here from a discrete product limit alone.
* Failure to keep the survival factor in `eq:qshort` or in the restoration error of `eq:gest` changes the available recurrence errors after the multipliers $1/v_i$ and $b_{i+1}$. Absolute summability must then be rechecked, even if each error separately tends to zero.
* A change of the coefficient three in the quartic recurrence changes the nonzero fixed point. A lower bound $q\gtrsim1/B$ alone cannot exclude a vanishing marginal. For example, as abstract sequences $u_i=0$, $v_i=1$ obey the two zero-error recurrences and that lower bound, yet fail the pivotal comparison and the amplitude conclusion.
* The Lean theorem only requires summable errors and a vanishing pivotal slack. Power rates require quantitative tails such as those above. An estimate along a single temperature sequence still needs the scale changes uniformly between the sampled temperatures or another interpolation argument.


### Stronger hit estimates by recentring a Palm mark

This separate argument checks the scope of the simultaneous-hit statements in [rates.tex](../proofs/rates.tex). It extends the retained-hit inequality in [quadratic-loss.tex](quadratic-loss.tex) to $P\sim\mu_c$, yielding the probability bounds themselves. The first-moment premise and the other comparison inputs are exactly those of the proposition on simultaneous deficits there.

Set $c=0$ by translation. Take $P\sim\mu_0$ and $K\sim W^a$ independently, $D(K)$ either the full graph or $K^c$, and $L$ measured by $W_{D(K)}^b$ with the full weight $1/\chi$. As there, $a=b$ is allowed in the full case. Keep the notation $F(K,P)=\mathbf1_{\{K\cap P\ne\varnothing\}}$, $f_a(P)=\mathbb E_K F(K,P)$, $Y_b(P)=\sum_{v\in P\cap\mathcal R}G(b,v)$, with the retained marks $\mathcal R$ at distances at least $r$ to all three roots and at most $t^{-1/2}T^{100}$ to zero. Use $m=r^{1/100}$, $N=r^{1/10}$, $N'=r^{1/8}$ and $R_0=r^{1/4}$.

1. Mark $v$ in $P\cap L$ and divide by the number of sites in this whole intersection. The crude marked mass is at most $2G(v)G(b,v)$ for each fixed $K$, by the Palm one-visit bound and Griffiths. Discard the same exceptional marks as in the proof of the retained-hit bound, in particular any $K$ meeting $v+\Lambda_{R_0}$. This last cost summed in $v$ is $O(B R_0^4/r^2)$, even with the indicator of $K\cap P$ present, by dropping that indicator first. Use the local reciprocal on $v+\Lambda_m$. Switch the supplemented arm $L$ at $v$. On the two switched currents drop the distant $K$ holes by the partition inequality at $m,R_0/2$. The price is at most $G(b,v)(1+\mathcal E)$. Change the arm to $b$ locally to a star by the full comparison at $m,r^{1/5}$. Here $b-v$ has already passed the lower threshold. The error still multiplies the probability of $v\in P$, hence sums to at most $CB\mathcal E$.
2. Retain with $P$ the uncoloured sum of the two currents on that component, which determines all the restricted paths starting at $v\in P$. Denote by $\widetilde\mu$ the resulting measure before requiring the visit to zero, using $\sum_{x,y}\chi^{-2}W^{xy}$ with these internal counts retained. It is translation invariant and sigma finite, since the components containing each fixed site have total mass one. The restriction $\widetilde\mu_p=\mathbf1_{\{p\in P\}}\widetilde\mu$ is represented by two independent weighted currents from $p$ with the same internal totals, by switching at $p$. Let $Z_v(P)$ now mean the expected local reciprocal against the other two full weighted arms at $v$. It is at most one and depends only on paths from $v$ within $v+\Lambda_m$.
3. For an arm from $x$ write $f_x^{\rm far}(P)=\mathbb E_{K\sim W^x}[F(K,P)\mathbf1_{\{K\cap\Lambda_{R_0}=\varnothing\}}]$. Translate each marked configuration by $-v$ in $\widetilde\mu$. The visits to $0,v$ become visits to $-v,0$. The external arm $K$ shifts to $a-v$ and is required to miss $\Lambda_{R_0}$. Enlarging the nonnegative sum to the whole retained range after switching, the remaining upper bound is

$$
    \mathbb E_{\widetilde\mu_0}\big[ Z_0(P) H(P)\big]+\mathcal E,
 \qquad
 H(P)=\sum_{v\in\mathcal R}G(b,v)\mathbf1_{\{-v\in P\}}f_{a-v}^{\rm far}(P).
$$

   This change of mark uses the total counts. The vertex set alone would not specify $Z_v(P)$. The sum over $v$ must precede the next mixing step. An additive error for each fixed $v$, weighted just by $G(b,v)$, could otherwise cost order $\chi$.

4. We have $H(P)\le\sum_{v\in\mathcal R}G(b,v)\mathbf1_{\{-v\in P\}}$ with second moment $O(L_0^2)$ by the three-site Palm path bound and the two leaf estimates with pole $-b$. Here $L_0=B\theta$ as in the scale comparison. Cap $H$ at $T^{A+3}$ for desired error $O(T^{-A})$, then localise it to the exterior of $\Lambda_N$. Indeed all tested memberships lie beyond $R_0$. Replace membership there by paths to radius $N'$ staying at radii at least $N'$. The chance of any discrepancy is negligible by the neutral crossing bound in the complement of the Palm component. The replacement is made on the capped function, so its error costs at most $T^{A+3}\mathcal E$. In the representation by two weighted currents from zero, $Z_0$ is an inner test at $m$. Apply full mixing at $m,N$, undo localisation, and remove the cap using the true second moment. The sum is bounded by $(C/B)\mathbb E_{\mu_0}H+\mathcal E$ by the first local inverse moment. Undo the translation in $\mathbb E H$ and drop the restriction that $K$ miss the box. This gives the desired upper bound $(C/B)\mathbb E_{\mu_0}[Y_b(P)f_a(P)]+\mathcal E$.

Taking $b=a$ on the full graph gives $\mathbb E_{\mu_0} f_a(P)^2\lesssim\theta^2$ by the same square absorption, since $\mathbb E_{\mu_0}Y_b(P)^2\lesssim L_0^2$. The case $D(K)=K^c$ now costs $O(\theta^2)$ for separated roots. For the connected-pair bound use the fixed-set inequality for a connected hit in [quadratic-loss.tex](quadratic-loss.tex). The first two terms there can be averaged by $\Pr_{\mu_0}(P\cap K\ne\varnothing)\le 2 f_0(K)$ for each fixed $K$, using the set-union bound with the two roots at zero. The ordinary supplemented square estimates give $O(\theta^2)$ by Cauchy–Schwarz, and the last term is the just-proved disjoint case. Thus both probabilities in the original simultaneous-loss estimates have order at most $\theta^2$ under the listed inputs. This also controls the stated first moment by Cauchy–Schwarz. The exact triple identity gives a separate route when only the two response losses are wanted.

## Additional checks and the scope of the alternative scale argument

The following commands were run from the repository root using only the Python standard library, with assertions enabled. The first two reuse the support/parity enumerator in [marked_currents.py](../checks/marked_currents.py). Positive even counts are a distinct class from zero. In particular these computations do not impose an edge multiplicity cutoff. All three scripts exited with status 0.

| Command | Exact checks | Scope |
|---|---|---|
| `python3 -B Ising4D/checks/exterior_price.py` | 13,002 annular exposure identities, 64,542 bounds with enlarged annuli, 13,002 set-avoidance identities and 13,002 set-union bounds | Includes missing terminals, repeated labels and zero couplings. On a single edge with $e^J=2$, roots $a=x=0$, $b=y=1$, $H=\{0\}$, the true answer is $1/5$. Deleting only the reached subset gives $0$ and deleting the full sum component gives $9/25$. |
| `python3 -B Ising4D/checks/quadratic_loss.py` | 678 row and Palm normalisations, 186 disjoint exposures, 2,574 connected-hit bounds, 684 triple exchanges and 684 Palm remainder identities | Terminal profiles vary by root. Each profile is normalised once on the original finite graph. The induced graphs retain those denominators. |
| `python3 -B Ising4D/checks/endpoint_derivative.py` | 393,216 spin configurations summed over three couplings, 6,936 ordered terminal pairs, 24 directional convolution identities and 51 displacement derivative identities, plus the three susceptibility and bubble derivatives | Uses the 17-site quotient with signed generators $\pm1,\pm2,\pm4,\pm8$. At $e^\beta=1,8/7,3/2$ it compares insertion of the spin energy with the four-spin formula for each disconnection mass. The correction term in the derivative of the bubble is nonzero at both positive couplings. Euclidean moments do not descend to this quotient. |

The TeX alternatives are review insertions. In a temporary copy of the manuscript I inserted [exterior-price.tex](exterior-price.tex) after the comparison section, [averaged-endpoint.tex](averaged-endpoint.tex) after the endpoint lemma, then [spatial-bridge.tex](spatial-bridge.tex), [spectral-bubble.tex](spectral-bubble.tex) and [cosine-bubble.tex](cosine-bubble.tex) after the spatial section. After the flow section I inserted [pre-spatial.tex](pre-spatial.tex), [quadratic-loss.tex](quadratic-loss.tex) and [thermal-mesh.tex](thermal-mesh.tex) in that order. A full PDF build with latexmk exited 0. That checks notation and cross-references. The finite calculations test the indicated identities. Neither checks the estimates at arbitrarily large gaps.

The [quadratic comparison](quadratic-loss.tex) uses a first local inverse moment for four weighted full-lattice arms and the mixed inner/outer comparison before either arm is conditioned on a further hit. With the two ordered upper bounds and the scalar encounter estimate this yields the coefficient three with error $O(\theta^2+\eta)$. The [fixed mesh](thermal-mesh.tex) uses the positive lower bound on $Bg$ and the two temperature comparisons to give $g^{-1}=3B+O(B^{1-99/200})$ and $q^3/g=3Q^3+O(T^{-99/200})$ under those hypotheses. This is another conditional route to the bubble-time conclusions and does not depend on spatial inversion. The statements proved in the original Lean recurrence theorem and the finite tests are separate from this proposed analytic implication.

## Formal bridge from the lattice law to the thermal derivative

The following results use the pinned Lean project. They apply to the actual free spin correlations, with the susceptibility represented by a real sum only on its summable region. Each item below was compiled and its declaration types and transitive axioms were checked. The reported dependencies of the checked declarations are subsets of the standard foundations $\{\mathsf{propext},\mathsf{Classical.choice},\mathsf{Quot.sound}\}$. This checks the stated mathematical implications. It gives no independent estimate for a hypothesis on an annular test.

* [Response.lean](../formal/Response.lean) differentiates the finite spin partition sum for an arbitrary differentiable family of bond strengths. For the path $\beta J$ with $J_e\ge0$, the correlation derivative is the sum over undirected bonds weighted by $J_e$ of **both** endpoint assignments of the disconnection mass. The derivative exists at $\beta=0$ as well. The identification of the two terms uses the finite bond rule. Nonnegativity is needed where that rule is invoked.
* [LatticeResponse.lean](../formal/LatticeResponse.lean) reindexes the two assignments without reflection or permutation symmetry. With site $v$, bond $(a,a+e)$ and test $\phi(v)$, the second assignment $(a,v;a+e,0)$ translates to $(0,v-a;e,-a)$. The first assignment $(a,0;a+e,v)$ is interchanged and translated to $(0,v-a-e;-e,-a-e)$. In both cases the displacement is $X-Y=v$. Both changes of variables are bijections on pairs of lattice sites. Absolute summability precedes reindexing. The dominating measure before division has product density $G(X)G(Y-e)$ and total mass $\chi^2$ in each direction. The orientation sum is over eight signed directions.
* [EndpointMass.lean](../formal/EndpointMass.lean) uses the infinite free spin expression $J$ for disconnection mass from [FreeDisconnection.lean](../formal/FreeDisconnection.lean). In particular $J(0,x;e,e)=G(x)-G(e)G(x-e)\ge0$. For a coordinate vector $e$, equality $G(e)=1$ would force $G(ne)=1$ for every integer $n\ge0$, contradicting summability. Thus the pair $X=0,Y=e$ already contributes $1-G(e)^2>0$. The averaged $q$ is strictly positive, at most one, and the mass of a signed test of absolute value at most $C$ has absolute value at most $Cq$. No inverse-bubble lower estimate follows from this argument.
* [SimonLieb.lean](../formal/SimonLieb.lean) and [ExponentialDecay.lean](../formal/ExponentialDecay.lean) justify all fixed polynomial weights used below. For $D=\Lambda_{r+1}$ charge each $u\in D\setminus\Lambda_r$ with $\tanh(\beta)G_D(0,u)$ in all eight directions. An odd-edge first exit gives a convolution upper bound for $G(y)$ with a source term $\mathbf1_D(y)$. Its kernel mass $m$ tends to zero as $r$ increases whenever $G$ is summable, by domination with the ordinary row tail. The mass is continuous in $\beta$ for each fixed $r$. If $m\exp(pR)<1$ for $R=4(r+1)+1$ and $p\ge0$, test an arbitrary finite set $A$ by taking the supremum over $z$ of
  $$
  \sum_{x\in A}\exp\big(p(|x|_1-|z|_1)\big)G(x-z).
  $$
  This is finite since $G\le1$. Each kernel displacement costs at most $\exp(pR)$ by the triangle inequality, and the source term is bounded by $\sum_{y\in D}\exp(p|y|_1)$. Absorption gives a uniform bound independent of $A$. Taking $p=0$ and increasing $\beta$ slightly proves right openness. Taking $p>0$ small at fixed $\beta$ proves exponential summability. The constants can deteriorate as $\beta$ increases.
* [ExitCriterion.lean](../formal/ExitCriterion.lean) retains only the actual oriented exits of an arbitrary finite $S\ni0$. There the mass is $m=\tanh(\beta)\sum_{u\in S,v\notin S,\ |u-v|_1=1} G_S(0,u)$. The same supremum with $p=0$ gives $\chi\le |S|/(1-m)$ when $m<1$. In particular nonsummability forces $m\ge1$ for every such $S$. The use of the plus-graph edge index only enumerates edges. $G_S$ is free, as the exact erasure identity verifies.
* [ThermalResponse.lean](../formal/ThermalResponse.lean) and [MomentResponse.lean](../formal/MomentResponse.lean) use the site derivative in [SiteDerivative.lean](../formal/SiteDerivative.lean) and the above summability. At any $\beta>0$ with $G_\beta$ summable there is $\gamma>\beta$ with $G_\gamma$ summable. The upper envelope for each tested derivative at all $0<b<\gamma$ uses the product of two $G_\gamma$ rows. No monotonicity of $J$ is assumed. For $|\phi(v)|\le C(1+|v|_1)^k$, $k\in\mathbb N$, the exponential weight at $\gamma$ dominates the product-weighted test because $|X-Y|_1\le |X|_1+|Y-e|_1+|e|_1$. The resulting identities include $\chi'=8\chi^2q>0$, the ratio of weighted derivative to $\chi'$ in `eq:dchi`, and $\chi B'/\chi'=2\chi\,\mathbb E[G(X-Y)\mid A_\infty]$ with the orientation average taken before conditioning. Here the Lean expectation is the sum of the limiting spin mass $J$ divided by the averaged mass. The endpoint derivative, as stated in Lean, requires no separate construction of the infinite current law. Identification against geometric tests of that law would need its own proof.
* [SusceptibilityLimit.lean](../formal/SusceptibilityLimit.lean) proves continuity on each summable interval $[0,\gamma]$ and left continuity of $G_\xi(v)$ even if the row at $\xi>0$ is nonsummable. For the latter, approximate from below by a finite volume containing both sites and then vary $\beta$ at that fixed volume. If $G_\beta$ is summable on $[0,\xi)$ and $G_\xi$ is nonsummable, any given finite threshold is exceeded by some finite partial row sum at $\xi$, hence also just below $\xi$. Thus $\chi\to\infty$ and $F(t)=1/\chi(\xi-t)\to0$ as $t\downarrow0$. The derivative $F'(t)=8q(\xi-t)$ holds at every $0<t<\xi$ under these premises. The next subsection records the separate proof identifying $\xi$ with the magnetisation threshold.

### Closing the derivative and the temperature conversion

[CriticalIsing.lean](../formal/CriticalIsing.lean) now discharges the threshold premise above. Here $\beta_c$ is the infimum of the ordered phase defined by plus-spin magnetisation, $0<\beta_c\le164$. For every $\beta\ge0$, $G_\beta$ is summable exactly when $\beta<\beta_c$. The extended nonnegative susceptibility takes value infinity at criticality. Left divergence and the exact inverse susceptibility derivative hold for this critical point. For every signed unit direction $e$, [Direction.lean](../formal/Direction.lean) and [LocalQ.lean](../formal/LocalQ.lean) yield the same $q_\infty(\beta,e)=q(\beta)$ in the summable region, with the former defined as the infimum of the local disconnection probabilities, which decrease as the radius increases. A proof on the limiting spin polynomial and a proof transferring an annular test on actual counts have distinct roles.

[The scalar integration](../formal/ThermalScale.lean) uses $w(t)=tT^{-1/3}$ with $T=\log(1/t)$. Its derivative is $T^{-1/3}(1+1/(3T))$. For $F(0+)=0$, $c\ge0$, $0<t<1$, compare the derivatives of $F$ and $cw$ on the **entire** interval $0<s\le t$. If a constant $H$ bounds
$$
 |F'(s)T(s)^{1/3}-c|+\frac c{3T(s)}
$$
there, then $|F(t)/w(t)-c|\le H$. Indeed $|(F-cw)'|\le H w'$ and the two differences have limit zero at the origin. This proves both convergence without a rate and the rate $O(T^{-\alpha})$ for derivative errors of that order, $0<\alpha\le1$. The comparison is one-sided at the origin, so no right derivative there is needed. [ThermalLaw.lean](../formal/ThermalLaw.lean) uses $F=1/\chi$, $F'=8q$, $0<q\le1$, in particular $\chi\ge1/(8t)$. For $c>0$ the same rates pass to the reciprocal once the error is at most $c/2$.

The two distinct inputs for [BubbleTransfer.lean](../formal/BubbleTransfer.lean) and `IsingLattice.main_reduction` in [CriticalIsing.lean](../formal/CriticalIsing.lean) are
$$
 B/T\longrightarrow b>0,\qquad q_\infty(\beta_c-t,e) B^{1/3}\longrightarrow Q>0 .
$$
Here and below $B$ is the spin bubble. These limits give $c=8Q/b^{1/3}$, hence $A=1/c$. For error rates $O(T^{-\theta})$, $O(B^{-\delta})$ respectively with $\theta,\delta>0$, the derivative and susceptibility rates have exponent $\min(1,\delta,\theta)$. [LengthTransfer.lean](../formal/LengthTransfer.lean) uses $\xi_2^2=\sum_x\|x\|_2^2G(x)/(8\chi)=D\chi/2$. Given a positive limit $D_*$ for $D=M_2/\chi^2$ with rate exponent $\iota>0$, the scaled length approaches $\sqrt{D_* A/2}$ with exponent $\min(1,\delta,\theta,\iota)$. These statements assume the estimates at all sufficiently small positive $t$. No recurrence, sequence interpolation, or limiting amplitude of $qB^{1/3}$ is supplied by these implications.

### The signed quadratic defect and a first-crossing proof of the high moment

Write $\rho$ for the eight-direction mean of the unrestricted difference law and $\mu$ for the same mean conditioned on disconnection, so $\mu\le q^{-1}\rho$. In direction $e$, let $X$ and $Y$ denote the terminal sites, $x=X$, $y=Y-e$, $V=X-Y$. Thus under the unrestricted law $x,y$ are independent with common distribution $G/\chi$. For a fixed coordinate $i$ put $m_k=M_k/\chi$, $M_k=\sum_x x_i^k G(x)$, $h=m_2+1/4$, $d=(\mu(V_i^2)-\rho(V_i^2))/h$. The factor $1/4$ in $\rho(V_i^2)=2m_2+1/4$ is the probability of selecting this coordinate, counting both signs. The correction in [DLimit.lean](../formal/DLimit.lean) gives exact identities
$$
 \overline D=D+\frac1{4\chi}=\frac h\chi,\qquad
 \frac{d\log\overline D}{d\log\chi}=d,\qquad
 \frac{d\log h}{d\log\chi}=1+d.
$$
Here the sign in $\partial_t\log\overline D$ is negative times $d$, since $\partial_t\log\chi=-8q\chi$. If $|d|\le C(\log\chi)^{-3/2}$ on an interval abutting criticality, the envelopes $\log\overline D\pm 2C(\log\chi)^{-1/2}$ are nested toward zero temperature gap and their common centre in the limit is finite. Exponentiating gives $D_*>0$, and subtracting at most $2t$ gives $D=D_*+O(T^{-1/2})$. In [EndpointReduction.lean](../formal/EndpointReduction.lean) the rough premise $tB\le1/16$ near zero suffices to convert $T^{-3/2}$ to the displayed defect bound. The Aizenman–Graham inequality with $\tanh\beta\le1$ gives $q\ge t$, so $F(t)\ge t^2$, $\log\chi\le 2T$. The opposite inequality is $\log\chi\ge T-\log 8$. This reasoning is independent of the two limits in the preceding subsection.

A high-moment bootstrap in [MomentEntry.lean](../formal/MomentEntry.lean) and [MomentBootstrap.lean](../formal/MomentBootstrap.lean) supplies a new route to the defect estimate. It is enough to assume the following three estimates **uniformly for all sufficiently small positive $t$**, with $K>0$, $A_0,E\ge0$ fixed.

1. $B\le A_0T$.
2. When $m_{16}\ge K h^8$, $\mu(V_i^{16})\le4m_{16}$.
3. For $R=h T^{3/8}$ and the single bounded test $f(v)=\min(v_i^2,R)/R$, $|\mu(f)-\rho(f)|\le E T^{-15/8}$.

To see why an initial bound on $m_{16}/h^8$ is unnecessary, first use $\chi\le 10368 h^2$. Indeed, for the maximum-norm box of radius $\lfloor\sqrt{8h}\rfloor$ the inside mass is bounded by the number of sites, at most $5184 h^2$, and the outside mass is at most $\chi/2$ by the second moment in four coordinates. If $m_{16}>K h^8$ permanently on a tail, then $M_{16}/\chi^4$ would be nonincreasing in $\log\chi$ by the second premise and `eq:dchi`. On the other hand $M_{16}/\chi^4>K\chi/10368^4$ there, impossible since $\chi\to\infty$. Thus entry occurs arbitrarily late.

While $m_{16}\le K h^8$ the ordinary product estimate gives $\rho(V_i^{16})\le H h^8$, $H=3^{16}(2K+4^8)$. The Aizenman–Graham inequality gives $q^{-1}\le L T$ on this tail with $L=16\beta_c A_0$, using $\tanh\beta\le\beta$ and $tB\le1/16$. The signed difference of the two positive excesses above $R$ is bounded in absolute value by the larger excess. By $\mu\le q^{-1}\rho$ this is at most $\rho(V_i^{16})/(qR^7)$. Consequently [EndpointTail.lean](../formal/EndpointTail.lean) gives
$$
 |d|\le E T^{-15/8+3/8} + LH T^{1-21/8}\le(E+LH)T^{-3/2}.
$$
This is a pointwise implication, available in particular at the threshold. For all sufficiently late entries, at any equality $M_{16}=K\chi h^8$ the slope of the threshold in $\chi$ is $Kh^8(9+8d)\ge5Kh^8$ whereas $dM_{16}/d\chi\le4Kh^8$. A first crossing out is therefore impossible. This proves $m_{16}\le K h^8$ on a tail and thus the estimate for $d$ there. Also $h\to\infty$, so $m_{16}\le 2^8 K m_2^8$ eventually. The three premises suffice for the $D$ rate, with no uniform tail assumption on higher powers or prior lower bound on $D$.

### An inner estimate for the powered terminals

The second premise above concerns an unbounded observable. It cannot be inferred by multiplying a total-variation error by $\sup |V_i|^{16}$. Here is a reduction to bounded tests of inner counts. All powers are fixed before taking the temperature limit.

[MomentProduct.lean](../formal/MomentProduct.lean) proves for $h\ge1/4$, $|z|\le1$, $C_0=(8\cdot10^{16}+8)^8$,
$$
 (x-y-z)^{16}\le
 \tfrac54(x^{16}+y^{16})+\frac{x^{16}y^2+x^2 y^{16}}{10h}+C_0h^8.
$$
Put $a=\max(|x|,|y|)$, $b=\min(|x|,|y|)$. If $a^2\le10^{16}h$ the last term covers $(2a+1)^{16}$. Otherwise $a\ge256$. When $b\le a/256$ use $(a+b+1)^{16}\le (129/128)^{16}a^{16}\le (5/4)a^{16}$. In the remaining case $b^2\ge10\cdot3^{16}h$ and $(3a)^{16}$ is covered by the cross term. It follows that $\rho(V_i^{16})\le(27/10)m_{16}+C_0h^8$. An upper bound $\mu(V_i^{16})\le (10/9)\rho(V_i^{16})+C h^8$ with fixed $C\ge0$ already suffices, by taking $K=(10/9)C_0+C+1$.

One can use the scalar inequality **before** conditioning. [MixedMoment.lean](../formal/MixedMoment.lean) keeps two positive terminal rules
$$
 H(x)=x_i^{16}/M_{16},\qquad L(y)=\frac{5/4+y_i^2/(10h)}{\chi}.
$$
The two full row masses centred at their own roots are $1$ and $5/4+m_2/(10h)\le27/20$. Let
$$
 J_{HL}(e)=\sum_{x,Y}H(x)L(Y-e)J(0,x;e,Y).
$$
Exchanging the roots and translating by $-e$ gives the other term $J_{HL}(-e)$. This identity keeps the signed orientation, including the translation of the two endpoint arguments in the weights. If $J_{HL}(e)\le(3/2)q$ for all eight directions, the scalar inequality yields $\mu(V_i^{16})\le3m_{16}+C_0h^8$. One may use $K=C_0+1$.

[MomentLocal.lean](../formal/MomentLocal.lean) now deals with actual count tests on free finite graphs $S$ increasing to the lattice at fixed $\beta$. At the early radius $s$, for every $0\le U\le M$ observing only one current on the bonds of $\Lambda_s$, require
$$
 \sum_x H(x)\mathcal W_S^{0x}[U]\le
 \sum_x\chi^{-1}\mathcal W_S^{0x}[U]+\Delta M,\qquad
 \sum_Y L(Y-e)\mathcal W_S^{eY}[U]\le
 \tfrac{27}{20}\sum_Y\chi^{-1}\mathcal W_S^{eY}[U]+\Delta M .
$$
These inequalities are required eventually in the free net for each fixed $\beta,e$. Uniformity in the bounded tests precedes the application to the joint event. Relax full disconnection to local disconnection, hold one terminal fixed, and integrate the corresponding current first. The resulting test in the other colour is bounded by that held terminal's spin correlation. Apply the second inequality first and the first inequality next, paying the bounded full masses of the remaining rows. No finite-volume correlation is used as a divisor. The same argument survives repeated or missing terminals. The comparison passes to the lattice by domination by the product of the weighted full spin rows and the free limit of local disconnection. It gives
$$
 J_{HL}(e)\le \tfrac{27}{20}q_s(e)+\tfrac{47}{20}\Delta.
$$
It suffices that $q_s(e)\le(21/20)q$ and $\Delta\le q/40$. These are the exact constants in `PoweredEarly`. Separate normalisations of the two currents after reducing the graph are not allowed.

### Additional input to the gap argument for these two weights

These rules are an extension of the terminal list in `thm:gap`. To obtain `PoweredEarly` analytically one needs only its inner comparison, after adding these two rules. Here are the extra estimates needed at the insertion bands.

* [MomentRadius.lean](../formal/MomentRadius.lean) uses $C$ with $G(v)(1+|v|)^2\le C$ at the actual temperature. For $\chi\ge162 C$ take $r=\lfloor\sqrt{\chi/(162 C)}\rfloor$, so $S_r\le C(1+40r(r+1))\le\chi/2$. For each positive even $k$, summing $\sum_{j=1}^4 x_j^k$ outside the box and using coordinate permutation gives $(r+1)^k\chi\le8 M_k$. In particular $m_2\ge\chi/(1296C)$.
* For $|u|\le r+1$ put $c_k(u)=k2^{k-1}|u|/(r+1)$. [MomentShift.lean](../formal/MomentShift.lean) gives
  $$
    \left|\sum_x (x_i+u_i)^kG(x)-M_k\right|\le9c_k(u)M_k.
  $$
  Indeed use the power difference inequality with the maximum of $|x_i|$ and $r+1$, then sum $c_k(u)(x_i^k+(r+1)^k)G(x)$. The corresponding variation of the fixed $H,L$ rows at root shift $u$ is at most $9c_{16}(u)$ and $(9/10)c_2(u)$ respectively. For either weight $W$ one also has $W(y)\le8/\chi$ for $|y|\le r+1$.
* [MomentAmbient.lean](../formal/MomentAmbient.lean) and [PowerControl.lean](../formal/PowerControl.lean) instantiate `TerminalControl` on these boxes, keeping the original centre. The full-row upper bounds apply on every reduced finite graph with nonnegative couplings at most $\beta$. Terminal mass in a ball of radius $D$ around the shifted root with all tested sites within $r+1$ of the original centre costs at most $8C(1+40D(D+1))/\chi$.

For example take $s=r_{-4}$, outer gap radius $N=r_{10}$, $\log N\sim T/2$ under $T/2=j+400H$ in [endpoint.tex](../proofs/endpoint.tex). The original centres are $0,e$. All insertion points, near-terminal balls and bands with their one-step margins lie within $O(N)$ of the corresponding centre, and $N/(r+1)\lesssim e^{-cH}$ since $\chi\ge(8t)^{-1}$. Thus the shifted mass errors and the near costs are negligible at every band. For the $L$ rule divide by its full row mass in $[5/4,27/20]$ for the insertion proof and restore this factor at the end. These bounds replace the shifted ratio, near label discard and far-leg estimates for the new terminal laws. In particular the visit chain needs only a bounded final row on its band, and the switched long-hit estimate uses the bounded final row near the inner box. No uniform exponential moment at distance $\sqrt\chi$ is required for these weights. At each fixed temperature the resulting infinite-lattice inner estimate with room in $\Delta$ transfers uniformly to a tail of finite volumes by the inner count limit in total variation and dominated terminal sums. This last step and the annulus insertion estimate for the extended list remain to be connected in Lean.

[PowerCuts.lean](../formal/PowerCuts.lean) records the exact sufficient hypotheses in `FreeEndpoint.PowerCuts`. The constants $I,K$ are fixed. For every sufficiently small $t>0$ it asks for the window comparisons of [CutBridge.lean](../formal/CutBridge.lean) with the same $I$ in the infrared envelope, $\varepsilon\le K T^{-99/100}$, and the above two powered inner comparisons at $W.s$ with $\Delta=q/40$. The early probability factor there is $1+\varepsilon/2$, eventually at most $21/20$. The common infrared constant passes to criticality by left continuity, so [RoughUpper.lean](../formal/RoughUpper.lean) supplies the required $B\lesssim T$. The bounded signed comparison uses the clipped square only. In particular its orthogonal root shift is exactly invisible. `spatialD_of_cuts` and `moment16_of_cuts` then give the positive $D$ limit with half-power rate and the sixteenth moment bound. The numerical premises on gap comparisons, cut costs, detours and the two complementary marked tests remain. `quantitative_main_of_cuts` additionally requires the two bubble rates above. Its output does not establish either of those rates.

The new implication modules were compiled with `lake build Ising4D.formal.<module>` and checked by regenerating `#check @name` and `#print axioms name` for their declarations. The current checks for DLimit, EndpointReduction, EndpointTail, MomentEntry, MomentBootstrap, MomentProduct, MixedMoment, MomentLocal, MomentRadius, MomentShift, MomentAmbient, PowerControl and PowerCuts all exited 0 with only the standard foundations listed above. Those checks include the assumptions appearing in the theorem types. They do not discharge `PowerCuts`.

[Connected-hit estimates](connected-hit.tex) also give a useful simplification of the simultaneous-loss section. The depleted $D(K)=K^c$ term can be charged against the first connected-hit correction by comparing fixed disjoint cluster weights. Thus the two ordinary full-graph square estimates suffice for that response bound. This concerns the simultaneous-loss proof, independently of the high-moment calculation here.

## A bounded-test route to the bubble coefficient

The starting point of [the spectral calculation](spectral-bubble.tex) is the exact derivative
$$
 \frac{dB}{d\log\chi}=2\mu(F),\qquad F(v)=\chi G(v).
$$
Here $\mu$ is the full disconnection-conditioned displacement law and $\rho$ the product displacement law. For each quantity the oriented average gives weight $1/8$ to each signed direction. The normalization $\mu=\mathrm{endpointAvg}/q$ uses the full $\chi$ for both terminal rows. The following two estimates isolate distinct tests. A direct proof of both estimates suffices. The one-sided comparison below gives a second route which removes both extra obligations from the reduction under the cut hypotheses.

### The clipped spin test

Fix $I$ such that $G_{\beta_c}(x)(1+|x|_\infty)^2\le I$. For $p=15/8$, the spin envelope and summability at the actual subcritical $\beta$ imply
$$
 \sum_x G(x)^p\le P\chi^{1/8},\qquad P=1+320I^{15/8}+I^{7/8}.
$$
[SpinFractional.lean](../formal/SpinFractional.lean) uses $\#\partial\Lambda_n\le80 n^3$ up to $\sqrt\chi$ and then sums $G(x)(I/\chi)^{7/8}$. For $a,b,c\ge0$,
$$
 abc^{7/4}\le a^pb^p+a^pc^p+b^pc^p.
$$
Indeed if $a$ is smallest use $a\le b^{7/8}c^{1/8}$, if $b$ is smallest exchange $a,b$, and if $c$ is smallest use $c^{7/4}\le a^{7/8}b^{7/8}$. Take $a=G(x)$, $b=G(y-e)$, $c=G(x-y)$. Each two of these arguments form coordinates on the product lattice. Summation gives
$$
 \rho(F^{7/4})\le3P^2
$$
in [SpectralTriple.lean](../formal/SpectralTriple.lean), uniformly in the temperature. This argument handles coincidence $x=y$ directly.

Put $L=T^{5/3}$ and $f(v)=\min(F(v),L)/L$. The hypothesis `BubbleClip E` in [BubbleClip.lean](../formal/BubbleClip.lean) is
$$
 |(\mu-\rho)(f)|\le E T^{-23/12}
$$
eventually with fixed $E\ge0$. Since $0\le F-Lf\le F^{7/4} L^{-3/4}$ and $0\le\mu\le q^{-1}\rho$, both tail expectations lie in $[0,3P^2/(q L^{3/4})]$. The signed error is therefore bounded by
$$
 |2\mu(F)-2\rho(F)|\le2( E+3P^2 U)T^{-1/4},
 \qquad U=48\,\mathrm{bubbleBudget}(I).
$$
Here $q^{-1}\le UT$ follows from the Aizenman–Graham estimate and the rough bubble bound. This is the only factor $q^{-1}$ in this truncation. [BubbleClock.lean](../formal/BubbleClock.lean) proves that a rate $O(T^{-\delta})$, $\delta>0$, for $2\rho(F)\to b$ gives
$$
 B/T=b+O(T^{-\min(\delta,1/4)}).
$$
It integrates the derivative between ordinary temperatures with primitive $K(\log\chi)^{1-r}/(1-r)$, $r=\min(\delta,1/4)$. The same rough bounds give $\log\chi/T=1+O(T^{-1/2})$. The hypothesis concerns a temperature-dependent radial test. The exact invisibility of a transverse shift for the clipped square does not apply to it.

### A signed comparison of cosine tests

Take $u=|k|_2^2$, $s=u\chi$, $g=\widehat G(k)/\chi$, $c(k)=\tfrac14\sum_i\cos k_i$. The Fourier convention is $\widehat G(k)=\sum_x G(x)\cos(k\cdot x)$. [SpinCosine.lean](../formal/SpinCosine.lean) gives
$$
 \frac{d\widehat G(k)}{d\chi}=\mu(\cos(k\cdot V)),\qquad
 \rho(\cos(k\cdot V))=c(k)g^2 .
$$
The first derivative holds at **fixed** $k$ by summability of the two weighted rows. The second identity uses the translation of the second source by $e$ before averaging the root bond. The sine transform vanishes by reflection in the origin. [CoordinateFlip.lean](../formal/CoordinateFlip.lean) reorients the bonds parallel to a single reflected axis, keeping the incident edge sets, all boundaries and all factorial weights. The graph inclusion then passes this reflection to $G$. Thus off-diagonal second moments vanish. [CosineTaylor.lean](../formal/CosineTaylor.lean) gives for any axis $i$
$$
 |\widehat G(k)-(\chi-uM_2/2)|\le48u^2 M_4,\qquad |1-c(k)|\le u/2.
$$
The constants use the global scalar remainder $|\cos x-1+x^2/2|\le3x^4$ and $(k\cdot x)^4\le4u^2\sum_j x_j^4$. In [TaylorInput.lean](../formal/TaylorInput.lean) the high moment estimate yields $M_4\le\chi^3+M_{16}/\chi^6$ by splitting $|x_i|$ at $\sqrt\chi$. Hence under `PowerCuts` there are fixed $D>0$ and $A>0$ with
$$
 |g-(1-Ds/2)|\le A(s+T^{-1/2})s
$$
uniformly in $k$ for all sufficiently small $t$.

The intermediate premise `CosineEstimate E` is
$$
 |(\mu-\rho)(\cos(k\cdot V))|\le E/T^{7/8}
 \quad\text{for } s^{16}\le 8T
$$
with a fixed $E\ge0$ and all sufficiently small $t$. To propagate this comparison let $Y=(1+Ds/2)^{-1}$ and $r=(g-Y)/\chi$. At fixed $k$,
$$
 \frac{d r}{d\beta}
 =\frac{\chi'}{\chi^2}\big[\Delta+(g-Y)(g+Y-2)\big],
 \qquad \Delta=\mu(\cos(k\cdot V))-g^2.
$$
Since $|g|\le1$ and $0<Y\le1$, the second term has sign opposite to $r$ whenever it is nonzero. If $|\Delta|\le E_0$ over a subcritical interval with $E_0>0$, $|g-Y|\le F_0$ at entry and entry susceptibility $\chi_0$, compare $r$ and $-r$ separately with $(F_0+2E_0)/\chi_0-2E_0/\chi$. At equality the derivative of each signed difference from the boundary is strictly negative. This proves
$$
 |g-Y|\le (F_0+2E_0)\chi/\chi_0.
$$
[CosineBarrier.lean](../formal/CosineBarrier.lean) works at zero frequency as well. It never divides by a Fourier transform.

Choose $R=T^{1/16}$ for the final temperature and $\chi_0=\chi/R^8$. [FourierEntrance.lean](../formal/FourierEntrance.lean) uses $\chi\ge R^{32}$ eventually, continuity of $\chi$ and the two rough logarithmic bounds to place the comparison interval in any prescribed tail. At each earlier point of the interval the corresponding logarithmic variable $T'$ satisfies $T'\ge T/8$. For $s\le R$ one has $s_0\le R^{-7}$ and $u\le R^{-16}$. The entry bound and $|Y-(1-Ds_0/2)|\le(Ds_0/2)^2$ give $F_0=(4A+D^2)R^{-14}$. The cosine comparison and bond phase give $E_0=(8E+1)R^{-14}$. Thus [FourierMatch.lean](../formal/FourierMatch.lean) proves
$$
 \sup_{|k|_2^2\chi\le T^{1/16}}
 |g-(1+D|k|_2^2\chi/2)^{-1}|
 \le (4A+D^2+16E+2)T^{-3/8}.
$$
The comparison region and rate here suffice for a cubic integral. They make no assertion about a pointwise inversion at a prescribed lattice distance. The proof is conditional on the stated endpoint inputs. The one-sided argument below gives the cosine estimate and bypasses the signed clipped spin estimate.

Each module from SpinFractional through FourierMatch named above was built with `lake build Ising4D.formal.<module>`. Fresh `#check @name` and `#print axioms name` runs exited 0 with no axioms beyond the standard foundations. These modules only needed the pinned dependency tree and the previously available mathlib trigonometric basics.

### The single early comparison suffices for both bubble tests

[The manuscript insertion](spectral-reduction.tex) gives the proof with all constants. Its extra hypotheses, after the ordinary spin estimates and derivative identities, are the positive spatial moment limit with half-power rate, $M_4=O(\chi^3)$ and
$$
 \mu f\le(1+\varepsilon/2)\rho f+\varepsilon^2/16
 \qquad(0\le f\le1),\qquad 0<\varepsilon\le\min(1,KT^{-99/100}).
$$
The same $\varepsilon$ works at each fixed temperature for all tests. [EarlyDominance.lean](../formal/EarlyDominance.lean) gives this inequality from the first product comparison in the windows of [PowerCuts.lean](../formal/PowerCuts.lean). For each of the eight directions use inner radius $W.n\ge W.s$ and exterior cutoff $W.N_1$. Relax disconnection to the local event and use $q_{W.n}\le q_{W.s}\le(1+\varepsilon/2)q$. Both roots use the exterior reference $0$ with the full inverse susceptibility as terminal weight. For each fixed sufficiently large finite domain the two single-current tests in [EarlyLimit.lean](../formal/EarlyLimit.lean) compare an inner observable times an exterior one to the product of their integrals, with the exterior rooted at the reference site. Both observables read counts and are bounded by one in absolute value. Applying this to one current at a time suffices for the pair. The cost in the full limit before the single division by $q$ is at most $4\delta+4\,\mathrm{nearCost}$. The premises $\mathrm{nearCost}\le\delta$ and $64\delta\le q\varepsilon^2/2$ give the required $\varepsilon^2/16$ after division. No conditioning on an atypical atom of an exterior law occurs.

For $|f|\le1$, use the tests $(1\pm f)/2$ to get $|(\mu-\rho)f|\le2\varepsilon$, which implies the cosine estimate with $E=2K$. The singular test requires a different treatment. In [TwoCaps.lean](../formal/TwoCaps.lean) put $H=3P^2$. The tail bound at cap one gives $\rho F\le1+H$. The upper bound obtained with $f_L=\min(F,L)/L$ is
$$
 \mu F-\rho F\le
   \varepsilon(1+H)/2+L\varepsilon^2/16+H/(qL^{3/4}).
$$
The choice $L=T^{5/3}$ gives $O(T^{-1/4})$ since $5/3-198/100<-1/4$ and $q^{-1}\le UT$. For the lower bound use the complement $1-f_L$. The conditioned tail is nonnegative, hence
$$
 \rho F-\mu F\le L\varepsilon+H/L^{3/4}
     =O(T^{-3/8})\qquad(L=T^{1/2}).
$$
The lower estimate retains only the unrestricted tail. In particular the proof makes no assertion of a second-order signed comparison for this temperature-dependent spin test.

### The product integral and high frequencies

The direct calculation has been formalised without a pointwise Fourier infrared bound. All Lebesgue integrals here use the unnormalised measure on $C=[-\pi,\pi]^4$ of volume $V_0=(2\pi)^4$. The following table records the argument and its remaining premises.

| Modules | Exact use |
| --- | --- |
| PlaneMass, CubicRows, AnnularSpectrum | For $G_n=G\mathbf1_{\Lambda_n}$, coordinate monotonicity from SpinOrder gives $\sum_x\lvert G_n(x)-G_n(x+e_i)\rvert=2\sum_{x_i=0}G_n(x)\le52I(n+1)$. Taking a sine transform gives $\lvert k_i\widehat G_n(k)\rvert\le L_0(n+1)$ with $L_0=26(4+2\pi)I$ on $C$. |
| FourierMean, FourierProjection, FourierCubic, CellOrthogonality | Orthogonality of the product of four single-variable Lebesgue integrals instantiates the FourierCell fields. For a nonnegative summable row bounded by $M_0$ and of mass at most $A_0$, the cosine transform has squared and absolute cubed integrals bounded by $V_0 M_0 A_0$ and $V_0 M_0 A_0^2$. The orientation phase is retained in $2\rho F=(2/V_0)\int_C\chi^2 c(k)g^3\,dk$. |
| CoreEnergy, CubicTail | The truncated absolute cubic integral is at most $P_0(n+1)^2$, $P_0=512 V_0 I(41I)^2$, by induction at radius $\lfloor n/8\rfloor$. With $W=T^{1/160}$ and $R=W^{10}$ the short and long radii are $\lfloor\sqrt\chi/W\rfloor,\lfloor\sqrt\chi W\rfloor$. For $s>R$ at least one $\lvert k_i\rvert>W^5/(2\sqrt\chi)$, so the middle transform is bounded by $8L_0\chi/W^4$. Its squared integral is at most $V_0 I W^2$. The short and long pieces have absolute cubic integrals at most $4P_0\chi/W^2$ and $V_0 I\chi/W^2$. The combined tail integral of the density is at most $16(4P_0+8L_0 V_0 I+V_0 I)/W^2$. |
| BubbleProfile, RadialProfile, DensityEstimate | For $P_D=\chi^2(1+Ds/2)^{-3}$, $\int_{\mathbb R^4}P_D=2\pi^2/D^2$ by the primitive $(\chi r^2/(2+D\chi r^2))^2$ and the area $2\pi^2$ of the unit three-sphere. The match on $s\le R$ yields relative error $(1+3M)(1+D/2)^3/R^3$ there. On $s>R$ use $P_D\le(4/D)^3 R^{-3}P_{2/R}$, costing $O(R^{-1})$. |
| SpectralBubble, PowerBubble | The unrestricted slope is $1/(4\pi^2D^2)+O(T^{-1/80})$ given the uniform match and the spatial envelope. The early comparison gives the same rate for the actual bubble slope. Integration in $\log\chi$ uses only the rough clock estimate. |

The strongest reduction in this group is [PowerBubble.lean](../formal/PowerBubble.lean). Its theorem `power_bubble` needs only `PowerCuts i I K` for fixed $i,I,K$ and yields
$$
 D(t)=D_*+O(T^{-1/2}),\qquad
 B(t)/T=(4\pi^2D_*^2)^{-1}+O(T^{-1/80}),\qquad 0<D_*<\infty.
$$
The theorem `quantitative_main_of_power` also requires, for any one fixed signed unit direction $e$,
$$
 \big|q_\infty(t,e) B(t)^{1/3}-Q\big|\le L B(t)^{-\delta}
$$
for fixed $Q>0$, $\delta>0$, $L\ge0$ and all sufficiently small $t$. It yields the leading susceptibility law, derivative and correlation length with rate exponent $\min(\delta,1/80)$. Neither this positive amplitude input nor the full cut hypotheses have been discharged. The critical pointwise asymptotic and the critical truncated bubble are outside this conclusion.

### Reproducibility of the spectral calculation

All 27 modules from SpinFractional through PowerBubble above compiled with `lake build Ising4D.formal.<module>` on the pinned Lean and mathlib 4.19.0 environment. Fresh `#check @name` and `#print axioms name` probes for 306 local declarations in those modules exited 0. The regenerated logs have no axiom outside propext, Classical.choice and Quot.sound. The fields of RowBound, FourierCell and ShellCuts were additionally checked with `#print`, and the cellMeasure_finite instance has only the same foundations. Structure fields used for the cubic estimates are supplied by the spin estimates, shell choices and finite product Lebesgue orthogonality in the final proof.

The additional source build was
```sh
export PATH="$HOME/.local/lean-4.19.0/bin:$PATH"
export LEAN_NUM_THREADS=2
nice -n 10 lake build Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls \
  Mathlib.MeasureTheory.Constructions.HaarToSphere Mathlib.MeasureTheory.Integral.Pi \
  Mathlib.MeasureTheory.Integral.IntegralEqImproper Mathlib.Analysis.SpecialFunctions.Integrals
```
It finished 2426/2426 with exit 0, using the existing package revisions and no extra binary cache download or local source patch. The shared 32 GiB filesystem had at least 26 GiB available before and after. The final module build completed 2584/2584 with exit 0. For the typesetting check a temporary copy of the manuscript inserted `\input{notes/spectral-reduction}` immediately after the spatial input. Two passes of `pdflatex -interaction=nonstopmode -halt-on-error` from the Ising4D directory into the untracked build directory exited 0, 136 pages, no overfull or unresolved-reference warnings. This check concerns only the temporary insertion build.

## A bounded cut criterion on the actual lattice

The entry point is [LatticeBubble.lean](../formal/LatticeBubble.lean), with the paper argument in [spectral-reduction.tex](spectral-reduction.tex), `prop:boundedcuts`. For a fixed direction index $i$ and fixed $K$, `RatioCuts.lattice_bubble` assumes just `RatioCuts i K`. The resulting positive $D_*$ and $B/T$ have the rates $1/2$ and $1/80$ above. The lattice proof of the axial inequality, `dp_lattice`, supplies the parameter previously required by `RatioCuts.bubble`. The infrared bound is supplied by `Sliding.infrared`. Neither a pointwise critical asymptotic nor a visit-bubble equivalence enters. The stronger conclusion `RatioCuts.lattice_main` additionally needs the positive disconnection amplitude with a power remainder displayed for PowerBubble. Both probabilistic inputs are open in this reduction.

Here is the exact scope of the comparison hypothesis, matching [RatioCuts.lean](../formal/RatioCuts.lean). For every sufficiently small $t>0$ choose windows, roots $a,b$, and $T^{-1}\le\varepsilon\le K T^{-99/100}$. Use the same choices in all three tests. The radii satisfy
$$
 s\le n\le N_1<m<l<M<R\le N_2<m'<l'<M'<R'\le N_3,
\qquad 1\le n,\quad T\le m,\quad\log(R'+2)\le T,\quad N_3^2 T^{40}\le\chi .
$$
The two detector windows have successive ratios at least $T^{50}$, with cross sections $2l,\lfloor M/2\rfloor$ and $2l',\lfloor M'/2\rfloor$. Both roots have maximum norm at most $n$, and $a_i=b_i$.

1. The three single-current product estimates of `ProductsAt` with error $T^{-36}$ at $(n,N_1),(R,N_2),(R',N_3)$ for every root in the $n$-box. The finite domains exhaust the lattice at the given temperature. The inner and outer tests can be joint. The inner marginal is that of the chosen root, the outer marginal that of the origin, each with the full weight $1/\chi$.
2. The early survival ratio $q_s(e)\le(1+\varepsilon/2)q$ for every signed unit direction.
3. The bounds of `MarkedAt` for roots $a,b$, at $f(v)=\min(1,v_i^2/(h T^{3/8}))$, $h=m_2+1/4$. For each tolerance $\xi>0$ and all sufficiently large finite domains, every lexicographic mark has masses $\mathcal A_z(g)\le p_z\mathcal Rg+u_z$ for *both* $f$ and $1-f$. Here $\mathcal R$ uses independent origin terminals. In addition $p_z-\mathcal A_z(1)\le d_z$, $\sum d_z\ge0$, $\sum p_z+2\sum u_z\le\varepsilon/4+\xi$, $\sum(u_z+d_z)\le\varepsilon^2/2+\xi$. This is an absolute loss bound at the separated pair, before the earlier survival factor is applied.

The following modules eliminate other assumptions in the previous criterion.

| Files | Verified implication |
|---|---|
| SharpMoment, SharpEndpoint | For any sharp-length witness of diameter at most $2k$ containing zero, putting $r=2k+1$ and $(1+1/H)^p\le3/2$ with $H>0$, $p$ even, weighted first exit gives $M_p\le(4+2(H+1)^p)r^p\chi$. Taking $H=100,p=32$ and using $r^2\lesssim T^2h$ gives $\rho(V_i^{32})\lesssim T^{32} h^{16}$. |
| CappedPower, FirstPower | Use $\min(V_i^{16},L)/L$ at $L=T^{34}h^8$. The unread row costs at most $481 I N_1^2/\chi\le T^{-36}$ eventually. Since $q^{-1}\le 48\,\mathrm{bubbleBudget}(I)T$, the error after division is at most $T^{-34}$. Removing the cap costs $\rho(V_i^{32})/(qL)=O(T^{-1}h^8)$. Thus ordinary bounded tests give $\mu(V_i^{16})\le(10/9)\rho(V_i^{16})+O(h^8)$. |
| BoundedCuts, BoundedBubble | Pass the two signed square tests with absolute covariance cost at most $18p\varepsilon^2$ at early survival mass $p$, hence $27\varepsilon^2$ after conditioning. At the moment barrier $m_{16}\lesssim h^8$ the normalized discarded tails are bounded by $O(T^{1-21/8})$ and the bounded cost is $O(T^{3/8-198/100})$. Both are $O(T^{-3/2})$. The existing barrier and log derivative argument gives entry, no subsequent exit, a positive limit and the Fourier match. |
| CutRatios, RatioCosts, RatioCuts | Uniformly in the indicated windows, the neutral crossing errors are $O(T^{-84})$, the single path errors $O(T^{-9})$. The combined path cost is at most $d=T^{-8}$ eventually. Then $64d\le q\varepsilon^2/2$ and $10d\le\varepsilon/2$. The same product comparison at $(n,N_1)$ supplies the high cap, since $q_n\le q_s$. |
| LatticeBubble | Inserts the proved unit-lattice instances. The inputs still include all three tests and, for the main law only, the separate bubble-time amplitude bound. |
| MarkPrice | Defines the finite price at an arbitrary mark and proves the mark cannot be one of its own earlier holes. The order is the lexicographic order used by the finite endpoint decomposition. Comparison of this price with the actual charge requires a further theorem. |

The preceding eleven files compiled with the same pinned versions and commands as above. The LatticeBubble and MarkPrice builds completed 2674/2674 and 2478/2478. Fresh probes on 73 declarations, including full types and transitive axioms, exited 0 with no axioms beyond propext, Classical.choice and Quot.sound. The definitions of the window conditions and comparison properties were inspected separately. Two further passes of the temporary TeX insertion with the bounded criterion and the axial proposition exited 0, 144 pages without unresolved references or overfull boxes.

## Marked endpoint reduction on a common set of thermal windows

[PinBubble.lean](../formal/PinBubble.lean) strengthens the preceding criterion. Its theorem `Narrow.pin_bubble` proves the same two positive limits with the same rates for each coordinate $i$, given the following two price bounds. They are still hypotheses of this theorem. Fix a different direction $j$. Put
$$
R_a = \lfloor\exp(T/2-aT^{1/100})\rfloor,\quad
H=T^{-99/100},\quad
N=\lfloor t^{-1/2}T^2\rfloor,\quad
\xi=4^8/T^8,\quad
c=-y=R_{350}e_j .
$$
Throughout this subsection $\beta=\beta_c-t$, $B=\sum G_\beta^2$, and sums and normalizations use the actual free lattice. The two hypotheses, for fixed $W,D\ge0$ and every sufficiently small $t>0$, are as follows.

1. $w_\beta(R_{395},R_{385})\le W/B$.
2. For every $u>0$, eventually over finite sets exhausting the lattice, for all retained marks $z$,
$$
p_z\int \left[J_{R_{395},R_{385}}(P)-J_\infty(P)\right]\,\mu^{c,*}_z(dP)
\le (T^{-2}+u)p_z + \frac{D}{B^2}L_{R_{400}}(z).
$$
Here $p_z=G(z-c)G(z-y)$ and
$$
L_l(z)=\sum_{\|v\|_\infty>l}G(v)^2
 [G(z-c)+G(z+v-c)] [G(z-y)+G(z+v-y)] .
$$
The first-pair law has one fixed endpoint $c$ with weight $1/G(c-z)$, one summed with weight $1/\chi$. The two integrated bond costs use the other pin $y$ and a star. The local one keeps holes earlier than $z$ inside $R_{385}$ and uses a detector of radius $R_{395}$. The global one keeps all earlier holes. These are the definitions in `PinIdentity`, `PinRadius`, `SignedMark` and `PinWindow`. The cutoff $R_{400}<R_{395}$ for $L$ matters. Extending from the local detector needs a smaller inner path window. Estimating only the contribution outside the hole cutoff $R_{385}>R_{395}$ misses the intermediate region. This changes the sufficient premise and neither strengthens the conclusion nor assumes a positive slope for $B$.

The proof has the following use sites and error budgets.

* Both pole legs must have norm strictly above $R_{360}$ and at most $N$, with $G(x)(1+\|x\|_\infty)^2\ge\xi$. Both terminal labels in the upper comparison use exactly the same retention test. The extra near-pole radius is $R_{351}$. The three products for the bounded criterion are supplied by `FreeEndpoint.eventually_windows` in the FreeEndpoint namespace. Its smallest radius exceeds or equals $R_{400}$ and the admissible root radius exceeds or equals $R_{350}$. `Narrow.narrow_cut` gives the required early survival ratio. The roots have equal $i$ coordinate. There is no reflection of a random ordered deletion.
* `MarkTransfer`, `PinHeld`, `PinPath`, `PinIncident`, `PinRestore`, `PinCharge`, `PinDebit`, `PinUpper`, `PinBudget` and `PinScale` give the four-label **upper** comparison unconditionally in Lean. Inside $R_{375}$ and outside $R_{365}$, first truncate the two components at the inner window and price the excursion error in both laws. Change the first pair under a joint test of the whole truncated observation. For the incident cost change the neighbour arm first, leaving mass at most one at the marked root. The other change costs at most a fixed reciprocal local correlation. Dense earlier holes are allowed. The eight incident edges, two assignments and interval of length $\beta$ give a multiplier $16\beta$. Cost bounds from the power and path estimates yield relative error $T^{-3}$ before taking the volume limit, up to an arbitrarily small volume slack. Pinning uses full denominators and deleted terminal labels have zero mass.
* `MarkMajorant`, `TerminalDiscard`, `PinPrice`, `PinAssembly`, `PinDiscard` and `PinTolerance` control all rejected legs using unrestricted masses. Rejected terminal mass per label is at most $C/T^2$ using $(1+N)^2\le32T^4\chi$, $R_{360}^2T^2\le8\chi$ and the sharp-length second moment bound. Write $\kappa=T^{-3}+2C/T^2$. Then $\kappa\le H/B$ and $2/T^2\le H/B$ eventually using only $B=O(T)$. Rejected pole mass is at most $H^2$ by the narrow far and weak leg bounds plus a near term $O((R_{360}/R_{351})^2)$. Both comparisons remain unnormalised until these costs are added.
* `ThinLoss`, `MarkTotals`, `MarkAssembly`, `MarkComparison`, `PinTotals`, `PinWindow` and `PinBubble` now suffice. Write $E_a=B-B(R_a)\le s_a B H$ from `Narrow.shell_bound`. The displaced square sum over retained marks is at most $4 E_{400}(E_{400}+O((R_{400}/R_{360})^2))\le4s_{400}(s_{400}+1) B^2 H^2$. Splitting the two close balls at $R_{400}$ here is essential to this estimate. An $O(1)$ bound for the near term does not imply the required order if $B H\to0$. The first error budget is $(W/B+2\kappa)E_{360}+2H^2$. The joint loss budget is $(\kappa+2/T^2)E_{360}+H^2+4Ds_{400}(s_{400}+1)H^2$. With $K$ at least the early survival constant and
$$
\max\{1,4((W+2)s_{360}+2),2(2s_{360}+1+4Ds_{400}(s_{400}+1))\}
$$
these are at most $KH/4$ and $(KH)^2/2$. This uses the leading price in both bounds. The fixed-pin lower comparison comes from `PinRemainderAt.lower`, with the displayed second premise and the signed one-pin comparison at the same inner and outer radii. It does not follow from the four-label upper bound.

All 23 additional modules listed in the four bullets, excluding the separately maintained imported results, passed the same pinned Lake build and fresh declaration audits. The PinBubble build after separating the radii completed 2965/2965. The 153 probes used full theorem and definition types and transitive axiom reports, with no dependency beyond propext, Classical.choice and Quot.sound. The fields of MarkRegion and PinRow and the definitions of MarkCosts, UniformLabels, UniformLower, PinRemainderAt and poleRemainder were also printed. These checks verify the implication, not the two remaining price inputs. The next issue is the extension term in the second premise when the displaced mark is close to the first component.
