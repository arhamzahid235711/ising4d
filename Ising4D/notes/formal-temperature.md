# Uniform change of temperature in a finite observation window

This note gives a proof of Lemma (tempTV) and the exact error before taking a logarithmic gap. All upper masses refer to the unrestricted lattice at the **stronger** temperature parameter. A bond reduction can be arbitrarily dense, and can set a coupling to zero.

## What the free-law theorem says

Take $A,\varepsilon>0$ and $P\ge0$. For all sufficiently large $\log Y$ assume
$$
 1\le m<Y,\qquad
 (\log Y)^\varepsilon\le A\min\{\log(Y/m),(\log Y)/2\},\qquad
 0\le t\le\beta_c,\qquad tY^2\le1 .
$$
Use two points $a,y$ within max distance $m$ of any centre $o$. Let $u$ be any bond profile with values in $[0,1]$. For a test $|F|\le Z$ of the counts in the box of radius $m$, write $W^{ay}_{s u}(F)$ for the free current integral divided by the sourceless partition function. Then
$$
 |W^{ay}_{(\beta_c-t)u}(F)-W^{ay}_{\beta_c u}(F)|
 \ \le\ ZG_{\beta_c}(y-a)(\log Y)^{-P}.
$$
The statement uses a common profile $u$ at both temperatures. This includes varying one set of bonds in a fixed proportion to $s$. A repeated terminal gives the sourceless law. If the graph is intended to delete designated vertices, multiply by the indicator that the terminals are alive before forming their parity mask.

[TemperatureTV.lean](../formal/TemperatureTV.lean), theorem IsingLattice.Temperature.tempTV, proves this for arbitrary signed joint tests of the counts. Its window convention also allows a forward bond whose first endpoint is at distance $m$ and whose other endpoint is at distance $m+1$. No upper bound on $\log(1/t)$ enters. For the notation in the paper take $m=N$ and use an integer collar $Y$ just below $N\exp(c'H)$, with $0<c'<c$. Thus $\log Y\asymp j$ and the minimum in the display is bounded below by a fixed positive multiple of $j^{1/100}$. The threshold is chosen before $t,u,F,o,a,y$. An extra factor $j^p$ in the test bound costs $p$ powers of the logarithm.

## A finite Gibbs inequality replaces the second derivative

Write $Z_J$ for the sourceless current sum in a finite graph, $G_J(A)$ for a spin product, and $G_J(e)$ for the two-point function between the ends of $e$. For nonnegative profiles $J,K$ put $L_e=\sqrt{J_e K_e}$ and $r=Z_L/\sqrt{Z_J Z_K}$. Direct multiplication of factorial weights gives
$$
 \sum_n\sqrt{W_J^A(n) W_K^A(n)}=G_L(A)r.
$$
The sums run over all nonnegative counts. [Hellinger.lean](../formal/Hellinger.lean) proves the identity as a convergent sum, including different zero sets of the couplings. The sourceless case gives $0<r\le1$. If $J\le K$, monotonicity yields $G_J(A)\le G_L(A)\le G_K(A)$. For $G_K(A)\le M$,
$$
 \sum_n(\sqrt{W_J^A(n)}-\sqrt{W_K^A(n)})^2
 \le G_K(A)-G_J(A)+2M(1-r).
$$
Cauchy–Schwarz bounds the squared variation against any test of absolute value at most one by $4M$ times the right hand side.

The spin Gibbs tangent at $J$ gives
$$
 \log Z_L-\log Z_J\ge\sum_e(L_e-J_e)G_J(e).
$$
Indeed sum $\log(p_L/p_J)\le p_L/p_J-1$ against the spin probability $p_J$. Every spin weight is strictly positive, including at zero couplings. The factors $2^{|V|}$ relating the spin and current partition functions cancel. Applying the same inequality at $K$ and using $1-r\le-\log r$ gives
$$
 2(1-r)\le\sum_e\left[
  (K_e-L_e)(G_K(e)-G_J(e))
  +(\sqrt{K_e}-\sqrt{J_e})^2G_J(e)\right].
$$
[GibbsTangent.lean](../formal/GibbsTangent.lean) proves these inequalities. They need only endpoint correlations. In particular there is no logarithm of a vanishing coupling.

## Paying only for active bonds

Take $J=\beta u$, $K=\gamma u$ with $0\le\beta\le\gamma$, $\gamma>0$ and put $t=\gamma-\beta$. For this paragraph suppose all active bonds have both endpoints in the box of radius $R$. The finite bond rule and monotonicity give, with $G=G_\gamma$ the full homogeneous free two-point function,
$$
 G_K(a,b)-G_J(a,b)\le t\sum_{e=vw} u_e
       [G(a-v)G(b-w)+G(a-w)G(b-v)] .
$$
The sum counts each unoriented bond once. For $a,b$ in the same box, $2xy\le x^2+y^2$ and degree eight bound the coefficient of $t$ by $8\sum_{z\in\Lambda_{2R}}G(z)^2$. With the infrared constant $C$, a dyadic sum bounds this by $L_R=8\,\mathrm{bubbleBudget}(C)(1+\log(2R+1))$. Also $\sum_e u_e\le V_R=4(2R+1)^4$. Since $(\sqrt\gamma-\sqrt\beta)^2\le t^2/\gamma$, the partition loss satisfies
$$
 2(1-r)\le t^2(L_R+\gamma^{-1})V_R .
$$
[ProfileTemperature.lean](../formal/ProfileTemperature.lean) proves the finite-profile estimate. [BoxResponse.lean](../formal/BoxResponse.lean) proves the uniform lattice bounds using the finite-radius bubble, so the upper endpoint may be critical.

## The two truncations and the limiting order

Start in any larger finite volume. Cut the bonds meeting the exterior of the radius-$R$ box, keeping isolated vertices. At either temperature the signed variation of the observation is at most
$$
 E_R+2 M\,\mathrm{gapError}(B,C,m,R).
$$
Here $B$ is the tail constant of GapScale. For a pair use $E_R=\mathrm{hitExitFactor}(B,C)\log^8(R+2)/R^2$ by the deletion and exit estimates. For a sourceless current take zero. The partition defect multiplies $M$, with no loss from the number of deleted bonds. A single cut uses GapScale.sgdom_gap_tv and exitbox_rate.

Write $E_R\le M e$ and bound the change of source mass after cutting by $M d$, for instance $M d=t L_R$ for a pair or zero for no sources. With test cap one the complete variation bound is
$$
 M\left[2(e+2\,\mathrm{gapError})+
     2\sqrt{d+t^2(L_R+\gamma^{-1})V_R}\right].
$$
[TemperatureGap.lean](../formal/TemperatureGap.lean) proves it before any limit. [TemperatureCylinder.lean](../formal/TemperatureCylinder.lean) passes to the free cylinder laws. It also handles joint two-current tests with different profiles by telescoping the two integrals, paying the sum of the relative prices times the product of the upper masses.

Finally take $\gamma=\beta_c$. The coarse lower bound at distance at most $2m$ follows from the lattice DP inequality. Use an integer dilation $D$ with $D(2m)\le R$, $DR\le Y$ and $(1+\log(2+Y))^{16}\le D$. Then [TemperatureRate.lean](../formal/TemperatureRate.lean) bounds each relative cost inside the display, before taking the square root, by a fixed constant times $D^{-1}$. The bound $t R^2\le D^{-1}$ is sufficient. Grid.fit supplies the dilation at least $(\log(2+Y))^{\max(16,2P+2)}$ in the stated gaps. A fixed minimum radius required for GapScale can be absorbed by enlarging $m$ internally. This proves the claimed bound in the full upper mass. No subgraph correlation has been inverted.
