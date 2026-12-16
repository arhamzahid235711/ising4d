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

## Keeping the starred terminal normalisation

The temperature lemma concerns two specified sources. A terminal with weight $1/\chi_\beta$ varies with temperature and needs a separate argument. Here is the transfer used for the local versions of $q$ and $w$. Put $y=(Y,0,0,0)$ and let $a$ lie in $\Lambda_m$ with $m<Y$. In a finite volume $S$ let $v_\beta$ denote the signed starred test in the graph with profile $u$. Allow any deleted terminal set $X\subset\Lambda_m$. The weight is zero if the root or terminal is deleted and $1/\chi_\beta$ otherwise. Couplings in the inner observation may be arbitrarily reduced. Outside that observation the profile is one. Let $b_\beta$ be the same test pinned at $y$ with weight one. The signed test reads inside counts only and has absolute value at most one. All the displayed estimates scale linearly with its cap.

Introduce $p_\beta=G_\beta(y)$, $p=G_{\beta_c}(y)$ and $s_\beta=G_{S,\beta}(0,y)$ in the homogeneous finite volume. The fixed-weight annular comparison with outer test one gives
$$
 |b_\beta-s_\beta v_\beta|\le p_\beta\eta,\qquad |v_\beta|\le1.
$$
The first bound uses the *undepleted* finite-volume function $s_\beta$ on the product side. The factor $p_\beta$ comes from undoing the normalisation of the fixed terminal. Choose a second collar $M>Y$ with $tM^2\le1$. Apply the temperature comparison up to $Y$ with relative error $\delta$ and take $S$ large enough that $|G_{S,\beta_c}(0,y)-p|\le p\delta$. The critical spin ratio bound gives $G_{\beta_c}(y-a)\le2p$ uniformly on $\Lambda_m$. Consequently
$$
 |b_\beta-b_{\beta_c}|\le2p\delta,\qquad |s_\beta-p|\le2p\delta.
$$
Now $p_\beta\le p$ and $p>0$ by the coarse spin lower bound. These inequalities give
$$
 |v_\beta-b_{\beta_c}/p|\le\eta+4\delta .
$$
The order is important. Every error has a full mass factor before division. The upper critical object is a finite-volume test pinned at an ordinary site. No critical susceptibility appears. The same upper test works for two different deficits $0<s\le t$ with the same profile, masks and test. The starred variation is therefore at most $E=2\eta+8\delta$. Both volume cutoffs work simultaneously for all admitted masks, reductions and tests.

[TerminalFreeze.lean](../formal/TerminalFreeze.lean) and [FrozenArm.lean](../formal/FrozenArm.lean) prove the one-arm comparison. [FreezeGap.lean](../formal/FreezeGap.lean) supplies the pin, the spin ratio and both comparisons at the same scales. [FrozenPair.lean](../formal/FrozenPair.lean) telescopes in the two arms for *arbitrary joint tests* and obtains $2E$. In particular it gives this test bound on the full pair of count arrays read inside a fixed box under the limiting rooted two-arm law.

## Costs for local disconnection and local charge

Let $d\le m$, let $r\le l\le m$ with $r<m$, and write $\beta=\beta_c-t$, $\beta'=\beta_c-s$. Local disconnection in $\Lambda_d$ is a bounded joint test reading the inner counts. [FrozenContact.lean](../formal/FrozenContact.lean) gives
$$
 |q_{\beta,d}(e)-q_{\beta',d}(e)|\le2E .
$$
Here $q_{\beta,d}(e)$ uses roots $0,e$ with $\|e\|_1\le1$. For the contact integrals parameterise the incident bonds at both temperatures by the same fraction $v\in[0,1]$, using the couplings $\beta v$ and $\beta'v$. The graph modification then has the same profile even at zero coupling. The bound $2E$ applies uniformly to every deleted set inside $\Lambda_r$. The independent mark defining the deletion set is localised in $\Lambda_l$ at a separate cost. With the path bound $K$ of the detector estimate, the resulting difference of local charges is at most
$$
 16\beta(2E)+16|\beta-\beta'|
 +16\beta'\big(2E+4K\,\mathrm{pathProfile}(r,l)\big).
$$
The middle term pays the change of integration length. The last term pays for both temperatures and both arms of the rooted mark.

Finally write $T=\log(1/t)$ and
$R_a=\lfloor\exp(T/2-aT^{1/100})\rfloor$.
For every fixed $a>0$ set $r=R_a$, $l=m=R_{a/2}$, $Y=R_{a/3}$ and $M=R_{a/6}$. Each logarithmic gap dominates a fixed positive multiple of $T^{1/100}$ for sufficiently small $t$. The estimates in [TemperatureScale.lean](../formal/TemperatureScale.lean) absorb all fixed constants. [PriceMatching.lean](../formal/PriceMatching.lean) proves that for every $P\ge0$, all sufficiently small $t>0$, all $0<s\le t$, every integer $d\le R_a$ and all the indicated roots,
$$
 |q_{\beta,d}(e)-q_{\beta',d}(e)|\le T^{-P},\qquad
 |w(\beta,d,R_a)-w(\beta',d,R_a)|\le T^{-P}.
$$
The observation radii on the two sides are identical. These are precisely comparisons at a fixed inner scale and two temperatures. They give no estimate on the error of extending the detector to infinity. The latter is the separate survival-price problem.


## The separate wide-window cut in (gest)

The following is the working interface for the **finite cut comparison**. The first graph $j$ includes the incident integration and all retained holes, inside and outside. The masks $h,k$ account for absent roots and terminals in that graph. The additional holes $U$ are present only in the old graph. The masked full mass can be evaluated as `apart ... U`. Its two modifications correspond to the separate costs `sideLoss`. The intermediate test uses the graph $j$ itself. Its support is the first and last observation region, never the middle. The first row still has the full susceptibility normalisation. [PriceCut.lean](../formal/PriceCut.lean) proves the core detector inequalities for nonnegative finite rows. The lattice estimate below includes the raw bounds before taking any scale limit or averaging in a mark.

```lean
namespace IsingLattice.Gest
open IsingCurrent Price Detector FreeEndpoint
variable {S : Finset Site} {θ γ B I K : ℝ} {C : Cut} {l D d L r R : ℕ}
variable {j : bonds S → ℝ} {a b : S} {h k : S → ℝ}

structure Scales (θ B I K : ℝ) (C : Cut) (l D d L r R : ℕ) : Prop where
  detector : Ready θ B C
  inner : GapScale θ B I d r
  outer : GapScale θ B I (R+1) C.m
  route₁ : PathScales θ B I K l D
  route₂ : PathScales θ B I K D d
  returnPath : PathScales θ B I K C.M C.R
  order : l ≤ D ∧ D ≤ d ∧ d ≤ C.m ∧ C.R ≤ L

def upperError (B I : ℝ) (C : Cut) (d r R : ℕ) : ℝ :=
  2*crossRate B I C.m C.l +
    2*(gapError B I d r + gapError B I (R+1) C.m)

def lowerError (B I K : ℝ) (C : Cut) (l D d : ℕ) : ℝ :=
  routeError K l D d + crossRate B I C.l C.M + 2*(K*pathProfile C.M C.R)

theorem Scales.gest (g : Scales θ B I K C l D d L r R)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hh : PalmRule S γ h) (hk : PalmRule S γ k)
    (ha : spinRadius S a ≤ l) (hb : spinRadius S b ≤ l)
    (U : Set S) (hu : ∀ z ∈ U, r < spinRadius S z ∧ spinRadius S z ≤ R) :
    let H := spinGraph S
    let p := spinRadius S
    let old := Price.apart H j a b h k U
    let cut := Price.restricted H j a b h k p d C
    old ≤ cut + upperError B I C d r R ∧
    cut ≤ old + (sideLoss H j a b h k U + sideLoss H j b a k h U) +
      between H j a b h k {z | p z ≤ l} {z | l < p z ∧ p z ≤ L} +
      lowerError B I K C l D d
```

Here `Price.restricted G j a b h k p d C` is exactly
`Price.tested G j a b h k (avoid (Local G p d a b) (Exterior G p C))`.
The function `Price.tested G j a b h k P` is
`ConnectedHit.average h k (fun x y => pairEvent G j a x b y P)`. The detector is defined in [Detector.lean](../formal/Detector.lean). The geometric comparison uses no conditional probability or normalisation by a survival mass.


## Why this cut compares the two temperatures

Fix a deficit $t$, a second deficit $0<s\le t$ and $\gamma=\beta_c-s$.
Write $\alpha=T^{1/100}/T$, $\tau=T^{-3}$ and use the radii $R_a$ above, always
computed at $t$. For the mark estimate also impose $\log(1/s)\le 3T/2$.
The site norm in the boxes is the maximum norm. Limits in the volume $S$
run along all finite sets ordered by inclusion, after fixing the two deficits.

| Object | Radii, from inside out |
|---|---|
| Earlier price used to pay the error | $R_{455},R_{445}$ |
| Two collars for the cost of extending a local disconnection | $l=R_{405},D=R_{400}$ |
| Local disconnection, retained inner holes | $d=R_{395}, r=R_{385}$ |
| Uniform range for exterior starting sites | $R_{350}$ |
| Outer end of the interval of omitted holes | $R=R_{330}$ |
| Four walls of the exterior detector | $m=R_{320},\lambda=R_{315},M=R_{310},R'=R_{305}$ |
| Last radius in the annular charge | $L=R_{300}$ |

[GestScale.lean](../formal/GestScale.lean) establishes the inequalities
between these integer radii and both displayed error bounds with $\tau$
replaced by any fixed inverse power of $T$. The exterior event detects a
passage in the sum of the two counts outside radius $m$ between starting
sets that cross from $m$ to $\lambda$ in their respective colours.
A spurious passage when the roots are disconnected requires a stray
one-colour crossing. If the roots first connect inside $R'$ but outside
$d$, the cost is the difference of the two local masses. A connection
missed beyond $R'$ requires a middle crossing detached from the root
components or a failure of the one-colour path detector. This decomposition
is [PriceCut.lean](../formal/PriceCut.lean). The upper comparison in
[GestCut.lean](../formal/GestCut.lean) restores the middle holes on the
jointly read bonds after excluding stray crossings. The gap for the
outer collar starts at $R+1$, since incidences include bonds leaving
the last deleted layer. The reverse comparison retains the local
difference and the two ordered costs of adding the holes.

For the undepleted graph the difference between local disconnection
at $d$ and $R'$ is bounded by the short-window estimate. At a fixed
nearest-neighbour pair [GestQCut.lean](../formal/GestQCut.lean) obtains
$$
 |q(\gamma)-\mathrm{cut}_S|+
 |\mathrm{local}_{S,d}-q(\beta_c-t)|
 \le C\alpha q(\beta_c-t).
$$
The three approximations by finite masses each cost at most $\tau$.
Here $\tau\le\alpha q(\beta_c-t)$ by the elementary lower bound on $q$.
The joint factorisation in [GestFactor.lean](../formal/GestFactor.lean)
costs $2\tau$ in absolute mass. Denote by $E_S(W;a,b)$ the exterior
**failure** mass on the graph with holes $W$, at the indicated starting
sites, with both terminal rows masked and normalised by $\chi(\gamma)$.
It lies in $[0,1]$. After these bounds,
[GestQExterior.lean](../formal/GestQExterior.lean) divides by the
positive $q(\beta_c-t)$ to obtain
$$
 \left|\frac{q(\gamma)}{q(\beta_c-t)}-E_S(\varnothing;a,b)\right|\le C'\alpha
$$
uniformly in $a,b\in S\cap\Lambda_{R_{350}}$.

## From the cut to the integrated charge

Let $P$ have the infinite rooted Palm law at $0$ and $\gamma$.
Write $A(P)$ for the sites of $P$ lexicographically before $0$.
Use $X=A(P)\cap\Lambda_r$, $W=A(P)\setminus\Lambda_R$ and
$U=A(P)\cap(\Lambda_R\setminus\Lambda_r)$ in the two graphs.
The old graph omits $X\cup W\cup U$, the cut graph omits $X\cup W$.
All three masks are intersected with $S$ before erasure. At each $u$
between $0$ and $\gamma$, the incident bonds have coupling $u$ before
erasure. All other couplings are $\gamma$. The terminal weights remain
$1/\chi(\gamma)$ on surviving labels throughout.

The exact input [GestPricesAt.lean](../formal/GestPricesAt.lean) uses
the following estimate at each ordered incident pair $(a,b)$, with the
same requirement also at every pair within unit graph distance of $0$.
For each $u\in[0,\gamma]$ both the mean side cost and the mean annular
cost are to be bounded by
$$
 C\alpha\,\mathbb E[\mathrm{early}_u(a,b)]+\tau.
$$
The earlier test is the local mass at $R_{455}$ with only the earlier holes
up to $R_{445}$. Its rows include exactly the same terminal normalisations.
[GestEdge.lean](../formal/GestEdge.lean) uses both orders of the side bound.
Only the earlier test permits the exchange of the two arms in this step.
Thus the absolute error per edge is at most
$3C\alpha\,\mathbb E[\mathrm{early}_u(a,b)]+4\tau$. This factor three
counts three upper bounds for errors. It has no role in identifying a flow coefficient.

[GestProjection.lean](../formal/GestProjection.lean) takes the pushforward
of the Palm law by $P\mapsto S\cap P$. Each observable at this step is
unchanged by that projection. The resulting sum over subsets of $S$
commutes with the incident integral by finite linearity.
[GestSum.lean](../formal/GestSum.lean) and
[GestAveraged.lean](../formal/GestAveraged.lean) use at most eight incident
edges and two assignments on each edge. The additive error is therefore
$64\gamma\tau$. The old integrated mass has free limit
$g(\gamma)-\chi(\gamma)^{-2}$ by [GestOld.lean](../formal/GestOld.lean).
The subtraction is the isolated-site contribution and must be restored.

[GestIntegral.lean](../formal/GestIntegral.lean) replaces the restricted
integral by the finite local price at $X$ times $E_S(W;a,b)$ for any
$a,b\in S\cap\Lambda_{R_{350}}$, at a cost $32\gamma\tau$.
The finite local price tends uniformly to its free value over the
finite family of possible $X$. This costs at most $\tau$ after
increasing $S$. [GestSplit.lean](../formal/GestSplit.lean) separates
$P\cap\Lambda_r$ from $P\setminus\Lambda_R$ for arbitrary bounded joint
tests, first in finite exterior windows and then by truncating the
finite random component. [GestFree.lean](../formal/GestFree.lean) uses
the bound $16\gamma$ on the free local price to pay $(16\gamma+1)\tau$
for the product test. The old cost and the earlier price each have one
further $\tau$ approximation. This proves the exact error statement
of [GestResponse.lean](../formal/GestResponse.lean) under the fixed-$u$
price estimates,
$$
 \left|g(\gamma)-w(\gamma,d,r)\mathbb E E_S(W;a,b)\right|
 \le \chi(\gamma)^{-2}
    +3C\alpha\big(w(\gamma,R_{455},R_{445})+\tau\big)
    +(112\gamma+3)\tau.
$$
The exterior detector is still in finite volume. No assertion about an
infinite exterior law is needed. [GestAllowance.lean](../formal/GestAllowance.lean)
bounds the right side by $C'\alpha/B(t)$ if the earlier price is at most
$M/B(t)$, and then by $C'/(B(t)\sqrt{B(t)})$. The estimates
$\chi(\gamma)^{-2}\le64\tau$, $\tau\le\alpha/B(t)$ and
$\alpha\sqrt{B(t)}\le1$ follow from the elementary thermal lower bound
and coarse upper bound on the bubble. The two inputs remain explicit
in the types of the lemmas ending in 'of_prices'.

## Closing the two averaged comparisons

[PriceWindowActual.lean](../formal/PriceWindowActual.lean) proves
`Narrow.gest_prices` in that window. The earlier bound is
`Thermal.Physical.window_w455` from [WindowW.lean](../formal/WindowW.lean).
Applying both lemmas in [GestGExterior.lean](../formal/GestGExterior.lean)
gives `Gest.g_precise` and `Gest.g_exterior` with no remaining price
hypothesis. The volume threshold may depend on $t,s$. It works for
every pair of roots in $S\cap\Lambda_{R_{350}}$. The latter bound has
the form `QuarticExterior` of [ExteriorLimit.lean](../formal/ExteriorLimit.lean).

For the earlier **narrow** comparison the set of additional holes is
all earlier sites outside $\Lambda_r$. [FullAt.lean](../formal/FullAt.lean)
records an inequality for the Palm average at each incident bond and
each $0\le u\le\gamma$. The earlier price keeps this same value of
$u$. It is only after summing over the two assignments at each bond
and integrating in $u$ that one recognises the product of the scalar
multiplier $\theta$ and an ordinary $w$. If the additive error at a
single assignment is $\eta$, [FullStep.lean](../formal/FullStep.lean)
proves
$$
 w(\gamma,d,r)-g(\gamma)\le \theta w(\gamma,D,R)+16\gamma\eta .
$$
The left side before relaxation is larger by $\chi(\gamma)^{-2}$.
The proof first projects the mark to the finite lattice, so every
weighted sum and integral can be interchanged by finite linearity.
It takes the free limit for each fixed temperature and both pairs of
fixed cutoffs. This avoids any claim of uniform convergence in $u$
of the unintegrated local prices.

## Separating a pinned visit from a remote score

Take $z=0$ and let $a$ be an eligible fixed terminal at radii
$R_{360}$ through `farRadius s`, with the threshold of
[NarrowCosts.lean](../formal/NarrowCosts.lean). Write $\mu_a$ for the
finite-volume mixed visit mass `pinVisit`. Its two independent arms
have respective weights $1/G_\gamma(a)$ at $a$ and $1/\chi(\gamma)$
at every terminal. These are the infinite-volume denominators, even
when the graph is finite. Let $f$ be `localMark` at $d=R_{430}$ and
$r=R_{425}$. The scalar $\bar f$ is `markPrice`, computed on the
**two-star** row. For $0\le F\le1$ reading the component only outside
$\Lambda_{R_{390}}$, [PinCovariance.lean](../formal/PinCovariance.lean)
proves, at each fixed integer $n\ge0$,
$$
 \int fF\,d\mu_a\le \bar f\int F\,d\mu_a+T^{-n}.
$$
This comparison holds for all sufficiently small $t$, all $s$ in
the window, then all sufficiently large volumes uniformly in the
pin and the test. It is one-sided. No averaging of a conditional
mean over a rare event occurs.

Here is why this test has the required support. Replace the inner
component by reachability up to $m=R_{420}$. The path error applies
to both the mixed and two-star rows. For the exterior, select every
vertex reaching the sphere $c=R_{400}$ without going below it. A
root path from an outside vertex has such a segment up to its first
hit of that sphere. The only possible mistake is a vertex beyond
$e=R_{390}$ that reaches the sphere and is disconnected from the root.
This error is charged twice in [PinExterior.lean](../formal/PinExterior.lean).
The exterior detector reads only edges outside $M=R_{410}$, so the
annulus comparisons on $m,M$ apply to each arm. Their tensor product
is proved in [PinProduct.lean](../formal/PinProduct.lean) and
[PinProductRows.lean](../formal/PinProductRows.lean). The inner row
after comparison has both stars, while the outer row retains its pin.
With $\varepsilon$ the error per arm, $D$ the pinned row cap,
$K$ the path constant and $\Delta$ the surplus bound, the cost is at most
$$
 16\gamma\big(2\varepsilon+(D^2+1)K\,\mathrm{pathProfile}(r,m)+2\Delta\big).
$$
[PinCovarianceAt.lean](../formal/PinCovarianceAt.lean) first proves
the result with $f/(16\gamma)$, whose values lie in $[0,1]$.
The power bound absorbs the full cap and all four costs.

The nearby fringe of the displacement estimate has a different
bound. [PinFringe.lean](../formal/PinFringe.lean) uses the uniform
terminal comparison to get $G_\gamma(v-a)/G_\gamma(a)\le2$ throughout
the collar. The two other factors cost at most $(JI/l^2)^2$ by the
root and infrared estimates. A band of thickness $N\le l$ has at most
$1000Nl^3$ sites. The contribution is at most $2000(JI)^2N/l$,
which is at most $T^{-11}$ for $l=R_{400}$ and the rounded radius
at logarithmic scale $T/10$. This bound works before the volume limit.
