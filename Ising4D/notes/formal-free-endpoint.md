# One endpoint test from free-volume currents

The physical issue is whether conditioning two currents not to meet changes the large displacement of their endpoints. The first-order estimate only bounds how much weight conditioning can add to a nonnegative test. The spatial amplitude needs a smaller error for the square of one coordinate. The results below isolate exactly where that stronger estimate enters. They give a **conditional** route to `eq:cap-first` and `eq:cap-second` of [the scalar argument](capped-endpoint.tex) and to `Endpoint.ClippedEstimate`. They do not establish `eq:TVend` or `eq:TVwave` for arbitrary joint tests.

## Passage to the actual free lattice

Use finite subsets $S$ of $\mathbb Z^4$ ordered by inclusion, $\beta\ge0$, $\sum G_\beta=\chi<\infty$, and fixed roots $a,b$. A source current has mass $W_S^{ax}$ divided by the sourceless partition function in the definition of $W$. Each terminal has the additional external weight $w=1/\chi$. Write $A$ for disconnection of $a,b$ in the sum. For $P=A$ or the whole space define
\[
 W_S(P,f)=w^2\sum_{x,y\in S} W_{S,S}^{ax,by}
      [\mathbf1_P f(x-y)] .
\]
If either root is absent the expression is zero. The masks precede any parity cancellation. Set $Q_S(f)=W_S(A,f)$, $T_S(f)=W_S(1,f)$, $M_S=T_S(1)$. In particular a missing terminal has no mass even if it has the same name as a missing root. No finite total is reset to one.

* [FreeEndpoint.lean](../formal/FreeEndpoint.lean) uses the lattice bond type `bonds S`, the finite graph `spinGraph S` and the scoped order `lexOrder`. The order compares the coordinates $0,1,2,3$ in that order. `lexOrder_lt` identifies the first differing coordinate. The inherited equality test is unchanged. `finiteApart_in` and `finiteTotal_in` give the displayed current formulas for `finiteApart` and `finiteTotal`. The full two-point law $G/\chi$ dominates each displaced terminal row by `leg_bound`, hence $M_S\le1$.
* For $e=b-a$ suppose $\sum_{x,y}|f(x-y)|G(x)G(y-e)<\infty$. This is exactly the majorant summability hypothesis, automatic for bounded tests under the standing assumptions. `finiteApart_tendsto` and `finiteTotal_tendsto` use pointwise convergence of the spin polynomials and the product majorant, with both labels translated by $-a$. Their limits are
  \[
  Q_e(f)=\chi^{-2}\sum_{x,y}f(x-y)J_\beta(0,x,e,y),\qquad
  T_e(f)=\chi^{-2}\sum_{x,y}f(x-y)G(x)G(y-e).
  \]
  The two direction averages give exactly `endpointAvg` and `unrestrictedEndpoint` by `finiteApart_average` and `finiteTotal_average`. `limitTotal_one` gives $T_e(1)=1$, and for $|e|_1=1$, `limitApart_one` gives $Q_e(1)=q$ by `q_fixed`. Direction symmetry is used only after the volume limit. In particular `finiteCov_tendsto` gives
  \[
  M_S Q_S(f)-Q_S(1)T_S(f)\longrightarrow
     Q_e(f)-Q_e(1)T_e(f).
  \]
  `conditioned_from_current` permits an extra additive error tending to zero along the free net separately in each direction.
* [EarlyLimit.lean](../formal/EarlyLimit.lean) proves `finiteLocalJ_in` and `finiteLocalQ_in`, equating the local box observations of [LocalQ.lean](../formal/LocalQ.lean) with the weighted detector masses of [TwoCut.lean](../formal/TwoCut.lean). Forbidden bonds are those with an endpoint outside the box. Extending the vertex type by isolated sites preserves the constrained paths, and `pairW_pad` handles the weights. This works even when the observation box extends outside $S$. The fixed-window limit $Q_{S,s}(1)\to q_R(\beta,e,s)$ now follows from `finiteLocalQ_tendsto`.
* [Unread.lean](../formal/Unread.lean) assumes the explicit infrared bound $G(v)(1+|v|_\infty)^2\le I$. The unit shell at $k\ge1$ has at most $80k^3$ sites. `infrared_box` gives $\sum_{|v|\le R}G(v)\le I[1+40R(R+1)]$. For a root of height at most $N$ the cost of failing to read its terminal from exterior counts is at most
  \[
  u(N)=I[1+40(2N+1)(2N+2)]/\chi.
  \]
  Indeed a terminal of height $\le N+1$ is within $2N+1$ of the root. `unread_cost` gives $2u(N)$ for a pair. The endpoint label may be inferred in each colour separately before testing any joint function of them.

## First order

Let $D_x$ be the single-colour functional $\sum_{y\in S}w W_S^{xy}$, and let $U$ read counts on bonds with both endpoints in $\Lambda_s$. Let $F$ read counts on bonds with both endpoints outside $\Lambda_N$. The product hypothesis `OneProduct` used here is
\[
   |D_x(UF)-D_x(U)D_z(F)|\le\delta,\qquad |U|,|F|\le1.
\]
For each nearest $e$, `ProductAt` requires this for roots $0,e$ with a common reference $z\in S$ for every sufficiently large $S$. The choice of $z$ can depend on $S$. `pair_from_product` and [CountMix.lean](../formal/CountMix.lean) give two-colour product error $4\delta+2(1-M_S)$. The two colours can be coupled by each of the tests. This is a restricted product comparison across the two spatial regions.

For $0\le f\le1$, relax $A$ to local disconnection at $s$. `early_bound` in [CutCosts.lean](../formal/CutCosts.lean) compares this local event multiplied by the actual endpoint test, incurring the loss of unread labels twice. Taking the free limit removes $1-M_S$. For $N\ge1$, `early_limit` gives
\[
 Q_e(f)\le q_R(\beta,e,s) T_e(f)+4\delta+4u(N).
\]
If $q_R(\beta,e,s)\le Kq$ for all eight directions, `conditioned_early` gives
\[
 \mu(f)\le K\rho_1(f)+(4\delta+4u(N))/q
\]
with $\mu=\mathrm{endpointAvg}/q$, $\rho_1=\mathrm{unrestrictedEndpoint}$. For `eq:cap-first` the intended pair of observation scales is $s=r_{-4},N=r_6$. Taking a larger inner box is legitimate by support inclusion. The comparison error, infrared bound and ratio $K$ are hypotheses.

## Common translation at the contact

[CommonShift.lean](../formal/CommonShift.lean) takes $0\le f\le1$ and the reference $r=\mathbb E[f(Z-Z')]$ for independent $Z,Z'$ of law $G/\chi$. In `atMark` at separated roots $c,d$, the mass $U_z(f)$ is the sum over **both** actual labels $x,y$ of the lexicographic contact charge in [Endpoint.lean](../formal/Endpoint.lean) multiplied by $f(x-y)$. The charge includes the original pair weights, the marked cluster and the difference of two remaining-domain correlations. `sum_atMark` proves $\sum_z U_z(f)=N_S(f)=T_S(f)-Q_S(f)$, and `atMark_one` identifies $U_z(1)$ with the integrated `siteMass`.

The assumption `MarkBounds` asks for three arrays $p_z,u_z,l_z$ satisfying
\[
 U_z(f)\le p_z r+u_z,\qquad
 U_z(1-f)\le p_z(1-r)+u_z,\qquad
 p_z-U_z(1)\le l_z .
\]
Write $P,U,L$ for their sums. Require $L\ge0,\ P+2U\le\theta,\ U+L\le\eta$. The natural price on a retained mark is the product of the two spin legs into the mark times the single comparison price. For an omitted mark one may take $p_z=l_z=0$, $u_z=U_z(1)$. The upper tests require no statement conditional on fixed endpoint labels. A lower bound only enters on integrating both of them.

Adding the upper bounds gives $N_S(1)\le\theta$. The first upper bound gives $N_S(f)-N_S(1)r\le U+(P-N_S(1))r\le U+L$. The other upper bound gives the reverse inequality with $1-r$ in place of $r$. This proves an error at most $\eta$ for the centred test. In `MarkedAt` any extra positive slack is allowed provided the bounds hold with that slack on **all** sufficiently large volumes. `mark_limit` removes the slack. The estimate is useful precisely when the full integrated price deficit is of second order. A first-order deficit gives only a first-order bound.

The reference $r$ does not depend on the mark because $(z+Z)-(z+Z')=Z-Z'$. There is a second cancellation when $f(v+d-c)=f(v)$ for all $v$. Then `ref_total` identifies $T_{d-c}(f)=r$ exactly by translating the two unrestricted labels. For a clipped coordinate square choose $c_i=d_i$. `far_from_marks` proves
\[
 1-Q_{d-c}(1)\le\theta,\qquad
 |Q_{d-c}(f)-Q_{d-c}(1)T_{d-c}(f)|\le\eta.
\]
This avoids a separate bound on the translation defect of $G/\chi$ for this test. The unproved analytical task in this step is to derive the three marked inequalities with their budgets on the actual lexicographic charge.
## The two-cut error budget

Use the notation for the pointwise inclusions in [formal-detector.md](formal-detector.md). [CutRates.lean](../formal/CutRates.lean) and [WindowMix.lean](../formal/WindowMix.lean) instantiate those inclusions on the actual lattice. The intended radii from [the scalar proof](capped-endpoint.tex), with $T/2=j+400H$ and $H=j^{1/100}$, are as follows.

| Declaration | Radii | Use |
|---|---|---|
| `Windows.s` | $r_{-4}$ | early local disconnection |
| `Windows.n,N₁` | $r_{60},r_{70}$ | all four roots, early event, exterior detector and both exterior changes of root |
| `Windows.C` | $r_{80},r_{85},r_{90},r_{95}$ | first $m,l,M,R$ |
| `Windows.N₂` | $r_{105}$ | compare $C.R$ with the later exterior event |
| `Windows.D` | $r_{110},r_{115},r_{120},r_{125}$ | second $m,l,M,R$ |
| `Windows.N₃` | $r_{150}$ | compare all data through $D.R$ with the endpoint test |
| $c,d$ | opposite sites of radius $\lfloor r_{50}\rfloor$ on a coordinate axis other than $i$ | transverse pair for the clipped square |

Each cut uses $2l,\lfloor M/2\rfloor$ as middle cross sections. `Ready` imposes the gaps $32m\le l$, $32l\le M$. At each $k=m,l,M$, `CrossingReady` requires $k\ge16$, $L(k)=(\log(k+2))^8\ge1$ and $k^{12}G_{\beta\exp(-L(k)/k^2)}(v)\le B$ for $k\le32|v|_\infty$. The constant $B$ here is unrelated to the bubble. A fixed critical softened envelope suffices by monotonicity in temperature. A cutoff obtained separately at each temperature without a bound on its variation would not justify the displayed moving radii.

Put $r(u,v)=\mathrm{neutralFactor}(B,I)u^2L(u)L(v)/v^2$, as in [NeutralRate.lean](../formal/NeutralRate.lean). `offCost_rate` applies the estimate with four identical marks and both graphs depleted by the same arbitrary set $K$. Both source factors equal one. `middleCost_rate` uses the undepleted graph and retains the product $G_S(a,x)G_S(b,y)$ at every terminal pair. Thus `bad_rate` costs
\[
 2r(C.m,C.l)+r(C.l,C.M)+r(D.l,D.M)+d_a+d_b
\]
where $d_a$ is the unnormalised one-colour terminal sum of failures of `Direct` at either cut. `later_rate` costs at most $1-Q_S(1)+2r(D.m,D.l)$ for the separated pair, by allowing the connection event and the two possible stray arms.

Let $\epsilon,\delta>0$, $\epsilon\le1$ and let $t_0$ bound each $d_x$. `ProductsAt` requires `OneProduct` with error $\delta$ for the three pairs $(n,N_1),(C.R,N_2),(D.R,N_3)$ at each root $|x|\le n$, with reference zero. `DetourAt` requires $d_x\le t_0$ on the same roots. All these bounds are required on sufficiently large finite volumes, at fixed temperature and radii. `row_eventually` gives missing mass at most $\delta$ by applying convergence of the unrestricted total to two copies starting at the same site. These conditions give paired product error $6\delta$ and paired movement error $8\delta$. The following scalar inequalities constitute the rest of `Costs`.

* $64\delta\le(q/2)\epsilon^2$ and $u(N_1),u(N_3)\le\delta$. This pays the two local centring errors $2(6\delta+2\delta)$, product error $6\delta$, and exterior change of covariance $4(8\delta)+2(2\delta+2\delta)$. The latter is multiplied by the earlier mass in the two-cut identity.
* $2r(D.m,D.l)+8\delta\le\epsilon/2$. If $1-Q_S(1)\le\epsilon/2$ at the separated pair, the later event has mass at most $\epsilon$ at both pairs by the paired movement bound.
* $2r(C.m,C.l)+r(C.l,C.M)+r(D.l,D.M)+2t_0\le(q/2)\epsilon^2$. This pays for all bad configurations, without dividing a source mass by a depleted correlation.

[LateLimit.lean](../formal/LateLimit.lean) uses $q_R(\beta,e,s)\le(1+\epsilon/2)q$ and $q_R\ge q$. Hence eventually $p_S=Q_{S,s}(1)\ge q/2$ and $p_S-Q_S(1)\le p_S\epsilon$ for the adjacent pair. `local_loss` bounds the intermediate event by this excess. At the separated pair use the sure event and $p=1$, paying $1-Q_S(1)$. `MarkedAt` with $\theta=\epsilon/4$ and $\eta=\epsilon^2/2$ ensures the bounds $\epsilon/2$ and $\epsilon^2$ on the finite separated loss and centred covariance respectively, once $S$ is sufficiently large. For $|f|\le1$, `two_cut_volume` gives
\[
 |M_SQ_S(f)-Q_S(1)T_S(f)|\le18p_S\epsilon^2.
\]
The coefficient is $8+1+8+1$ from the near cut, moved covariance, far cut and far covariance. Only then is the limit $p_S\to q_R$ used. Averaging and dividing by $q>0$ gives $27\epsilon^2$ by `conditioned_of_marks`.

[CutBridge.lean](../formal/CutBridge.lean) specialises the calculation to $f(v)=\min(v_i^2,R)/R$ at $R=(m_2+1/4)T^{3/8}$, the level used by [EndpointTail.lean](../formal/EndpointTail.lean). This level differs from $P_t^2$ in the scalar note. The detector and mark calculation allows either positive level. The later tail estimates in the two routes have distinct inputs. For $\epsilon\le K T^{-99/100}$, `clipped_rate` gives `ClippedEstimate i (27*K^2)`, weakening $T^{-1.98}$ to $T^{-15/8}$. The single-current products, detours, early ratio, mark estimates and quantitative hypotheses on the chosen scales must all be justified for those moving radii. This is the content of `CutData`. A theorem using that definition is conditional even when the transitive axioms contain only standard foundations.

## Build evidence

Lean 4.19.0 and the pinned Lake environment built the nine modules above with exit zero. `lake build Ising4D.formal.CutBridge` includes all nine. A fresh import with full names, `#check @` for each public theorem, `#print` for definitions, abbreviations and structures and `#print axioms` for each of these names produced 89 public theorem types and 28 other declarations. Of these 117, nine had no axiom dependencies and 108 used only `propext`, `Classical.choice` and `Quot.sound`. This local scan checks the elaborated dependency graph. The mathematical hypotheses and downstream use still require separate scrutiny.
