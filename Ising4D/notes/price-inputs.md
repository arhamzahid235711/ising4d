# How much transmission does the leading argument need?

This is a sufficient reduction for the zero-field argument through the susceptibility theorem. It accompanies [the survival audit](audit-survival.md) and its full joint estimates (5)–(7). The proof in that audit works for arbitrary bounded joint tests with the stated supports. Here the question is whether *all* those tests and *all* powers in the negligible error convention are needed to deduce the leading result. The answer below is conditional on the other analytic estimates named in that audit. It makes no claim about the supplementary theories.

## 1. A weaker interface

Write $J=\log N$ and retain the gap, graph, terminal and test conventions of [mixing](../proofs/mixing.tex). Set
\[
 \mu=\mathcal W_D^{p h^Y},\qquad
 \lambda=\mathcal W_{D_-}^{p h^*},\qquad
 \nu=\mathcal W_{D_+}^{b h^Y}.
\]
The exterior reference root $b$ is zero or a permitted displaced root. All weights use the **full** normalisers. Consider the uniform bound
\[
 \left|\int f(n_{\rm in})g(n_{\rm out})\,d\mu
    -\int f(n_{\rm in})\,d\lambda\int g(n_{\rm out})\,d\nu\right|
      \le C J^{-100}
 \tag{P}
\]
for all $|f|,|g|\le1$. Here $n_{\rm in}$ and $n_{\rm out}$ are the counts on $\mathcal I_n,\mathcal O_N$ respectively. The exponent 100 is a convenient sufficient value. The constants may depend on the fixed log-gap coefficients, the displacement coefficient and the fixed terminal lower bound. Use this estimate for $\delta\ge dJ^{1/100}$ with each fixed $d>0$. It suffices to take stars or admissible deterministic terminals. Both-side reductions are used in [flow](../proofs/flow.tex) with **stars**. This particular application requires the comparison at $n=r+2$, $N=r_{69}$, with inner modifications through $r$, exterior modifications beyond $r_{70}$, and exterior starting points $a=-b=\lfloor r_{50}\rfloor e_2$. The displaced-root coefficient can be $1/5$ for large $j$. The exterior test uses radii starting at $r_{80}$.

(P) controls a joint expectation. Estimates only for $f=1$ and $g=1$ would be insufficient. For example two equal fair signs and two independent fair signs have identical respective marginals but their expected products differ by one. Conversely, this argument does not upgrade (P) to total variation against arbitrary functions of both restrictions.

When the graph is full, use the two constant-test cases and the gradient ratio $G(p,h^Y)=1+O_A(J^{-A})$ in the applications to deduce the endpoint, root and covariance estimates for **product** tests with the same order $J^{-100}$. For the gradient ratio the log-gap between $p$ and a deterministic endpoint is at least $dJ^{1/100}$, absorbing every fixed logarithmic power. If $|Y|\gg N$ use monotonicity of $(\log x)^C/x$ for large $x$.

For a fixed number of independent currents, (P) applies to
$f(n_{\rm in}^1,\ldots,n_{\rm in}^k)g(n_{\rm out}^1,\ldots,n_{\rm out}^k)$
even if either function couples the different colours. To see this, telescope the product of measures by replacing the two restrictions of each current by its reference product. For a summand fix all other data. The test on the remaining current is exactly a product between the two regions. Integrate the bound against the other measures, whose masses are uniformly bounded by Griffiths and the terminal ratios. The error increases by at most $C_k\|f\|_\infty\|g\|_\infty$. This reasoning applies to a random graph only after its determining data have been fixed and only if the asserted uniformity covers that graph.

## 2. Why the mark does not force a general joint estimate here

In the notation of (5)–(7) in [the survival audit](audit-survival.md), the **full statements** there are stronger than necessary. For retained $P,u,e,v$ fix the first pair and its full component $K$. For part (i) the inner integral after switching at the second visit uses only the test $1/|H_K\cap H_L|$ as a function of $H_L$. Its comparison uses (P) with $f=1$ for the $b v$ current on $D_0-S$. The mass of the untested inner factor is still $M(S)=G_{D_0-S}(b,h^*)$ and cannot be discarded. The upper bound is
\[
 k_{bY}\left[M(S)\,\psi(H_K)+O(J^{-100})\right],
 \qquad
 \psi(H)=\int |H\cap H'|^{-1}\nu_v(dH').
\]
Here $H'$ has the full local law at $v$, independent of $S$. For part (ii) the corresponding upper bound is $M(S)\psi(H_K)+O(J^{-100})$ with $\psi(H)=1/|H\cap H_P|$, since $H_P$ is fixed.

Consequently the first marked integral in either case has the **product** test $M(S)\psi(H_K)$. Use the exact remote component exchange (3) of the audit for the $vX$ current. After this comparison its near and far restrictions are independent in the upper measure. Freeze them. Now $S$ is a function of the near counts of $p v$, and $H_K$ of its far counts. Apply (P) to that current, integrate, and use the exact adaptive upper bound (2). This recovers the price estimate with the same survival factor. The error was absolute relative to the full visit products throughout. No independence conditioned on $S$ is asserted.

In the remaining random row the true test is $U_{j'}(P)$ times the capped and displaced sum. The first factor is inner and the second exterior on the currents generating $P$. The two four-arm applications in [palm](../proofs/palm.tex) use products of capped counts and products of two indicators. In [endpoint](../proofs/endpoint.tex), even $f(X-Y)\mathbf1_O$ is a single exterior test up to the discarded near endpoints. These tests can all use the product rule above. In the thermal and quartic comparison the inner factor is a local disconnection indicator and the outer factor is an exterior indicator. For the remaining tests in [rates](../proofs/rates.tex) one uses either a single-region estimate or the capped product rule. The negative-moment input itself needs a separate proof. The reduction here assumes it, or uses the stated lower-tail proof with (P) in its correlation steps.

## 3. A finite error budget

The powers below describe one route through the leading proof with (P). They give ordinary polynomial errors for that route. They do **not** imply all the stronger superpolynomial intermediate assertions in the manuscript. Constants implicit in the chosen powers are uniform as $T\asymp j\to\infty$. Keep the original geometric bounds, including the superpolynomial temperature comparison, and $H=j^{1/100}$.

1. Use a shorter terminal and mark truncation $R_{\rm tail}=t^{-1/2}T^2$. The exponential bound with $L_*\le Ct^{-1/2}T$ implies $R_{\rm tail}/L_*\ge cT$. In particular $\sum_{|x|\ge R_{\rm tail}/2}G(x)^2=O_A(j^{-A})$ by shell counting. For the endpoint weights $G/\chi$, the same tail bound holds since $L_*^2/\chi\le CT^2$. For the finitely many fixed legs permit distances at most $2R_{\rm tail}$ and a full lower bound $G(y)\ge j^{-30}\langle y\rangle^{-2}$. This already forces $|y|<R_{\rm tail}/2$ for large $j$, since $G(y)|y|^2\le C(|y|/L_*)^2 e^{-c|y|/L_*}$ beyond that radius. A genuinely shorter thermal cutoff in the manuscript is unchanged.
2. At a mark, $\|k_Y\|_2\le Cj^{30}\sqrt B$. Every **original** product of two visit weights therefore sums to $O(j^{61})$, including the star case. Discard an intermediate leg below $j^{-80}\langle\cdot\rangle^{-2}$ term by term as specified in §4 of the survival audit. The cost against the other factor is at most $Cj^{61-80}=Cj^{-19}$ by the squared sums of the envelopes on the truncated range. Retained deterministic legs in local applications of (P) have displacement at least $r^{1/4}$, converting $j^{-80}$ to the admissibility condition with a fixed coefficient. All the inner, remote and terminal radii in those applications have $\log N\asymp j$. Thus the errors in the marked comparisons, each bounded by $Cj^{-100}$ times the full visit products, sum to $O(j^{-39})$. The boundary strip, nearby pole, detour and source-hit estimates continue to beat every inverse power.
3. For the random row $Y(P)$ of (10), retain just the third moment estimate. The chain argument gives
   \[
      \mathbb E_P Y^3\le Cj^{30\cdot 3+2\cdot30}B^3\le Cj^{153}.
   \]
   Each of the three visit weights costs at most $Cj^{30}$ in the envelope, and at most two deterministic terminals in the law of $P$ cost $Cj^{30}$ apiece. Cap at $j^{85}$. The discarded first moment is $\le Cj^{153-170}=Cj^{-17}$. The error with the cap in (P) is at most $Cj^{-15}$. The replacement of the earlier mean by its star version in (10) is multiplied by at most $Cj^{61}$ using the one-visit bound. The same cap works for the shifted row in the two estimates for the ordered halves, with room to spare. Thus a common $O(j^{-14})$ additive allowance suffices for the versions of parts (i)–(ii) used here, including the comparison with $\infty$ and both bond assignments. Part (iii) costs $O(j^{-100})$ pointwise before any extra multiplier. It is important that it is multiplied by the *same* mark indicator before summation.
4. The local critical transfers use bounded tests and a fixed number of currents. Near-critical matching has $O(j^{-14})$ absolute errors in the backward substitutions, with $q\ge c/j$ and $\eta=H/T\asymp j^{-0.99}$. Thus these errors fit inside $\eta/B$ and $\eta q$, and are still negligible for the amplitude recurrence after division by $q(j)$ or multiplication by $b_j$. The auxiliary-temperature comparison uses no division by $w(j)$.
5. In the upper comparison of endpoint differences, omitting the $j^{-30}$ small legs to $a,b$ costs at most $Cj^{-29}$ by Cauchy–Schwarz. A discarded star endpoint on the truncated range costs at most $Cj^{-30}R_{\rm tail}^2/\chi\le Cj^{-26}$ by summing its inverse-square envelope. Multiply the latter error and the pointwise upper comparison by $\sum_zG(a,z)G(b,z)\le B\le Cj$. The result is an $O(j^{-25})$ upper bound on the positive part of the signed difference of measures. For the lower bound in mass, multiply the $O(j^{-14})$ price errors by at most $Cj$. This is smaller than $\theta_j^2$, since $\theta_j\ge\eta$. The remaining convolution calculation is unchanged. The bounded covariance error $q\eta^2$ in the wave comparison is at least a constant times $j^{-2.98}$ in scale, so the other polynomial errors are small enough.
6. For the passage to unbounded tests one can truncate the endpoint difference at $4R_{\rm tail}$ in the maximum norm. Indeed, with $m_2\ge c\chi$, $k$ fixed and $Z$ of law $G/\chi$, one has
   \[
    \mathbb E\left[
       \frac{\|Z\|_2^{2k}}{m_2^k}
       \mathbf1_{\{|Z|>R_{\rm tail}\}}\right]
       \le \frac{C_k L_*^{2k+2}}{\chi m_2^k}
                    e^{-cR_{\rm tail}/(2L_*)}
       \le C_k T^{2k+2}e^{-c'T}.
   \]
   The shifts by $a,b$ of the two chosen roots are smaller than $R_{\rm tail}$ by a gap. A difference larger than $4R_{\rm tail}$ requires at least one of the independent centred endpoints to exceed $R_{\rm tail}$. The same exponential bound with a polynomial factor follows by summing over the larger one. The retained test $\|X-Y\|_2^{2k}/m_2^k$ costs at most $C_kT^{4k}$. For the moment induction up to $k=8$ this multiplies only the $O(j^{-100})$ mixing errors and geometric exceptions. The weaker positive-part error of step 5 is used with $k=1$ only, so after multiplication by $T^4/q$ it is $O(j^{-20})$. This suffices for the first moment-ratio differential bound. The eighth moment of the normalised quadratic test is the highest one needed for the stated Hölder step. The all-$k$ moment assertion is outside this finite-power reduction.
7. In the joint-loss estimate take $0<\kappa<1$ by decreasing the inverse-moment exponent if necessary. All external terminals there are stars. For the two diagrams in `eq:Uvisit`, truncate the auxiliary $y$ at $3R_{\rm tail}$ and the first mark at $R_{\rm tail}$. The four-leg product sums to at most $Cj^2$ by two Cauchy–Schwarz bounds, also when one of its legs is replaced by the inverse-square envelope on the truncated range. Thus a discarded small internal leg costs $O(j^{2-80})$, and the retained local endpoint comparisons cost $O(j^{2-100})$. These errors fit in both $\Omega B^{-1-\kappa}$ and $\Omega^2/B$ since $\Omega\ge H$ and $B\le Cj$. The same reasoning applies to the one-visit products in the marked Hölder estimate. The flow errors are absorbed by $H/B^2$ and $q(j)H/B$ in the original two recurrences.

This establishes a **sufficient** set of powers. Smaller fixed exponents may suffice with a different truncation or additional localisation. The continuity arguments for the critical arm laws take fixed $N$ first. In the Palm lower-tail iteration $\log N$ need not be comparable with $T$, and (P) is then used directly in $J=\log N$. Its error is stronger than $O((\log N)^{-2})$ there. None of these applications compares a normalised probability on a possibly disconnected domain with a probability on the full graph.
