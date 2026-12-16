# Mathematical context of the frozen manuscript

Read this as a map of the candidate argument. Equations marked by TeX label can be opened in [the source index](LABELS.md). [The statement index](STATEMENT_INDEX.md) reproduces all 44 named statements. The detailed proofs, standing hypotheses and exceptions are in [the manuscript](../Ising4D/manuscript.tex). No new estimates were developed during preservation.

## The model and what is known independently

Use free boxes in $\mathbb Z^4$, spins in $\{-1,1\}$ and density proportional to $\exp(\beta\sum_{\{x,y\}:x\sim y}\sigma_x\sigma_y)$, each unordered bond once. At zero field take the free thermodynamic limit first. Write $\beta_c$ for the spontaneous magnetisation threshold, $t=\beta_c-\beta>0$, $T=\log(1/t)$, $G(x,y)=G(y-x)=\langle\sigma_x\sigma_y\rangle$, $\chi=\sum_xG(x)$, $F(t)=1/\chi$. A circle indicates the free critical value. The target is $t\chi/T^{1/3}\to A\in(0,\infty)$. Distinguish the derivative in $t$ from that in $\beta$. All log scales in the paper use natural logarithms.

Use $|x|=\|x\|_\infty$, $\Lambda_r=\{x:|x|\le r\}$ with floor rounding, $e=e_1$, $S_r=\sum_{\Lambda_r}G$, $B_r=\sum_{\Lambda_r}G(x)^2$ and $B=B_\infty$. Fourier convention $e^{-ik\cdot x}$. $G^k(a,b)$ with two indices denotes a matrix power. In particular $G^2(0,0)=B$. The ordinary bubble is distinct from the visit sum below.

The [literature register](../Ising4D/literature.md) gives versions and hypotheses. The starting comparison recorded there is $1/8\le t\chi\le C(1+T)$. The search did not locate a proof for this spin law. The search itself cannot certify priority. [Inputs](../Ising4D/known_results.tex) include sharpness, Griffiths, axial/diagonal comparison, $G(x)\lesssim(1+|x|)^{-2}$, $0\le\widehat G(k)\lesssim |k|^{-2}$ away from zero, and the reflected lower bound of Duminil-Copin and Panis in the appropriate sharp-length range. $L_*$ uses a finite set containing zero of diameter at most $2k$ with $\beta\sum_{x\in S,y\notin S,x\sim y}G_S(0,x)<1/2$. Check `eq:DPinput` before changing its range. The draft derives gradient and sliding bubble control (`eq:grad`, `eq:slide`) and a $\log\log R$ lower bound (`lem:hardy`) inside its stated window. No exact amplitude is assumed here. The weakly coupled continuous-spin result of Bauerschmidt, Brydges and Slade does not supply a comparison for Ising spins. The Panis mass preprint is recorded separately.

## Current measures, visits and deletion

See [sections 3–4](../Ising4D/lemmas.tex). On a finite graph $D$ assign nonnegative counts $n_f$ with weight $\prod_f J_f^{n_f}/n_f!$, $0\le J_f\le\beta$. The odd boundary is $\partial n$, vertex strings indicate symmetric difference, and $Z^A$ sums weights with $\partial n=A$. Then $Z^A/Z^\varnothing=\langle\sigma_A\rangle_D$. $\mathbb P^{A,B}$ normalises each independent colour separately. $\mathcal W^{A,B}$ divides by $(Z^\varnothing)^2$ and has mass equal to the product of the correlations. Zero source mass is handled before division. At a fixed labelled total, a toggle must be valid for the entire class on which the weight-preserving bijection is made.

$W_D^{ax}(K)$ is the $\mathcal W_D^{ax,\varnothing}$ mass that the component of $a$ in the sum is $K$. Thus it includes a sourceless supplement. Deleting $K$ means the induced complement, with removed terminal contributions zero. For $C_a$ the component and $A_K^D=G_D-G_{D-K}$, the formulas in `eq:one`, `eq:two`, `eq:Jdef` and `eq:exchangeI` are

$$
\begin{aligned}
\sum_{K\ni v} W_D^{ax}(K)&=G_D(a,v)G_D(v,x),\\
\sum_{K\supset\{u,v\}} W_D^{ax}(K)&\le G_D(a,u)G_D(u,v)G_D(v,x)+(u\leftrightarrow v),\\
I_D(a,x;b,y)&=-U_{4,D}(a,x,b,y)/2=\sum_K W_D^{ax}(K)A_K^D(b,y),\\
J_D(ax,by)&=G_D(a,x)G_D(b,y)-I_D(a,x;b,y)=\sum_K W_D^{ax}(K)G_{D-K}(b,y).
\end{aligned}
$$

Here $I$ and $J$ are the respective connection and disconnection masses of two source currents. $J_D$ is distinct from a bond strength. Repeated labels matter even when the corresponding mod-two boundary vanishes. The single-set bound is $0\le A_K^D(x,y)\le\sum_{v\in K}G_D(x,v)G_D(v,y)$. The clock construction on depleted graphs gives $L_s^D(x,y)=\sum_K W_D^{xy}(K)e^{-s|K|}$ and $\partial_s L_s^D(x,y)=-\mathbb E_D(G_{D_s}^2)(x,y)$. The broader stochastic transport attempt is archived in [firstproof](../scratch/firstproof/transport.tex).

Use $h^*(x)=1/\chi$ even on reduced graphs. A weighted terminal from $a$ in the full lattice has law $G(a,x)/\chi$. Under $\mathbb Q=\mathbb P^{0*,e*}$ the two terminals are independently chosen. $A_R$ here is disconnection of $0,e$ in the sum restricted to $\Lambda_R$, $q_R=\mathbb Q(A_R)$, $q=q_\infty=\lim_R q_R$. The derivative of a spin pair in an edge is the sum of two disconnection masses. Summing orientations gives

$$\partial_\beta\chi=8\chi^2q,\qquad F'(t)=8q,\qquad
g=\chi^{-4}\sum_{x,y,z} I(0,x;y,z).$$

The conventional coupling using $|\sum U_4|/(\chi^2\xi^4)$ is $2g\chi^2/\xi^4$. In this convention the draft obtains $1\le B/\chi+8\tanh(\beta) B q$ and $q\gtrsim B^{-1}$ near criticality. The support-bridge bound `prop:pivlower` is $4Bg\ge(\chi^{-1}+4\sinh(2\beta)q)^4\ge(8\beta q)^4$. Its input uses the bridge and single-current size calculation. Lean verifies the abstract overlap inequality only.

## Spatial separation and the inverse intersection

[Crossings](../Ising4D/proofs/crossings.tex) uses thinning and neutral components. The latest [mixing](../Ising4D/proofs/mixing.tex) comparison permits the graphs to agree only on the intervening annulus. With $L(m)=\log^8(2+m)$, inner and outer modifications $E,F$ separated by $M\ge256m$, $\epsilon=C L(m)L(M)(m/M)^2\le1/2$, `lem:partgap` claims

$$1\le ZZ_{-E-F}/(Z_{-E}Z_{-F})\le(1-\epsilon)^{-1}.$$

The proposed switch exchanges whole components meeting the outer change when there is no connecting component to the inner change. This is also used to localise temperature comparison to a finite box for a Hellinger estimate (`lem:tempTV`).

For $2\le n<N\le\rho_2=t^{-1/2}T^{-4}$, $J=\log N$, $\delta=\min(\log(N/n),J/2)$, $K=\delta^{1/4}$, `thm:gap` requires $\delta\ge dJ^\eta$ with fixed $d>0,0<\eta\le1$. Inner and outer restrictions of the unnormalised one-arm mass are compared with their respective one-sided reductions with total variation error $O(e^{-cK})$. Check the list of terminal weights in the theorem's preamble. Deterministic $h^y(x)=\mathbf1_{x=y}/G(y)$ requires $|y|\ge N$ and $G(y)\ge c_0(1+|y|)^{-2}(\log(2+|y|))^{-C_0}$. The real tilt $h^\lambda(x)=e^{\lambda\cdot x}/C_\lambda$ requires $C_\lambda=\sum_x G(x)e^{\lambda\cdot x}<\infty$ and $\|\lambda\|_2N\le C_0$. Repeated insertion uses the same first current with separate supplements, $\lfloor K^3\rfloor$ bands, capped normalised visits $\widetilde V_i\le K^2$ and residual $\prod_{l<i}(1-K^{-2}\widetilde V_l)$. The argument uses a many-visit chain bound with growing constants. Appendix A's stronger result replaces the gap threshold by $C_2(\log J)^4$ and error by $C e^{-c\delta/(\log J)^3}$. It is downstream of the base mixing argument.

For [the Palm law](../Ising4D/proofs/palm.tex) write
$$\mu(K)=\chi^{-2}\sum_{x,y}W^{xy}(K),\quad \mu_p(K)=\mathbf1_{\{p\in K\}}\mu(K),\quad m(v)=\mu_0(v\in K),\quad\bar B_R=\tfrac14\sum_{|v|\le R}m(v)^2.$$
Only $\mu_p$ is a probability, equivalently the component law in two independent weighted arms at $p$. $G\le m\le2G$ suffices. For independent $K,K'\sim\mu_p$, let $X=|K\cap K'|$. The draft's annular Laplace transform for the count in $r<|x-p|\le R$ scaled by $2\bar B_R$ is $[(1+s\bar B_r/\bar B_R)/(1+s)]^2+o(1)$ for fixed $s\ge0$ in `prop:annular` for $R\to\infty$, $0\le r<R\le\rho=t^{-1/2}T^{-100}$. The merger calculation and the small-count iteration have different roles. The claimed limiting law $X/(2\bar B)\Rightarrow\mathrm{Gamma}(2,1)$ has density $xe^{-x}$ on $x>0$. A separate lower-tail argument yields $2\bar B\,\mathbb E(1/X)\to1$, $g\le(1+o(1))/(2\bar B)$ and `eq:localinverse`, $\mathbb E X_{\rm loc}^{-1-\kappa}\lesssim B_s^{-1-\kappa}$ for the stated four arms and their $s^\delta$ local components. Appendix G's later comparison of the two bubbles plays no role here.

## The proposed leading zero-field proof

For $p\in P$, let $P_{<p}$ be the lexicographically earlier sites. The [ordered cost](../Ising4D/proofs/charges.tex) is
$$ C(P,p;x,y)=G_{(P_{<p})^c}(x,y)-G_{(P_{<p}\cup\{p\})^c}(x,y). $$
These telescope to $A_P$. Interpolate the incident strengths at zero from $0$ to $\beta$ in the graph with holes $V$. The integral $c_s(V;f,g)$ uses both orientations of every neighbouring bond with disconnection tested in $\Lambda_s$ (`eq:localcost`). For $s=\infty$ add $f(0)g(0)$ at the isolated site. The letter $g$ in this bilinear notation may denote a terminal function.

The main window uses $H=j^{1/100}$, $r_i=\exp(j+iH)$, $r=r_0$, $j+300H\le T/2\le2j$, $\eta=H/T$, $\theta_j=(B-B_r)/B+\eta$, $\tau=(B-B_r+H)/B$. Set $b_j=B_r^\circ$, $q(j)=q_{r_{-4}}^\circ$ for the local critical infinite-arm disconnection test, $U_j(P)=c_{r_{-4}}(P_{<0}\cap\Lambda_r;h^*,h^*)$ and $w_j(t)=\mathbb E_{\mu_0} U_j$. The critical $w(j)$ is a finite test described in [narrow.tex](../Ising4D/proofs/narrow.tex). Both arms end at $y_j=\lfloor r_{10}\rfloor e$, the component is read within $\Lambda_{r_2}$ and the contact terminal is $\mathbf1_{y_j}/G^\circ(y_j)$. Disconnection remains local even when labels coincide.

* `eq:testremote` and `lem:sandwich` handle marks and local tests. [Proposition 11.1](../Ising4D/proofs/comparison.tex) keeps a factor from earlier survival in the bound on changing a cutoff or adding holes. Inspect what remains of the near deleted set for the second arm. When $T/2\le j+C_0H$ in the window, `prop:narrow` gives $w_j(t)\lesssim1/B$, $|w_j(t)-g|\lesssim\eta/B$ and $q_{r_{-4}}(t)=q(1+O(\eta))$. `eq:criticalw` transfers local tests to criticality with negligible additive errors.
* For $r_{30}\le|a-b|\le r_{80}$ project a joint encounter onto the difference $X-Y$ of endpoints. A common translation drops out. `eq:TVend` compares its mass measure with $w(j)\sum_zG(a,z)G(b,z)$ times the difference law of two independent $G/\chi$ variables to $O(\theta_j^2)$ in variation. The narrow estimate `eq:TVwave` claims $\|\mathbb Q(X-Y\in\cdot,A_\infty)-q\mathbb Q(X-Y\in\cdot)\|\lesssim q\eta^2$. Uniform moments are required to pass from bounded tests to spatial moments. With $M_{2k}=\sum_x x_1^{2k}G(x)$ the draft obtains $D=M_2/\chi^2=D_*+O(T^{-1/2})$, $0<D_*<\infty$.
* The subsequent Fourier comparison and spatial inversion in [section 14](../Ising4D/proofs/spatial.tex) propose $\widehat G(p/\sqrt\chi)/\chi\to(1+D_*\|p\|_2^2/2)^{-1}$, $G^\circ(x)\sim(2\pi^2D_*\|x\|_2^2)^{-1}$, $B\sim b_*T$, $b_j\sim2b_*j$, $b_*=(4\pi^2D_*^2)^{-1}$. This ordering avoids assuming the exact bubble in the endpoint estimate.
* In [section 15](../Ising4D/proofs/rates.tex) $p_j=w(j)(B-b_j)$. The proposed first-order loss is $p_j$ for an outer encounter. An ordered earlier part costs $p_j$ for each of two further arms. The equal half contributions use separate upper bounds plus a total and an estimate of joint losses. For some fixed $0<\gamma<1$ put $E_j=\tau^{1+\gamma}+H/B$. The output in [section 16](../Ising4D/proofs/flow.tex), up to negligible additive terms in each line, is
$$q=q(j)[1-p_j+O(E_j)],\qquad g=w(j)(1-3p_j)+O(E_j/B).$$
The quartic error is additive. No lower bound on $w(j)$ is available at this step.

Choose $j_{i+1}$ by the first integer radius where $B^\circ$ increases by at least $(b'_i)^{3/4}$, $b'_i=b_{j_i}$. Use the two local comparisons at $T_i/2=j_i+400j_i^{1/100}$ and at the next temperature. Set $d_i=b'_{i+1}/b'_i-1$, $u_i=b'_i w(j_i)$, $v_i=q(j_i)$. The proposed recursions are
$$u_{i+1}=u_i+d_i u_i(1-3u_i)+O(d_i^{1+\gamma}),\qquad v_{i+1}=v_i[1-d_i u_i+O(d_i^{1+\gamma})].$$
Here $\sum d_i=\infty$ and $\sum d_i^{1+\gamma}<\infty$. The pivotal comparison is used to exclude convergence of $u_i$ to zero. The log-amplitude argument needs absolute summability of the increments of $\log v_i+\tfrac13\log b'_i$. Boundedness would be insufficient. Interpolation then claims $Bg\to1/3$, $qB^{1/3}\to Q\in(0,\infty)$. Using $F(0+)=0$ and integrating $F'=8q$ gives the [candidate main result](../Ising4D/proofs/thermal.tex)
$$A=b_*^{1/3}/(8Q),\qquad\chi\sim A t^{-1}T^{1/3},\qquad \xi_2^2=(8\chi)^{-1}\sum_x\|x\|_2^2G(x)=D\chi/2.$$
The drift alone does not identify the lattice amplitude. Nothing in this chain requires differentiating an asymptotic equivalent.

## Separate extensions

Exact domains, rates and constants are in the [statement index](STATEMENT_INDEX.md) and source preambles.

* The exponential mass starts from $m_\beta(x)=-\lim_n n^{-1}\log G_\beta(nx)$ on lattice vectors and uses the homogeneous extension. Section 18 proposes $\sqrt\chi\,m_\beta(v)=\sqrt{2/D_*}+O(T^{-1/4})$ for Euclidean unit $v$ via opposite tilts. Section 19 proposes $c_V=\beta^2\partial_\beta\sum_{i=1}^4\langle\sigma_0\sigma_{e_i}\rangle\sim96\beta_c^2 Q^2(b_*T)^{1/3}$.
* Appendix B restricts displacements to $|z|=1$, strengths $\lambda_{\|z\|_1}$, $1=\lambda_1\ge\lambda_2\ge\lambda_3\ge\lambda_4\ge0$, with both polynomial inequalities `eq:cross1` and `eq:cross2` on the full cubes. No general finite-range claim follows.
* For homogeneous $h>0$, $\ell=\log(1/(t+h^{2/3}))$, Appendix C proposes $h\sim tM/(A\ell^{1/3})+M^3/(9b_*\ell)$ and $\chi_h^{-1}\sim t/(A\ell^{1/3})+M^2/(3b_*\ell)$. C–E include positive-profile bounds, the field covariance and the scaled equation $-(D_*/2)\Delta u+su+u^3/9=f$ in the stated nonnegative profile class. The moderate-deviation result has its own hypotheses.
* F treats the sharp four-point tree expression. G claims $m(v)/G(v)=2-\zeta(3)/(3\log^2|v|)(1+o(1))$ for $|v|\to\infty$, $|v|/\sqrt\chi\to0$ and at criticality, and $B-\bar B=C_m-4 b_*\zeta(3)/(3T)+o(T^{-1})$. H–I cover analytic source bounds, the smeared fourth cumulant and an unsmoothed local limit in a specified block and dimension window. They do not yield full polymer activity control.

## Higher-order investigation at suspension

The last four appendices start with leading asymptotics. **Notation changes** to $N=\log\chi$, $R=\sqrt\chi$, $H=(\log N)^5$, $L_i=Re^{-iH}$, $p(x,y)=(1+|x-y|)^{-2}$. $\mathcal E=O_A(N^{-A})$ for every fixed $A$ and $O_{\log}(u)=O((\log N)^C u)$. The product assertion `prop:product` for a fixed admissible network of component factors with $b$ ordinary and $f$ integrated bonds is $\mathcal V=q^b(g/2)^f[\mathcal G+O(Hg)\mathcal P_0]$. The error uses majorants, even for small correlations. `eq:extravisit` compares a further visit at $v$ against the old local laws times the new local Palm measure, with prefactor $Cp_0\sum_l p(u_l,v)$ and a negligible additive multiple of the same spatial weight. The inverse multiplicity argument uses a local intersection in this new comparison. It does not assert independence under a global conditional law.

In [mixed.tex](../Ising4D/higher/mixed.tex), set $\mathscr J_D^{ax,by}(K,L)=W_D^{ax}(K)W_{D-K}^{by}(L)$, $\mathscr T_D(A,B',C)=\sum_{K,L}\mathscr J_D^{A,B'}(K,L)G_{D-K-L}(C)$ and write $\Delta_{K,L}=G_D-G_{D-K}-G_{D-L}+G_{D-K-L}$ for the manuscript's $D_D(K,L;\cdot,\cdot)$. This $D_D$ differs from the scalar moment ratio. For distinct $c,d$ the finite derivative in `lem:mixbond` reads
$$
\begin{aligned}
\partial_{J_{cd}}J_D(ax,by)
&=\mathscr T_D(ac,dx,by)+\mathscr T_D(ad,cx,by)\\
&\quad+\mathscr T_D(bc,dy,ax)+\mathscr T_D(bd,cy,ax)
-2\sum_{K,L}\mathscr J_D^{ax,by}(K,L)\Delta_{K,L}(c,d).
\end{aligned}
$$
The last difference may be negative. Write $\mathscr J=\mathscr J^{0*,e*}$ of total mass $q$, $T_3=G^3(0,0)$ and $T_5=\sum_xG(x)(G^2(0,x))^2$. The proposed two summed formulas for unit vectors $e,f$ are
$$
\begin{aligned}
\sum_{K,L}\mathscr J(K,L)\Delta_{K,L}(h^*,h^*)&=2qg^2[T_3+O_{\log}(g\chi)],\\
\sum_{u,K,L}\mathscr J(K,L)\Delta_{K,L}(u,u+f)&=2q^2g^2[T_5+O_{\log}(g\chi)].
\end{aligned}
$$
The double integration yields eight positive terms with two integrated factors each. The signed error requires absolute control. Near the second bond the draft conditions on the opposite component. At separation the additional visit must supply the extra inverse bubble.

In [survival.tex](../Ising4D/higher/survival.tex) $W$ is the law of a weighted endpoint $X$ and supplemented component $K$ from zero. Set $m_K(y)=G_{K^c}(y,h^*)$, $a(K)=A_K(h^*,h^*)$, $Z=(a(K)-g|K|)/\chi$. Under $W$, $\mathbb E m_K(e)=q$, $\mathbb E|K|=\chi$, $\mathbb E a(K)=\chi g$ and $\mathbb E Z=0$. The proposed improvement is
$$|\mathbb E_W Z m_K(e)|\le O_{\log}(qg^3),\qquad
\mathbb E_W m_K(e)m_K(X+f)=q^2[1+O_{\log}(g^2)].$$
For $\mathbb E_{\mathscr J}$ using $\mathscr J/q$, the claimed mean cost is $\chi^{-1}\mathbb E_{\mathscr J}a(K)=g-g^2T_3/\chi+O_{\log}(g^3)$. A centred variable before reweighting need not be centred after reweighting.

Finally dots in [derivative.tex](../Ising4D/higher/derivative.tex) denote $d/d\log\chi$. The proposed identities use $4g+\dot g=\chi^{-1}\mathbb E_{\mathscr J}[4a(K)-\Delta_{K,L}(h^*,h^*)]$ and $8\chi q(2q+\dot q)=\sum_{u,f>0}\partial_{J_{u,u+f}}J(0*,e*)$ with four positive directions and fixed terminal normalisers on the right. The candidate intermediate terms are $-6g^2 T_3/\chi$ and $-2g T_3/\chi$ in $\dot g$ and $\dot q/q$. With $T_3/\chi=b_*/2+O_{\log}(1/N)$ the paper proposes
$$\dot g=-3b_*g^2+O_{\log}(g^3),\quad
\dot q/q=-b_*g+O_{\log}(g^2),\quad
\dot B=b_*+O_{\log}(g),\quad\dot D=O_{\log}(g^2).$$
This is the downstream claim of relative accuracy $O((\log T)^C/T)$. No exact next-order susceptibility coefficient is asserted by these remainders.
