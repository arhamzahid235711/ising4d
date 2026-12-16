# Core proof obligations, December 2026

This is a live ledger for the original unit, zero-field nearest-neighbour model on $\mathbb Z^4$. It supplements [the full register](THEOREM_STATUS.md). An internal reconstruction is a mathematical argument open to scrutiny. It is distinct from an exact check of finite instances, a verified Lean declaration and independent specialist review. Unless explicitly changed, the outstanding estimates in [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) retain their candidate status. No proof of the full susceptibility equivalent is certified here.

## Conventions and quantitative scope

Use the definitions of [problem.tex](../Ising4D/problem.tex), [known_results.tex](../Ising4D/known_results.tex) and [lemmas.tex](../Ising4D/lemmas.tex). The sites of each source string are added mod two, while terminals are labelled for deletion and summation. A removed terminal has zero pair mass even if both endpoints agree. Edges are counted once. Missing bonds have coupling zero. A single labelled allocation of an edge total $N_e$ costs $\prod_i J_{ie}^{n_{ie}}/N_e!$ on that edge. Summing over assignments supplies $\prod_i(n_{ie}!)^{-1}$ instead of $1/N_e!$. Keep all current factors divided by their own sourceless partition functions. $\mathcal W^{A,B}$ has total mass $\langle\sigma_A\rangle\langle\sigma_B\rangle$, and $\mathbb P^{A,B}$ is a probability only on admissible pairs. A star uses constant density $1/\chi$ over terminal sites, including on a depleted domain. Normalising a deterministic terminal uses the **full** correlation at the specified reference root. Free limits at fixed $\beta<\beta_c$ precede all temperature limits.

## Results reconstructed so far

### Reflection and coarse bubble

* **Published inputs**. Duminil-Copin and Panis [v2](https://arxiv.org/abs/2404.05700v2), Definition 1.1 and (1.11)–(1.13), for the unit ferromagnet with the $\beta$ factor in the sharp length. For uniform lower bounds restrict to $\beta_c/2\le\beta\le\beta_c$. Axial spin monotonicity and the $\ell^1$ comparison are needed in addition. The version used in the proof has the stricter range $4n\le L_*$ for `eq:dp`. The $k=0$ term is retained as a constant.
* **Internal argument**. [`lem:hardy`](../Ising4D/known_results.tex), `eq:axialproduct` and `eq:annularhardy`. Put $R_i=8\cdot2^i$, $a_i=R_i^2G(R_i e)$ and $A_i=\sum_{l=0}^ia_l$. There is one $c>0$ for all such temperatures and $0\le m\le n,\ 4R_n\le L_*$ such that
  \[
  4\cdot8^4(B_{R_n/4}-B_{R_m/4})\ge c\log(1+c(n-m)/A_m^2).
  \]
  The proof first derives $a_iA_i\ge c$, then uses growth of $A_i^2$ and sums the bound on $\log(A_i/A_{i-1})$. Disjoint integer blocks give the $8^4$ factor. Taking $m=0$ gives $B_R\gtrsim\log\log R$ for $3\le R\le L_*/4$. The uniform lower bound on any fixed finite range uses an isolated path and Griffiths. Failure would affect reciprocal scales, cutoff selection and estimates hiding powers of $1/B$. Check the bridge to the published input separately from any formal sequence calculation. No claim of novelty.

### Tested switching

* **Finite exact argument**. [`lem:testedtoggle`](../Ising4D/proofs/toggle.tex), `eq:rawtoggle` and `eq:togglebad`. Disjoint inner and outer bond sets $I,O$, arbitrary nonnegative couplings equal only off $I\cup O$. Compare sources $A,B$ to $A\triangle\Delta,B\triangle\Delta$, interchanging the strengths on $O$. On every fixed labelled total a common toggle exists iff every component off $I\cup O$ has even intersection with $\Delta\triangle\partial N[O]$. It moves all outer units and no inner ones. On any total event satisfying this criterion, the raw masses of any bounded joint test of the total and observed counts agree after interchanging the outer colour. Outside the criterion the two count pairs have disjoint supports by relabelling within each bond. In the equal-graph case ordinary switchability on a larger total event gives an absolute error at most twice the test bound times the switched exceptional mass, **before** source normalisation. This establishes the combinatorial step of `eq:insfull`. Its tail estimates require separate geometry.
* **Exact partition ratio**. [`cor:partitiondefect`](../Ising4D/proofs/toggle.tex) on finite $D$. $Z_{D-O}Z_{D-I}/(Z_DZ_{D-I-O})$ is the probability of a feasible constrained toggle under the two independent vacuum currents on $D,D-I-O$. In the reverse allocation all blue units give a witness, including zero strengths. The defect is at most the probability of a component touching the endpoints of both sets. Arbitrary partial reductions are obtained by parallel splitting. `lem:partgap` needs a bound on this last probability, not a count of changed bonds. See [geometry audit](../Ising4D/notes/audit-geometry.md) for the annuli, test sizes and downstream uses.
* **Counterexample to a shortcut**. [Ladder check](../Ising4D/checks/annulus_switch.py) and [failure register](FAILED_APPROACHES.md). Matching both marginals can cost zero while the variation norm on the joint pair is two. Consequently no use of two marginal changes alone certifies the subsequent residual or the small-intersection estimates.

### Lower bound without pivots

* **Finite and subcritical argument**. [`lem:colourcount` and `prop:visitbounds`](../Ising4D/proofs/replica.tex). The four-colour fixed-total count is from [Huang v1, Proposition 3.1](https://hexagonmath.org/abs/2612.01421), reproduced with labelled repetitions. The square inequality is obtained before summing totals. Under four independent full weighted arms at zero, write $X_\pi$ for the intersection of the two sum components in pairing $\pi$ and $X$ for any one of the three sizes. In the finite proof the allocation receiving the charge $1/X_\pi$ lives in one common four-arm space. Superadditivity of $f(r)=(\sum r_i-\|r\|_2)/2$, the fixed-total handshaking identity, and a switch in each group give `eq:fourarm`. Its upper bound uses the deletion inequality before the union bound. Taking free limits for fixed marks uses subcritical exponential tails for the six pair components, then $\sum_z\prod_i G(a_i,z)<\infty$. Rerooting the anchored terminal sum is exact by positivity.
* **Consequence**. For every $0\le\beta<\beta_c$,
  \[
  \mathbb E f((1/X_\pi)_\pi)\le g\le\mathbb E(1/X),\qquad
  Bg\ge\bar B g\ge\frac{3-\sqrt3}{8}
  \left(1+3\mathbb E\frac{(X/(12\bar B)-1)_+^2}{X/(12\bar B)}\right).
  \]
  Here $4\bar B=\mathbb EX=\sum_v m(v)^2$ uses the visit probability. No sharp comparison $\bar B\sim B$ or distributional limit is used. The weaker correction-free bound on $Bg$ agrees with Huang's Theorem 1.1 after $-U_4=2I$. The Gamma-limit improvement below `eq:visitlower` is conditional. In `thm:inbubble` this excludes $u_i\to0$ **given** the transfer $B(t_i)g(t_i)-u_i\to0$ from `prop:narrow` and `eq:criticalw`. It supplies neither that transfer nor the factor three, a rate or the amplitude. The pivotal proof is a second route.

### Adaptive domain

* **Finite exact argument**. [`eq:adaptiveswitch` and `eq:adaptivesandwich`](../Ising4D/proofs/adaptive.tex). For fixed terminals $p,x,b,y$, $S=S(n_1,n_2)$ unchanged by modifications of $n_2$ on $D-S$, and bounded $f$ reading $n_1,S$ and incident counts of $n_2$, the supplemented integral of $fG_{D-S}(b,y)$ equals the $px,by$ mass of $f$ times the conditional probability of $b\leftrightarrow y$ in $n_2|_{D-S}+n_3$ with a fresh vacuum on $D-S$. The denominator $(Z_D^\varnothing)^2 Z_{D-S}^\varnothing$ stays fixed throughout. Use zero when a designated vertex is removed and an empty path when $b=y$ survives.
* With $S$ the component inside $\Lambda_d$ and $l\ge d$ the upper inequality of [`lem:sandwich`](../Ising4D/proofs/charges.tex) is exact, by Griffiths. Likewise [`eq:survfactor`](../Ising4D/proofs/comparison.tex) has **zero** additive error, pointwise in the earlier domain before averaging. The lower inequality still needs two detour estimates and bounds on unused terminal factors. The non-product marked comparison leading to the surviving integral remains separate. See [survival audit](../Ising4D/notes/audit-survival.md). Failure of the latter would obstruct `prop:price` and both flow recursions.

## Reproduction

[Commands and outputs](verification/core-checks.md) record the finite checks. The transitive dependencies of Lean declarations belong in the separate [Lean inventory](LEAN_DECLARATIONS.md). A finite enumeration cannot give uniform estimates across a growing annulus, a conditional infinite-volume switch or uniform integrability.
