# From the paper to Lean

Use the [generated theorem types](LEAN_DECLARATIONS.md) alongside [the analytical ledger](CORE_AUDIT.md). This file explains how to read their hypotheses. An axiom check detects logical dependencies in a proof term. It cannot decide whether the Ising measure satisfies a parameter in its type. All five modules in the frozen version are unchanged.

## Labelled recolouring

[Switch.lean](../Ising4D/formal/Switch.lean) · `CurrentSwitch.constrained_switch` · `lem:neutral`, `lem:partgap`, `eq:insfull`.

* Fix the uncoloured total first. `E` is the **finite set of units** with decidable equality, so two copies on a bond are distinct. `V` may be infinite. `Graph.left` selects one end and `Graph.inc` gives a finite incidence set at each vertex. Actual nonloop bonds use both ends. The abstract result has no two-endedness hypothesis.
* `Bits` takes values in $\mathbb F_2$. `A,B` are the original sources and `D` the common symmetric difference. `HasSources` tests the boundary of $c$ and its complement $1-c$. The switched restrictions test $A+D,B+D$. Held counts change which boundaries are required on the movable units.
* For arbitrary unit predicates `I,O` the proof of `GoodToggle` must give **one** $t$ with $\partial t=D$, zero on $I$ and one on $O$. A colouring may witness existence. The actual involution adds this fixed $t$ to **every** colouring of the total. `from_components` needs the two single-colour closure and boundary conditions and the specified values on the two tested sets. This does not assert those conditions on every total.
* `M` is an additive commutative monoid. For `F : Bits E → Bits E → M`, `Reads` means invariance under arbitrary changes off $I$ in the first input and off $O$ in the second. It allows joint tests. The left test is $F(c,c)$ and the right test $F(c,1-c)$ on the new colouring. No signs, estimates or normalisation occur here. Equal weights require the binomial/factorial identity. Unequal graphs also require holding unmatched counts fixed, or an explicit weighting and support argument. Exceptional totals need a separate bound.

## The capped residual

[Residual.lean](../Ising4D/formal/Residual.lean) · `IsingResidual.Estimates.remainder_bound` · `eq:residual`, `eq:prodosc`.

The structure supplies five functions and **ten proofs**. Start at index $i=0$. Paper marker $i+1$ has band $D_{i+1}$ and cap $K^2$. Use the full graph with no reductions. Let $Y$ distinguish the remote terminals and every intervening point terminal. Let $Z$ be the finite disjoint union of the $k$ bands. Use zero weights outside the chosen band and send all unused points to a fixed point of the chosen band. Define $S_i$ to contain terminals in band $i+1$ or later and all remote terminals. $P_i(y)$ denotes the **expectation** of the paper product $P_{i+1}$ including all independent supplements. $L_i(y)$ is the expectation of that product times $\widetilde V_{i+1}$. These choices specify the following obligations for $0\le i<k$.

| Field | Required proof and proposed input |
|---|---|
| `a0`, `a1`, `err` | $0\le a=K^{-2}\le1$ and $0\le\varepsilon=Ce^{-cK}$. |
| `prob`, `nonneg` | $\sum_z\mu_i(z)=1$, $\mu_i\ge0$ from $\mu_i(z)=G(z)/s_{i+1}$ on the band with $s_{i+1}>0$. |
| `start`, `nested`, `landing` | $P_0(y)=1$ on $S_0$, $S_{i+1}\subset S_i$ and $\mathrm{next}_i(z)\in S_i$ for **every** $z$, including padded points. |
| `recur` | $P_{i+1}(y)=P_i(y)-a L_i(y)$ on $S_{i+1}$ by the product identity. |
| `insert` | On $S_{i+1}$, $L_i(y)$ differs from $\sum_z\mu_i(z)P_i(\mathrm{next}_i(z))$ by at most $\varepsilon$. Needs `eq:insfull` for this joint test, the cap/localisation errors and both full-graph ratios, uniformly in all the allowed terminals. |

With $y\in S_k$ the result is $P_k(y)\le e^{-ka}+k^2 a\varepsilon$. The separate `capped` lemma controls products once the marker bounds are supplied. The $k+1$ factors of `eq:sgdom` used to port the remainder to a depleted graph still have to be bounded. This is the role of the separation estimates, not independence of the marker products.

## Overlap and nonvanishing

[Overlap.lean](../Ising4D/formal/Overlap.lean) · `IsingOverlap.pivotal_bound` · `prop:pivlower`.

Take $V=\mathbb Z^4$ with its additive commutative group law. Use the countable law $p$ of the finite **single** source component $S$ under the susceptibility terminal mixture. Represent $S(i,x)$ by its zero-one indicator. A mass function on the set of all infinite current configurations would in general miss a diffuse law. Finiteness here follows from $\mathbb E|S|\le\chi<\infty$ by adding the independent sourceless supplement. The theorem works with nonnegative extended reals and does not impose probability normalisation itself.

| Premise | Model-specific proof required for $0<\beta<\beta_c$ |
|---|---|
| `hχ`, `hpos`, `hfin` | $\sum_xG(x)=\chi$, $\chi\ne0$ from $G(0)=1$, and $\chi\ne\infty$ from sharpness. |
| `hsize` | $\chi a\le\mathbb E|S|$, $a=\chi^{-1}+4\sinh(2\beta)q_\infty$. The oriented **support bridge** in `eq:onepiv` has odd/even factor $\sinh\beta\cosh\beta$. A single marked unit would give $\beta$ for the exactly-one restriction. |
| `hhit` | The translation sum of the probability of a positive overlap of independent $S,S'$ is at most $\chi^2g$. Such an overlap joins the roots in the two-current sum. The implication goes one way. |
| `hvisit` | For each $x,d$, $\mathbb P(x,x+d\in S)\le[G(x)+G(x+d)]G(d)$. Enlarge by a supplement and sum `eq:two` over the terminal. |

The conclusion is $a^4\le4(\sum_dG(d)^2)g$. Translation identities, nonnegative summation and the second-moment step are checked. The argument from `eq:visitlower` is a separate possible input for nonvanishing.

## Double subtraction in the optional transmission argument

[Transfer.lean](../Ising4D/formal/Transfer.lean) · `AnnulusTransfer.quadratic_error` · `eq:oneweighted`, `eq:onepair`, `eq:mixedrec` in [transmission.tex](../Ising4D/supplements/transmission.tex).

$Z,X,U,Y,V$ are finite. `hn` and `ht` give a nonnegative unit mass $\mu$ on $Z$. For fixed $z$ the two arrays have coordinates $(x,u)$ and $(y,v)$. `join` sums their product against this mass, a common middle test $\psi(z,u,v)$ and an arbitrary joint $F(x,y)$. `hk`, `ha`, `hψ`, `hF` require $K,a\ge0$, $|\psi|\le K$ and $|F|\le1$. The proposed middle bound is $K=J^{10}$. `hL` and `hR` require $\ell^1$ differences at most $a,b$ **for every** $z$, with no half-factor. `h11` approximates $m$ by `join` with $L,R$. `h10`, `h01` and `h00` each approximate the **same** $p$ with $(L,R_0),(L_0,R),(L_0,R_0)$. All four errors are at most $\varepsilon$ for the same functions. The theorem gives $|m-p|\le Kab+4\varepsilon$. Building these arrays, all four approximations, and passing to general tests or countable counts require additional analysis. This result is not the endpoint translation estimate.

## From two scalar recurrences to a positive amplitude

[Flow.lean](../Ising4D/formal/Flow.lean) · `IsingFlow.positive_amplitude` · `eq:udisc`, `eq:vdisc`, discrete part of `thm:inbubble`.

Discard a finite prefix once so that the hypotheses below hold from $i=0$. Take $B_i=b'_i=b_{j_i}$, the **critical** bubble at a selected radius, $d_i=B_{i+1}/B_i-1$, $u_i=B_i w(j_i)$ and $v_i=q(j_i)$. These are sequences of real numbers. The following inputs still require the analytical comparisons in [flow.tex](../Ising4D/proofs/flow.tex).

| Premises | Obligation |
|---|---|
| `hu`, `hC`, `hd`, `hsmall` | $0\le u_i\le C$, $d_i\ge0$, $3d_i u_i\le1$ for all $i$. The upper bound requires the charge estimate. Smallness follows if $d_i\to0$. |
| `hv`, `hB`, `hscale` | Strict positivity of $v_i,B_i$ and exact ratio identity. A lower estimate for $q(j_i)$ also controls earlier divisions by it. |
| `hd2`, `htop` | $\sum d_i^2<\infty$ and $\sum d_i=\infty$. Use divergence of the critical bubble, bounded overshoot and $d_i\sim B_i^{-1/4}$. |
| `hquartic` | Absolute summability of $u_{i+1}-[u_i+d_i u_i(1-3u_i)]$. In particular this **assumes** the matched coefficient three. |
| `hthermal` | Absolute summability of $v_{i+1}/v_i-1+d_i u_i$. An absolute error on $v_{i+1}$ alone will not do. Both recurrences use $O(d_i^{1+\gamma})$ with $\gamma>0$. |
| `hc`, `he`, `hpiv` | Some $c>0$, $e_i\to0$ and eventually $c v_i^4\le u_i+e_i$. Transfer at $t_i$ must give $B(t_i)g(t_i)=u_i+o(1)$ and $q_\infty(t_i)/v_i\to1$ for the pivotal argument. Alternatively a uniform positive lower bound on $u_i$ with $v_i\le1$ suffices. |

Lean concludes $u_i\to1/3$ and $\exists Q>0,\ v_i B_i^{1/3}\to Q$. It supplies neither a rate nor the Ising instantiation, interpolation, replacement by the temperature bubble, identification of the spatial amplitude or integration of $F'=8q_\infty$. Each is an additional proof obligation.
