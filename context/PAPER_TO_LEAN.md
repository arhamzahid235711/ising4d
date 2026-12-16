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

## Model-specific finite theorems added on the continuation branch

The following rows describe a dependency chain. Unless stated otherwise, finite graphs have a finite type of bond labels, two distinct endpoints per label, and nonnegative strengths in the exponent. Parallel labels and strength zero are allowed. Connectivity, component sums and disconnection identities below use finite vertex types when required in the printed theorem. No homogeneous lower bound for the couplings or positive lower bound for a source partition function is implicit. Read the [switching note](../Ising4D/notes/formal-switch.md) and the [exposure note](../Ising4D/notes/formal-survival.md) with the [exact types](LEAN_DECLARATIONS.md).

| Paper target | Files in [formal](../Ising4D/formal) and mathematical content | Boundary of the result |
|---|---|---|
| Spin law, source strings, weights, `eq:one` | `Current` uses `Counts E = E → ℕ`, parity on incident bonds, $\prod J_e^{n_e}/n_e!$, $Z_A$, $W_A=w_A/Z_0$ and $\mathrm{prob}_A=w_A/Z_A$. `prob` has unit mass when $Z_A>0$. `Characters` and `Spin` prove Walsh orthogonality, `spinPartition_eq` with $2^{\#V}$ and `spin_current` for arbitrary real strengths. `Visit` proves the connection criterion and `one_visit`. | A zero source mass need never be normalised in the switching arguments. Missing vertices must still be masked separately. |
| `lem:testedtoggle`, `eq:rawtoggle`, `eq:togglebad` | `Coloring` unfolds labelled copies of each bond and proves the factorial splitting identity. `weighted_switch` in `WeightedSwitch` applies `constrained_switch` to a bounded joint test on the total and inner/outer colour counts. Couplings agree away from the observed sets and are exchanged on the outer set. `toggle_criterion` in `ToggleCriterion` proves the residual component parity test. `movable_of_matching` gives the converse from matching observed counts. | `pairRaw` is a raw double sum. `pairW` divides by the two **vacuum** partitions. `weighted_switch_error` bounds a bad total by its mass with a test bound. An extra condition on the colouring cannot be ignored when choosing the toggle. |
| `eq:sgdom`, `eq:partdefect`, `lem:partgap` | `Partition` gives `partition_defect`, `partition_bounds`, `sourceless_mixing` and Griffiths. `Domination` and `Observe` prove factorial convolution, monotonicity for partial reductions and signed total variation bounds in terms of mass change and a crossing probability. `Monotonicity` also obtains coupling comparison from the spin expansion. | Arbitrary finite sets of changes are admitted. These results need a uniform estimate on the crossing event for the power-gap application. |
| Deleted sources, `eq:hole`, `eq:two` | `remaining` in `Deletion` first tests the designated endpoints, then uses `eraseSites`. `eraseBonds_exact` retains a failed common-region connection. `Hole` proves the deleted-set upper bound and union estimate. `TwoVisit` proves `two_visit` and the component version. | For $x=x$ the remaining row entry is one on survival, zero on deletion. Positivity of a surviving row after random deletion is not guaranteed. |
| `eq:insfull`, `eq:gap` | `tested_insertion` in `Insertion` uses a witness from separated components and a switched exceptional event. `Terminal` sums nonnegative endpoint weights with masks and fixed divisors. `gap_insert_band` in `GapInsertion` allows $0\le D\le J,L$, agreement with $J$ on $I\cup U$ and $L$ on $O\cup U$, a finite marked band disjoint from both deleted sets, nonnegative site weights and one bounded joint `MiddleTest` reading both end counts and the common middle total on $U$. | The error is the test bound times the weighted sum of `insertionError`. This includes twice a switched bad mass, an outgoing source-mass change and the partition losses. `insertionPenalty_le` bounds the latter by crossings. Marker localisation, capping, the two spin ratios and the uniform errors in `Estimates.insert` remain to be supplied. |
| `eq:Idef`, `eq:Jdef`, `eq:bondrule`, marked components | `Cumulant` proves `interaction_eq_cumulant`, `interaction_add_disconnection` and `bond_rule` for repeated labels. `Cluster`, `Exposure` and `ClusterExchange` prove the component partition, the marked exchange and symmetry of two successive exposures with the first component deleted. | The covariance identity precedes differentiation. The second law lives on the remaining graph. It is not an independent sample on the original graph. |
| `eq:adaptiveswitch`, `eq:survfactor`, `eq:testremote` | `Adaptive` requires the change outside the exposed set to leave the set and test fixed. `adaptive_sandwich` gives both finite comparisons with the stated event terms. `Remote` supplies the complementary pair identities, unequal-graph exchange error and annular avoidance. `Peel` supplies `peel_tv` for bounded signed tests and `test_remote_local` with a product of hit costs. | These are finite integral statements, including earlier domains kept fixed. Controlling detours, the price after averaging, and relative errors on survival is additional work. |
| `eq:chargeexact`, the two ordered costs and `eq:threeprice` | `Ordered.current_ordered` and `current_middle_le` use an actual linear order on the finite sites. `current_two_sided` uses separate upper estimates plus the total. `current_three` for weights $w$ of sum one uses errors $\epsilon_A,\epsilon_B$ for the two deficits against the same $p$, $\epsilon_{AB}$ for the average product, and $\epsilon_I$ for the remaining interaction against $p$. The disconnection average differs from $1-3p$ by at most their sum. `Triple.current_transfer` and `current_joint` give the auxiliary finite component exchanges in the [quadratic-loss note](../Ising4D/notes/quadratic-loss.tex). | The four error inputs to `current_three` are separate analytical estimates. The conditional coefficient identity counts the contributions. It does not verify their asymptotic scale or their common leading constant. |

The file name in a row identifies the source, not a further namespace. For example the fully qualified name of the band theorem is `IsingCurrent.gap_insert_band`. The ordered and triple modules use `IsingCurrent.Ordered` and `IsingCurrent.Triple`.

## Lattice Hardy bound

[Lattice](../Ising4D/formal/Lattice.lean), [Hardy](../Ising4D/formal/Hardy.lean), [Axial](../Ising4D/formal/Axial.lean) and [LogBubble](../Ising4D/formal/LogBubble.lean) · `IsingLattice.annular_from_dp` and `loglog_bubble` · `lem:hardy` and `eq:annularhardy`.

* `Site` is $\mathrm{Fin}(4)\to\mathbb Z$. `box R` is the $\ell^\infty$ ball and `bubble G R` the sum of $G(x)^2$ over that box. On the positive block $(2^i,2^{i+1}]^4$ the exact cardinality is $2^{4i}$. Its sites have $\ell^1$ distance at most $8\cdot2^i$. No continuum volume estimate is hidden here.
* The spin inputs are $G(0)=1$, `AxialLower G` giving $0\le G(re_1)\le G(x)$ for $\|x\|_1\le r$, and $G(ke_1)\ge\delta>0$ up to $\max(8,n_0)$. `AxialInput G n₀ B b` means $b\le n^2G(ne_1)[1+\sum_{k=0}^{4n}kG(ke_1)]$ for $n_0\le n\le B$ with $b>0$. Here **B is an integer cutoff**, not a bubble value. The intended hypothesis is `eq:dp` on $4B\le L_*$. The reflection and published axial inequalities are inputs to the Lean result.
* With $c=\min(\delta^2,b/(65/\delta+42))$ the program proves the interval bound in the [core ledger](CORE_AUDIT.md). For every integer $3\le R\le B$ it also proves
  \[
  \log\log R\le [\,\log(16+4096/c)+4\cdot8^4/c\,]\,B_R.
  \]
  The coefficient is positive and independent of $B,R$. The proof includes scale rounding and $R<8$.

## Free limit, differentiation and first exit

All lattice rows here refer to the original zero-field unit model on $\mathbb Z^4$. Write $D$ for a finite set of sites ordered by inclusion. The real series `chi` has the intended physical meaning only when `Summable (G β)` holds. `susceptibility` is the extended nonnegative sum.

| Target | Lean results and route | Remaining restriction |
|---|---|---|
| §1 free spin law | `Inclusion`, `FreeGraph`, `FreeLimit`, `Translation`. Every unit bond is $x\to x+e_i$ for exactly one $i$ after choosing its positive orientation. Zero padding of bonds and sources preserves the partition sums. `G_spin_limit` takes the free spin law over the $\ell^\infty$ boxes to the directed supremum. Translations preserve the free correlations. `susceptibility_eq` identifies the two sums at every summable $\beta\ge0$. | This construction is at fixed $\beta$. It says nothing about the location of the critical point. `J` is defined by the four-spin polynomial. `FreeDisconnection` proves it is the limit of the fixed-label disconnection masses. |
| `eq:bondrule`, `eq:Fprime` | `Response` differentiates the finite Gibbs expression, then uses `bond_rule`. `EdgeSum`, `BondCovariance` and `SpinContinuity` give a uniform Lipschitz bound $4\#P\,\chi(\gamma)$ on $[0,\gamma]$ for a fixed string supported in $P$. `IsingLattice.G_hasDerivAt` (namespace `IsingLattice`) proves the derivative of $G_\beta(y)$, dominated in bond location $a$ by $4(G_\gamma(-a)+G_\gamma(y-a))$. `LatticeResponse`, `EndpointMass` and `ThermalResponse` sum the two disconnection terms over both bond orientations, giving `chi_hasDerivAt` and `thermal_hasDerivAt`. | Require $0<\beta<\gamma$ and `Summable (G γ)`. `q β` is $\sum_{\|d\|_1=1}\sum_{x,y}J_\beta(0,x;d,y)/(8\chi^2)$. A fixed direction or a particular arm law needs an identification. The formula for $\xi-t=\beta$ does not require that $\xi$ be a threshold. |
| `eq:ag`, `eq:ag-bound` | `OddBond`, `FirstExit` and `AizenmanGraham` prove the odd-to-even weight ratio $\tanh(J_e)$, the first-exit inequality for a fixed depleted set, and then the marked exchange. `AGSum`, `AGLimit`, `LatticeAG` give `IsingLattice.ag_bound` for every $\beta\ge0$ with `Summable (G β)`. See the [normalisers and two dominating series](../Ising4D/notes/formal-switch.md). | The contact term in a finite graph uses the row at $x$, which can differ from the row at the origin. The estimate $q\gtrsim1/B$ also needs $B/\chi$ bounded away from one and $\beta$ bounded above. |
| `eq:one` and the one-mark argument in §8 | `IsingCurrent.three_visit` (namespace `IsingCurrent`) bounds the mass with three specified visits by the sum over all six orders of the four two-point factors, with coefficient one and coinciding marks allowed. `Palm` and `PalmLattice` prove two finite moment bounds for independent pairs of marked clusters, including $36(B_{2R}-B_L)^2$ for the restricted pairs in `farPairs R L`. `ClusterInclusion` controls the mass of a specified finite component as its exterior is enlarged. | `markedVolume` is a subprobability with full $\chi$ in the denominator. A probability and exact transport after passage to infinite volume require a tightness argument. This step alone does not give a reciprocal moment. |
| `lem:neutral` and localisation | `IsingCurrent.neutral_crossing_bound` (namespace `IsingCurrent`) estimates a count using two visible and two volume windows. The product of source correlations multiplies the three terms, two of which have small-window tests. `IsingCurrent.cheap_toggle_bound` bounds an admissible total toggle of cost at most $R$ by $e^R$ times the two shifted correlations. `Detector` extracts crossings at specified heights. `SimonLieb` supplies an actual lattice exit inequality. `OutsideSource` moves a source on the unobserved complement. | No asymptotic statement follows without choosing the windows and estimating these terms. Check agreement of couplings on the unprotected bonds and preservation of all tests at each use. |
| §12 endpoint and bubble derivatives | `weighted_G_div_chi` requires summability of the weighted series at $\beta$ and of the absolute derivative majorants for every step. `infiniteBubble_log_response` differentiates **both** factors with the bounded test $G_\beta$ subsequently held fixed. `Endpoint.current_defect` gives a finite comparison with a translation estimate. | The finite comparison has a pointwise contact hypothesis on a good set, a cost for the mass deficit and separate discarded tails. Statistical estimates for the actual current law, including the second-order cancellation, do not follow from the formal inequality. |

File stems preceding a theorem in this table identify the file. The [generated names](LEAN_DECLARATIONS.md) determine exact namespaces and binders.
