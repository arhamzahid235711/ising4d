# From count currents to a single tested switch

**Scope.** These results compile on Lean 4.19.0 with mathlib v4.19.0. The proofs do not assume the scaling law or the annular estimates. The finite-graph arguments lead to an infinite-volume inequality under summability of the free two-point function. The project declaration inventory records types and foundation dependencies. All probability language in this note presupposes nonnegative couplings.

The relevant paper text is [the switching lemma and partition defect](../proofs/toggle.tex), [the one-visit identity](../lemmas.tex), [the local annular path step](../proofs/crossings.tex) and [the uncapped insertion](../proofs/mixing.tex). The finite results use `IsingCurrent`, the original toggle uses `CurrentSwitch`, and the lattice statements use `IsingLattice`.

## Which law is being switched?

A graph `G : Bonds E V` has finitely many bond labels, one pair of distinct ends per label, and may have repeated bonds. Edge orientation in the code just distinguishes the two ends. Each edge occurs once in the product. The boundary sums incident counts in `Fin 2`. Adding source functions is symmetric difference. Thus `pair a a = 0`, while all tests of connectivity retain the labels of the marked vertices. Some identities need only finitely many edges. Those taking a parity sum over vertices assume a finite vertex type as well.

For `n : Counts E` and real couplings `J`, [Current.lean](../formal/Current.lean) defines

* `weight J n` as the product of $J_e^{n_e}/n_e!$,
* `mass G J A n` as this weight restricted to $\partial n=A$,
* `Z G J A` as the sum of that mass over all $n:E\to\mathbb N$,
* `W G J A` by dividing the mass by $Z_J^\varnothing$, and `prob G J A` by dividing it by $Z_J^A$,
* `correlation G J A` as $Z_J^A/Z_J^\varnothing$,
* `pairRaw G J K A B F` as $\mathcal S_{J,K}^{A,B}[F]$ and `pairW` by dividing this by $Z_J^\varnothing Z_K^\varnothing$.

The weights are discrete mass functions. No finite cutoff on counts is used. The individual real sums are unconditionally summable by the finite product exponential series, including for signed couplings. Bounded two-current tests are summable by domination. For nonnegative couplings the sourceless normaliser is at least one. A source partition can vanish. Then `prob` is identically zero by real division at zero, and every source mass vanishes by nonnegativity. In particular `W_eq_correlation_mul_prob` handles the potentially zero normaliser. A probability interpretation requires a positive source normaliser. No change of terminal normalisation is implicit.

Zero couplings kill every positive count on the corresponding edge. Isolating a vertex alone does not implement the convention for discarded terminals. [Deletion.lean](../formal/Deletion.lean) implements the separate terminal test in `remaining`. On deleting a terminal its whole summand is discarded before reducing source strings, including coincident terminals.

## Which hypotheses of the original toggle are proved?

| Step | Declaration and exact role |
|---|---|
| Label a total | [Coloring.lean](../formal/Coloring.lean) uses `Copies N = Σ e, Fin (N e)`. Each copy carries one bit. `tally c` is the vector of red counts and `tally (second c) = N − tally c`. `Bonds.unroll_boundary` identifies the two parity boundaries. |
| Recover the factorials | `card_tally` gives exactly $\prod_e {N_e\choose n_e}$ colourings of a split. `labelWeight_mul_choose` gives $w_J(n)w_K(N-n)$ after multiplying by this number. `pairRaw_eq_color` reindexes the actual absolutely summable two-current law by totals and the finite colouring fibres. |
| Specify the permitted dependence | [WeightedSwitch.lean](../formal/WeightedSwitch.lean) uses `Joint I O F` for an arbitrary bounded function $F(N,x,y)$ reading all $N$, only $x_I$ and only $y_O$. `labelWeight_reads` proves `CurrentSwitch.Reads` for the product of this test with the per-colouring weight, using $J_e=K_e$ off $I\cup O$. `labelWeight_exchange` identifies the switched outer strengths. |
| Supply one toggle | `Movable G I O D N` asserts existence at the uncoloured total. `weighted_switch` assumes an event $P$ of totals contained in this set, uses `CurrentSwitch.constrained_switch` once per total, then sums over totals. It does not allow a different choice of toggle for each colouring. |
| Pay for exceptional totals | When $J=K$, `weighted_switch_error` requires ordinary feasibility on $P$ and bounds the discrepancy for $|F|\le M$ by $2M$ times the switched `pairW` mass of $P$ intersected with infeasibility. The common division is by the two sourceless partition functions only. |

The raw switch changes $A,B$ to $A+D,B+D$ and swaps the couplings on $O$. It turns $F(N,n,n)$ into $F(N,n,m)$. This is where a single joint test matters. In the common-edge specialisation `fixed_edge_switch`, $O$ is empty, counts on $I$ can be held fixed in both colours, and the two sourceless normalisers stay the same.

## Geometric instantiations and scope limits

* [Visit.lean](../formal/Visit.lean) identifies connectivity with the reflexive transitive closure of positive-count adjacency, allowing a specified forbidden edge set. A single path gives a boundary toggle and a pair of sources is joined by parity. `path_switch` and `local_path_bound` apply on the common region of two possibly different coupling lists. They compare a local connection to the product of full-graph correlations on those two lists. They do not give the probability of an entire annular crossing. `weighted_visit` keeps any bounded function of the sum. Its constant-test case `one_visit` gives eq:one, even at repeated labels.
* [Insertion.lean](../formal/Insertion.lean) uses the union in each separate current of the components touching an outer vertex set. The short arm must miss that set, the far terminal must belong to it and neither colour can have a component meeting both sets. `movable_from_components` supplies the hypotheses of `CurrentSwitch.from_components` for actual count currents. `tested_insertion` bounds the discrepancy for the realised endpoint and one mark by $2M$ times the switched mass of failure of those geometric conditions. This is before capping, thinning, averaging over markers or endpoint weights, or sending volume to infinity.
* [Partition.lean](../formal/Partition.lean) includes `griffiths_exact` and `griffiths` for current partition ratios. The former retains the feasible-total indicator on the $A+B,\varnothing$ pair. `partition_defect` gives the exact ratio for disjoint deleted edge sets, `partition_bounds` compares its deficit to a crossing, and `sourceless_mixing` compares a bounded joint test of two restrictions of one current with its value on independent copies. These estimates leave the actual crossing probability untouched.
* [ToggleCriterion.lean](../formal/ToggleCriterion.lean) proves disjointness by contrapositive in `movable_of_matching`. The first sources differ by $D$ and agreement of the red observations on $I$ and red-to-blue observations on $O$ forces feasibility. `toggle_criterion` removes the forced outer copies and tests evenness on every union of components of the free copies. This includes singleton isolated vertices. Sufficiency pairs off two odd vertices at a time.

Nothing here bounds the transmission error by a function of the logarithmic gap. In particular the finite geometric error terms still need uniform estimates with the correct terminal weights. No asymptotic or infinite-volume claim follows from this finite calculation alone.

## From source pairs to exposed components

All statements in this section assume finite vertex and edge types. The common coupling list can be zero on arbitrary bonds. The definitions of $I$ and $J$ use the two-current mass divided by the two **sourceless** normalisers. Thus these are masses of events, with the two source correlations still present.

* [Cumulant.lean](../formal/Cumulant.lean) proves the finite correlation identities in eq:Idef, eq:Jdef and eq:bondrule. The total with boundary $xy+ab$ has even parity on the component of $b$. On $a\not\leftrightarrow b$, exactly one of the labels $x,y$ belongs to that component. On $a\leftrightarrow b$, the two labels are both present or both absent. This counts repetitions as required. The two disjoint portions in the former case switch to $J(ax,by)$ and $J(ay,bx)$. The latter case gives $I(a,x;b,y)=I(a,y;b,x)$. Together with $I+J=G(a,x)G(b,y)$, these yield `interaction_eq_cumulant` and `bond_rule`. The latter identifies the covariance as a sum of masses. Identifying the covariance with a derivative requires the spin expansion and differentiation separately.
* [Cluster.lean](../formal/Cluster.lean) defines $W^{ax}(K)$ as `clusterMass G J a x K`. Its total mass is $G(a,x)$ and its mass on sets containing $u$ is $G(a,u)G(u,x)$. The fixed-set switch of [Adaptive.lean](../formal/Adaptive.lean) gives the exact complement factor for each $K$. Summation proves `disconnection_eq_sum` in eq:Jdef, with $G_{D-K}(b,y)$ evaluated using `remaining`.
* [Exposure.lean](../formal/Exposure.lean) proves `marked_exchange`. The mass of $x\leftrightarrow o$ and $x\not\leftrightarrow a$ under $xy,az$ equals
  $$
  \sum_{K\ni o}W^{xy}(K)G_{D-K}(a,z)
   =\sum_L W^{az}(L)G_{D-L}(x,o)G_{D-L}(o,y).
  $$
  For the right hand side, fix the $a$-component $L$. The nonzero terms have $z\in L$ and $x\notin L$. Switch $x,o$ while retaining $L$. The resulting sources are $az+xo,oy$. Parity in the total and the presence of $a,z$ in the same component force $x,y$ to be joined. The $oy$ pair connects $o$ to that component. Thus the marked constraint survives exactly. Expose the residual $oy$ pair and then the $xo$ pair, paying one complement correlation for each. This proof handles a repeated mark and zero-mass pairs without a conditional law.
* [Hole.lean](../formal/Hole.lean) uses the exposed union of all components meeting $U$. Under two sourceless currents the expected correlation on its complement is precisely the $W^{xy}$ mass avoiding $U$ by `hole_exact`. Since this union contains $U$, monotonicity bounds the avoidance mass by $G_{D-U}(x,y)$. The nonnegative loss is therefore at most the hit mass, in turn bounded by the sum of one-visit masses over $U$. This is `hole`, the finite statement of eq:hole. Its consequence `remaining_insert_le` charges one additional deleted site even in an already depleted graph.
* [TwoVisit.lean](../formal/TwoVisit.lean) derives eq:two from `set_union_hit` of [Remote.lean](../formal/Remote.lean). Switch at the first mark $u$, keeping the hit of a deterministic target $T$ by the component of $u$. Both source pairs now start at $u$. The union of their target-hit events is a single event. Its upper bound has one term per pair, leaving the other as a correlation factor. For $T=\{v\}$, the two terms reduce to the two orders of the one-visit identity. The set-valued and singleton forms keep their original source masses.
* [ClusterExchange.lean](../formal/ClusterExchange.lean) proves an identity for each pair of specified components. Write $R_K^{ax}$ for the raw mass on the subgraph induced by $K$ with $C_a=K$ and sources $ax,\varnothing$. For $a,x\in K$, the exact formula `clusterRaw_factor` gives
  $$
  W_D^{ax}(K)=R_K^{ax}\frac{(Z_{D-K}^{\varnothing})^2}{(Z_D^{\varnothing})^2}.
  $$
  To see the factorisation, append two zero currents and swap both original counts outside $K$ into the new pair. The event $C_a=K$ is fixed by the incident counts. On that event crossing counts vanish, so the two inside boundaries are unchanged and both exterior boundaries vanish. The product weights factor edge by edge. Conversely the two restricted graphs force the unused counts to be zero, recovering exactly one original configuration. Repeating on $D-K$ cancels the intermediate squared normaliser and gives
  $$
  W_D^{ax}(K)W_{D-K}^{by}(L)=W_D^{by}(L)W_{D-L}^{ax}(K).
  $$
  Both sides vanish if the two sets overlap or a designated terminal is absent from its own set. The theorem is `cluster_exchange`. It does not identify the second factor with an unconditional full-graph law.

* [OutsideSource.lean](../formal/OutsideSource.lean) extends the component formula to arbitrary source strings $A,B$. Let $S(N)$ be a union of components of $N$ that is determined by its incident counts, as specified by `Exposed`. If the restriction of $A+B$ to $K$ equals $A$, then
  $$
  \mathcal W_D^{A+B,\varnothing}[S=K]
    =\mathcal W_D^{A,\varnothing}[S=K]\,G_{D-K}(B).
  $$
  Here $B$ is supported outside $K$. Hold the second current fixed. Couple the first with an auxiliary current on $D-K$, and switch $B$ using only bonds outside $K$. In one direction the auxiliary current supplies a feasible toggle. In the other the exterior of the first current does so because $K$ is closed. This is `eventMass_exposed_outside`. A single component gives `eventMass_outside_general`, and the union of components meeting a set of seeds gives `eventMass_reach_outside`.

## A two-current proof of the finite deleted-set bound

This proves [prop:ag](../lemmas.tex) at the same normalisation as the paper. Its deleted propagator corresponds to the step in Aizenman and Graham, Lemma 6.2 and equations (6.15)–(6.17), before their application of Griffiths for Proposition 4.1. We use the first-exit argument of the paper. The crucial intermediate estimate is deterministic in the deleted set. No positive lower bound on any two-point function is needed.

Fix $C\subset V$ and write $H=D-C$. For $x\notin C$, take two currents $n,m$ on $D,H$ with sources $xa,\varnothing$ and use their product mass $\mathcal W_{D,H}^{xa,\varnothing}$. Connectivity off $C$ uses positive counts in the sum and forbids every bond incident to $C$. Switching the pair $xa$ along a path off $C$ gives
$$
 A_C(x,a)=G_D(x,a)-G_H(x,a)=
 \mathcal W_{D,H}^{xa,\varnothing}[x\not\leftrightarrow a\text{ off }C].
$$
Indeed the complementary mass switches to $\varnothing,xa$ and the second current then provides the required path. When $a\in C$, connectivity off $C$ is impossible and $G_H(x,a)=0$, as required by the terminal convention.

On failure let $S$ be the component of $x$ off $C$. It contains $x$ and misses $a$. Summing the parity of $n$ over $S$ forces an odd-count bond from $S$ to its complement. Its other endpoint must lie in $C$, since a positive edge to an undeleted vertex would enlarge $S$. Thus bound the failure indicator by the sum over oriented bonds $(u,v)$ of
$$
 {\bf1}\{n_{uv}\text{ odd}\}
 {\bf1}\{v\in C,\ x\leftrightarrow u\text{ off }C\}.
$$
This bound **drops the failure condition and any rule selecting an exit**. It charges all qualifying bonds, including when several choices are possible. We can therefore change the marked count without assuming invariance of a selected first exit. The second indicator ignores this bond, which is forbidden off $C$.

With the other counts fixed, replacing odd by even counts at the marked bond changes the first boundary by $uv$ and contributes exactly $\sinh(J_{uv})/\cosh(J_{uv})=\tanh(J_{uv})$. The denominator is positive even at zero coupling. Now discard the even restriction by nonnegativity, switch $xu$ off $C$, and discard that path constraint for an upper bound. The sources become $va,xu$, so
$$
 A_C(x,a)\le
 \sum_{(u,v)}{\bf1}\{v\in C\}\tanh(J_{uv})
 G_D(v,a)G_H(x,u)\qquad(x\notin C).
$$
For $x\in C$ the loss equals $G_D(x,a)$ and all the displayed summands vanish by the missing-terminal rule.

Finally $I(x,a;y,b)=\sum_C W_D^{yb}(C)A_C(x,a)$ by eq:Jdef and exchange of the two pairs. The terms with $x\in C$ give $G_D(x,a)G_D(y,x)G_D(x,b)$ by eq:one. In each oriented bond term, the remaining sum
$$
 \sum_{C\ni v} W_D^{yb}(C)G_{D-C}(x,u)=
 \sum_K W_D^{xu}(K)G_{D-K}(y,v)G_{D-K}(v,b)
$$
is precisely `marked_exchange`. This proves eq:ag, also when labels coincide or some pair mass vanishes. All edge strengths in this proof are the nonnegative couplings in the exponent, counted once per undirected bond. The final sum counts both orientations once.

[OddBond.lean](../formal/OddBond.lean) proves `odd_to_even` by adjoining an auxiliary count and exchanging it with the count on the marked bond. Both even and odd series converge absolutely. The test can depend on every count of the second current. [FirstExit.lean](../formal/FirstExit.lean) proves `loss_eq_failure`, `first_exit_sum` and `first_exit`, the deterministic bound above. [AizenmanGraham.lean](../formal/AizenmanGraham.lean) proves `interaction_loss` in eq:exchangeI, `aizenman_graham` in eq:ag and `aizenman_graham_weak` by replacing one of the two depleted factors by a full one. The other factor sums with $W^{xu}$ to $J(x,u;y,v)$.

## Summing the bound and taking the free limit

Set $a=b=o$ and sum over $x,y$. The left side is $\chi_D(o)^2$ since the two marked components meet at $o$. On a general finite graph the contact term is $\sum_x G_D(o,x)^2\chi_D(x)$. Replacing $\chi_D(x)$ by $\chi_D(o)$ requires a separate argument. [AGSum.lean](../formal/AGSum.lean) retains the row dependence in `ag_summed`, then uses any common upper bound $C$ on the rows in `ag_summed_le`. The resulting inequality reads
$$
 \chi_D(o)^2\le C B_D(o)+
 \sum_{(u,v)}\tanh(J_{uv})\,G_D(o,v)^2\sum_{x,y\in D}J_D(u,x;v,y).
$$
The $J$ with four arguments is a disconnection mass. The indexed $J_{uv}$ is the coupling. Both orientations of every bond are present.

For the unit nearest-neighbour model on $\mathbb Z^4$ fix $\beta\ge 0$ and assume $\sum_x G_\beta(x)<\infty$. The finite volumes increase over all finite vertex sets, with free boundary. Use $C=\chi(\beta)$ by monotonicity of each spin correlation and translation invariance of the infinite-volume limit. The same argument bounds $B_D(o)$ by $B=\sum_x G_\beta(x)^2$. Set $o=0$.

1. [AGLimit.lean](../formal/AGLimit.lean) discards terms with any of $u,x,v,y$ absent before forming the source pairs. For each $u,v$ the disconnection mass tends pointwise to the four-spin expression `J` by [FreeDisconnection.lean](../formal/FreeDisconnection.lean). It is dominated by $G_\beta(x-u)G_\beta(y-v)$, whose double sum is $\chi^2$. Hence `AG.mass_tendsto` gives convergence of the endpoint sum to $Q(v-u)=\sum_{x,y}J(0,x;v-u,y)$.
2. [LatticeAG.lean](../formal/LatticeAG.lean) anchors each orientation at $v$, putting $u=v-d$. Replace the finite factor $G_D(0,v)^2$ by $G_\beta(v)^2$ and extend the sum to all $v$. The summable majorant at this stage is $G_\beta(v)^2\chi^2$. For each $d$ the limit in `AG.row_tendsto` is $B Q(d)$. No monotonicity of a disconnection mass in the volume is used.
3. By definition $8\chi^2 q=\sum_{\|d\|_1=1}Q(d)$. Divide by $\chi^2>0$. The exact and weakened forms of eq:ag-bound follow in `ag_bound`,
   $$
   1\le B/\chi+8\tanh(\beta) Bq\le B/\chi+8\beta Bq .
   $$
   The second inequality uses the even and odd exponential series shifted by one count. The factor eight counts the four coordinate steps and their reversals.

The only temperature hypotheses here are nonnegativity and summability at that temperature. The bound supplies no matching upper asymptotic for $q$, no logarithmic rate, and no critical exponent.

## Two consequences of exposure for the critical point

On a finite graph, denote the distinguished exterior vertex by $g$. The cluster $K$ of $g$ under two sourceless currents has weight $W_D^{gg}(K)$. For any $x,a,b$,
$$
 \sum_{K\ni b}W_D^{gg}(K)G_{D-K}(x,a)
 = \sum_L W_D^{xa}(L)G_{D-L}(g,b)^2
 \le J_D(x,a;b,g).
$$
The equality is the marked exchange, and $0\le G_{D-L}(g,b)\le1$ supplies the inequality. The one-visit formula gives $\sum_{K\not\ni x}W_D^{gg}(K)=1-G_D(x,g)^2$. Consequently any common lower bound $\kappa$ for the sum of $G_{D-K}(x,a)$ over oriented bonds from $a\notin K$ to $b\in K$, valid for every $K$ containing $g$ but missing $x$, gives a lower bound $\kappa(1-G_D(x,g)^2)$ for the full bond response sum. [GhostExit.lean](../formal/GhostExit.lean) proves these steps in `ghost_exit_le`, `ghost_avoid` and `ghost_lower`. The lower bound on the exit sum itself is a separate premise there.

For plus exterior conditions on a finite lattice set $S\ni0$, identify the exterior endpoints of its boundary bonds with $g$. In the first-exit estimate take $C=\{g\}$, $x=0$, $a=g$. The far factor is one, and removing $g$ leaves the free spin correlation in $S$ by [WiredSubgraph.lean](../formal/WiredSubgraph.lean). Thus [SummablePlus.lean](../formal/SummablePlus.lean) proves
$$
 M^+_S(\beta)\le \tanh(\beta)
   \sum_{u\in S,v\notin S,\,u\sim v}G_S(0,u).
$$
On $S=\Lambda_{r+1}$ the near endpoints are in $\Lambda_{r+1}\setminus\Lambda_r$, with multiplicity at most eight. Summability of the infinite free $G$ makes this shell sum vanish. Antitonicity in the plus volume extends convergence to all growing sets in `plusMag_tendsto_zero`.

## From finite-edge counts to an infinite-volume measure

The following gives a direct route to the free-box limits of [the current definitions in lemmas.tex](../lemmas.tex). It supplies joint total-variation convergence at **fixed** observation windows, without a rate in their size.

Fix $\beta\ge0$. Take a finite set $H$ of labelled lattice edges, an assignment $k\in\mathbb N^H$ and a source mask $A$. For a finite vertex set $D$ carrying all the edges of $H$, summing over the other counts gives
$$
 \mathcal W_D^A[n|_H=k]
 = w_H(k)\frac{Z_{D\setminus H}^{A+\partial k}}{Z_D^\varnothing}
 = \frac{w_H(k) G_{D\setminus H}(A+\partial k)}
 {\sum_{j\in\mathbb N^H}w_H(j)G_{D\setminus H}(\partial j)}.
$$
Here $D\setminus H$ retains all vertices and deletes just the **edges** in $H$. The denominator in the last quotient is $Z_D^\varnothing/Z_{D\setminus H}^\varnothing$. Its $j=0$ term is one.

* [Restriction.lean](../formal/Restriction.lean) proves the tested raw identity `observedRaw_restrict` on an arbitrary finite edge set. The map to the observed counts and the zero-extended complement is injective. Any pair outside its image has zero complement weight. Each term splits into the two factorial weights with the boundary shifted by $\partial k$.
* [CurrentLimit.lean](../formal/CurrentLimit.lean) defines the last quotient as `finiteLaw` and its limit as `law` in `IsingLattice.Cylinder`. The exterior spin correlations are monotone in $D$ and bounded by one. The exponential series $\sum_k w_H(k)=\exp(\beta |H|)$ dominates the count sums.
* [Cylinder.lean](../formal/Cylinder.lean) proves the identification with actual finite current tests in `finiteLaw_test`. The limit has mass $G(A)$ in `law_total`. The theorem `finiteLaw_tv` sums the absolute marginal discrepancy over all counts. For $H\subset K$, `test_project` proves agreement of the limit marginals on every bounded test. [PairCylinder.lean](../formal/PairCylinder.lean) proves convergence for an arbitrary bounded function of two observed count vectors. The second-current integral is a function of the first counts and can vary with $D$.
* [DiscreteExtension.lean](../formal/DiscreteExtension.lean) proves the projective extension theorem needed here. Given $\varepsilon>0$, choose a summable family of positive budgets $\delta_e$ with total less than $\varepsilon$. Use each single-edge marginal to choose $N_e$ with mass less than $\delta_e$ above $N_e$. The product of the finite intervals $[0,N_e]\cap\mathbb N$ is compact. A decreasing sequence of cylinders with empty intersection must eventually miss it because each cylinder is closed. A cylinder missing it is contained in the union of the excess events on its **own finite set** of coordinates. Its content is bounded by their budget sum. Thus the cylinder content is continuous at the empty set and admits a countably additive extension.
* [CurrentMeasure.lean](../formal/CurrentMeasure.lean) applies this theorem and proves uniqueness. The measure $\mu_\beta^A$ on all edge counts has total mass $G_\beta(A)$. When this is positive, `probability` divides by it. The product of two of these **unnormalised** measures has precisely the tested window masses of `pairTest`.

## Why the disconnection limits agree

The event of a path $a\leftrightarrow b$ in a double current is global. Cylinder convergence on its own would leave open the possibility of connections escaping the boxes. At a fixed summable temperature, [LocalDisconnection.lean](../formal/LocalDisconnection.lean) and [LocalTail.lean](../formal/LocalTail.lean) give the following independent check.

Let $D$ be the observation volume and $S$ the ambient volume. Hold $a,x,b,y$ fixed and use the two source pairs $ax,by$. If a path from $a$ to $b$ is missed by $D$, its component visits some $z\in S\setminus D$. Switch $a,z$ on that visit and drop the connection constraint. The first source becomes $xz$, and the other correlation is at most one. Thus the mass of the discrepancy is at most
$$
 \sum_{z\in S\setminus D}G_S(x,z)
 \le \chi-\sum_{z\in D}G(z-x).
$$
This vanishes as $D$ exhausts the lattice, uniformly in $S$. The fixed-terminal bound alone cannot be summed over $x,y$. The summable product $G(x-a)G(y-b)$ dominates both endpoint integrands and justifies the separate sum limit in [LocalQ.lean](../formal/LocalQ.lean). Its `finiteLocalQ_joint` permits simultaneous exhaustion by any cofinal ambient and observation volumes. Finite sums retain the full $\chi^2$ denominator and discard any absent terminal, including coincident ones.

[Direction.lean](../formal/Direction.lean) uses coordinate permutations of the entire finite volume to get the equality of the four positive directions in the limit. Exchanging the two pairs and translating proves reversal of the bond. These transformations also act on the endpoint test, which is why the equality on arbitrary directions in `q_fixed` uses the constant test. The decreasing box probabilities have limit $q$ in `qInfinity_eq`.

[GlobalDisconnection.lean](../formal/GlobalDisconnection.lean) proves that a global connection uses a finite path, hence is detected in some box. Continuity from above gives
$$
 (\mu_\beta^{ax}\otimes\mu_\beta^{by})[a\not\leftrightarrow b]=J_\beta(a,x;b,y).
$$
[StarLaw.lean](../formal/StarLaw.lean) proves that $\chi^{-1}\sum_x\mu_\beta^{ax}$ is a probability measure, equal to mixing source probabilities with endpoint weights $G(x-a)/\chi$. Endpoints of zero weight contribute zero. For two independent draws rooted at $0,e$ with $\|e\|_1=1$, `star_avoidWindow` identifies $q_R$ with the actual box disconnection probability and `star_avoid` identifies $q$ with the full disconnection probability. These arguments give no uniform tail as $\beta\uparrow\beta_c$.

## Components, parity and conditioning at a fixed temperature

[CurrentParity.lean](../formal/CurrentParity.lean) uses the complete star of each lattice vertex. Its boundary bit is a finite-edge test, so it equals the prescribed source bit almost surely by the finite-volume identity. Intersect these events over the countable lattice. This works for every $\beta\ge0$.

Let $A$ be supported on a finite set $P$ of sites. Switch $a,z$ when connected in a double current of masks $A,B$. The finite-volume unnormalised mass is bounded by
$$
 G_D(A+az)G_D(B+az)
 \le G_D(A+az)
 \le \sum_{u\in P\cup\{a\}}G(z-u).
$$
For the last inequality, add a sourceless current. The component of $z$ for sources $(A+a)+z$ contains a site of $P\cup\{a\}$, since otherwise it has odd parity. The cut used in [Pairing.lean](../formal/Pairing.lean) is finite even when the surrounding vertex type is infinite. A union bound and a switch from $z$ to the chosen site give the estimate. If $z$ already lies in that set its contribution is one.

Now fix $\beta\ge0$ with $\chi<\infty$. Exponential summability of $G$ implies the same for every translate. Indeed $e^{p|z|_1}\le e^{p|u|_1}e^{p|z-u|_1}$. Thus the mass that the component of $a$ leaves $\Lambda_r$ is bounded by $Ce^{-pr}$ uniformly in the ambient finite volume and in $B$, where $C,p$ depend on $\beta,P,a$. [ClusterTail.lean](../formal/ClusterTail.lean) proves this before any normalisation. [InfiniteCluster.lean](../formal/InfiniteCluster.lean) passes the bound to the actual current measure by taking the increasing union of finite-window hits. The double current has only finite components almost surely. So does the single current, by adding a sourceless supplement of mass one. [InfiniteParity.lean](../formal/InfiniteParity.lean) reads a finite closed cut on the union of its incident stars. The parity sum is even, so a single current with sources $a,x$ connects them almost surely.

For finitely many fixed roots $R$ allow **any joint event** determined by the two colours on every edge touching their components in the total. This includes boundary bonds of zero count. The Lean predicate ReadsComponents specifies this class. If the components stay inside $\Lambda_r$, that event is determined by a count vector on $\Lambda_{r+1}$, since any configuration agreeing there has the same explored data. Use the same count test on the finite pair padded by zero and on the infinite pair. The error is the sum of two escape bounds and the joint total variation on this fixed window. Sending the ambient volume to infinity after the cutoff choice proves uniform convergence over the entire class in [PaddedPair.lean](../formal/PaddedPair.lean), [CylinderTV.lean](../formal/CylinderTV.lean) and [ComponentTV.lean](../formal/ComponentTV.lean). [ReadPaths.lean](../formal/ReadPaths.lean) checks path tests allowing a prescribed set of forbidden edges or a restriction to a single colour.

The normalised version [ComponentProbability.lean](../formal/ComponentProbability.lean) identifies a positive limiting source correlation with the existence of one finite configuration of positive weight. Thus both finite source normalisers in an admissible pair are eventually positive. If $X_D=G_D(A)G_D(B)$ and $X=G(A)G(B)>0$, write $M_D,M$ for the unnormalised pair measures and $P_D,P$ for the source probabilities. For every event $U$,
$$
 X|P_D(U)-P(U)|\le |X_D-X|+|M_D(U)-M(U)|.
$$
This proves uniform convergence over explored events in the source probabilities for **fixed** masks, roots and summable temperature. The cost $1/X$ remains explicit. No estimate for growing separations, critical mixing or small survival probabilities follows from this fixed-parameter argument.

## The two bridge factors

Consider oriented bond $e=(u,v)$ in a finite graph. With sources $a,x$ and $\varnothing$, require positive total count at $e$. Delete **all** copies of $e$. The oriented bridge test requires $a\leftrightarrow u$, $v\leftrightarrow x$ and $a\not\leftrightarrow v$ afterwards. It ignores both deleted counts.

* If the first count were even, its odd-count support alone would connect $a,x$ off the bond. If the second count were odd, deleting it would force a second-current connection of $u,v$ off the bond. Both contradict the cut. Thus the first count is odd and the second even.
* [MarkedCount.lean](../formal/MarkedCount.lean) removes a selected count by exchanging it with a zero auxiliary count. Under this permutation the source is shifted by exactly the parity of the selected count at both endpoints. The remaining weight has its ordinary factorial factor and both original normalisers.
* [BridgeMass.lean](../formal/BridgeMass.lean) then switches $v,x$ in the total with $e$ empty. Conversely, currents of sources $a,u$ and $v,x$ with the two pairs separated force $e$ empty and satisfy the entire cut test. The unnormalised mass is $\sinh(J_e)\cosh(J_e)\,J_D(a,u;v,x)$ for a support bridge. Requiring exactly one copy in the total selects counts $(1,0)$, giving $J_e\,J_D(a,u;v,x)$ instead. The formulas include parallel bonds, zero couplings and coincidences of the source labels.
* [LatticeBridge.lean](../formal/LatticeBridge.lean) proves both identities for events of the actual independent infinite currents by the component convergence theorem. The explored roots may be taken to be $a,v$ and one fixed endpoint of the bond. Multiplicities are read on the bond itself, while the cut uses paths off it.
* In [Bridge.lean](../formal/Bridge.lean) and [Arrivals.lean](../formal/Arrivals.lean) each support mark charges its destination $v$. It is distinct from $a$ and belongs to the single first-current component. Otherwise a first-current path avoiding $v$ could also avoid any bond incident to $v$. Two distinct arrivals at $v$ are impossible. The off-first-bond component of $a$ misses $v$, so its path to the first near endpoint can avoid the second bond as well. Following the occupied first bond now reaches $v$ off the second, contradicting the second cut.

## From support bridges to a lower bound on the interaction

Keep the assumptions $\beta\ge0$ and $\sum_x G(x)=\chi<\infty$. In [MarkedStar.lean](../formal/MarkedStar.lean) the sampled endpoint $X$ remains a coordinate of the probability space. Its joint mass with the two currents on the fibre $X=x$ is
$$
 \chi^{-1} M^{ax}\otimes M^{\varnothing}.
$$
Here $M^{ax}$ is divided by the sourceless partition function and has mass $G(x-a)$. The joint probability in equation (onepiv) is therefore $\chi^{-1}\sinh\beta\cosh\beta\sum_x J(a,u;v,x)$. This formula handles zero-weight endpoints directly. For a single copy the coefficient changes to $\beta/\chi$.

For the first current rooted at zero, let $K$ be its component of zero. Each arrival charges a distinct member of $K\setminus\{0\}$. For a fixed signed direction $d$ and destination $v$ use translation by $d-v$ to convert $J(0,v-d;v,x)$ to $J(d-v,0;d,x+d-v)$. Reverse the first pair by symmetry. The map $(v,x)\mapsto(d-v,x+d-v)$ is a bijection. Summing over $v,x$ therefore gives $\chi^2 q$ for each $d$. The eight directions in [SingleSize.lean](../formal/SingleSize.lean) give
$$
 \mathbb E|K|\ \ge\ 1+4\chi\sinh(2\beta)q.
$$
For an upper bound add a sourceless supplement. [SingleVisits.lean](../formal/SingleVisits.lean) projects the one- and two-visit estimates onto the infinite lattice, then sums over the endpoint. In particular
$$
 \mathbb P(x\in K)\le G(x),\qquad
 \mathbb P(x,x+d\in K)\le [G(x)+G(x+d)]G(d)
$$
for all sites $x,d$. Thus $4\sinh(2\beta)q\le 1-\chi^{-1}$.

The interaction of two independent **single** weighted currents is the probability that their roots are connected in their sum. [CouplingG.lean](../formal/CouplingG.lean) identifies its sum over the second root with $\chi^2 g$, where
$$
 g=\chi^{-4}\sum_{x,b,y} [G(x)G(y-b)-J(0,x;b,y)].
$$
Absolute summability follows from the summed response estimate. The bracket also equals minus one half of the fourth spin cumulant. [SingleLaw.lean](../formal/SingleLaw.lean) gives the probability on finite sets obtained from $K$, including translation covariance. [SingleOverlap.lean](../formal/SingleOverlap.lean) applies the implication that two translated components with positive overlap have connected roots in the sum. Paths alternating between colours need no converse implication.

Consequently [Pivotal.lean](../formal/Pivotal.lean) discharges each premise of IsingOverlap.pivotal_bound on this law with the membership indicator as profile. The bubble in this step is $B=\sum_xG(x)^2$, the ordinary spin bubble. The resulting proposition (pivlower) holds for the actual lattice observables whenever $0<\beta<\beta_c$,
$$
 4Bg \ \ge\ (\chi^{-1}+4\sinh(2\beta)q)^4 \ \ge\ (8\beta q)^4.
$$
This gives $g>0$ and, on any interval $\gamma\le\beta<\beta_c$ with $\gamma>0$, $Bg\ge(8\gamma)^4 q^4/4$. To use this inequality for a recurrence in different variables still requires the estimates relating those variables to $B,g,q$.

## An upper bound from two ordinary hits

Let $\nu_a$ be the ordinary component law of a weighted current from $a$ with an independent sourceless supplement. Write $\mu_z$ for the marked two-arm law. For finite $Q$ the two laws satisfy
$$
 \mu_z(Q)=\chi^{-1}\mathbf1_{\{z\in Q\}}\sum_{b\in Q}\nu_b(Q).
$$
The ingredients here are the ordinary-to-marked transport in [ArmTransport.lean](../formal/ArmTransport.lean) and the full-lattice division by $\chi$ in each terminal weight.

For any translation-covariant score $0\le f(P,Q,z)\le1$, [DoubleMark.lean](../formal/DoubleMark.lean) proves the exact identity
$$
 \sum_b\sum_P\nu_0(P)\sum_Q\nu_b(Q)
       \sum_{z\in P\cap Q} f(P,Q,z)
   =\chi^2 \sum_{P,Q}\mu_0(P)\mu_0(Q) f(P,Q,0).
$$
First fix $P,Q$ and sum the second root over $Q$ at each common site. This replaces $\nu_b$ by $\chi\mu_z$. The remaining score averaged over $Q$ is bounded by one and still covariant, so moving the first mark to zero gives the other factor $\chi$. For the rearrangements at fixed $P$, the root sum is bounded by $\chi |P|$. The outer average is then finite by $\sum_P\nu_0(P)|P|=\chi$.

Choose $f=1/|P\cap Q|$, with value zero on an empty intersection. The inner sum becomes the indicator of a hit. [OrdinaryResponse.lean](../formal/OrdinaryResponse.lean) identifies the interaction at separation $b$ with the average response of the $b$ row to deletion of $P$, under $\nu_0$. This response is at most $\nu_b(Q\cap P\ne\varnothing)$. Dividing the sum by $\chi^2$ proves the bound in [ReciprocalUpper.lean](../formal/ReciprocalUpper.lean)
$$
 g\le\mathbb E_{\mu_0\otimes\mu_0}\frac1{|P\cap Q|}
 \le\mathbb E_{\mu_0\otimes\mu_0}\frac1{|P\cap Q\cap\Lambda_U|}.
$$
The last two denominators are at least one almost surely. The second counts common sites in a box using unrestricted paths. Passing to paths constrained to a window and estimating the resulting negative moment are separate steps.

## Switching on infinitely many bonds

In [InfiniteSwitch.lean](../formal/InfiniteSwitch.lean) fix $\beta\ge0$, two binary source masks $A,B$, a forbidden edge set $I$ and vertices $a,b$. Test a pair of currents by any measurable function invariant under redistributions preserving the total and the first counts on $I$. Restrict both product measures to the event that $a,b$ are joined in the total off $I$. The entire law of the test is unchanged under $(A,B)\mapsto(A+ab,B+ab)$.

To prove this, first require the path to stay in a fixed finite set of edges. A finite-window test of the preserved counts together with this event is a cylinder. In every finite ambient graph extend missing counts by zero and switch off $I$ in the designated path window. Pass to the free limit at fixed windows. Now let the path window increase. A connecting path is finite, so the union gives precisely the required event. The two restricted laws on the preserved data agree on every finite projection and therefore coincide. A measurable reconstruction puts every free edge unit into the second colour. Composing an invariant test with this reconstruction shows that it factors through the preserved data. This result keeps the two product masses unnormalised and requires no summability. Both infinite measures here use the same full-lattice coupling.

## The coefficient identity before division

There is a direct current proof of equation (cjn) in [CJNFields.lean](../formal/CJNFields.lean) and [CJNSwitch.lean](../formal/CJNSwitch.lean). Work initially with real fields. Label every occurrence of a derivative by a distinct element of $S$, even at repeated sites. The zero-field derivative of the moment generating function $g$ is the spin correlation with parity mask $\sum_{i\in S}\mathbf1_{l(i)}$. The Leibniz product sums over subsets $A\subset S$ assigned to the first current. In this notation the identity is
$$
 g_{xy}g-g_xg_y
   =\sum_K W^{xy}(K)\,g_{D\setminus K}^2.
$$
Deleting a site kills every field occurrence there, including two occurrences that would cancel in a parity mask.

Fix the component $K$ of $y$ in the uncoloured total. If some label $i$ of $S$ is in $K$, use that same label for every allocation and colouring at this $K$. Switch $y,l(i)$, and toggle membership of $i$ in $A$. This matches the two products at fixed $K$ by an involution. If all labels avoid $K$, the split product is impossible because its second colour has an odd cut. The first product requires $x\in K$ by the same parity argument. Exposing $K$ leaves the product on its complement with factor $W^{xy}(K)$, by the closed-component factorisation. Summing proves the identity with no division by a formal series. Substituting imaginary fields and dividing by the full partition factors are the subsequent algebraic steps.

## Many visits with a single factorial budget

[ActualVisit.lean](../formal/ActualVisit.lean) combines the labelled coefficient proof with a finite combinatorial reduction. For $p$ labelled sites, possibly equal to one another or to either endpoint, let
$$
 V(z)=\sum_{K\supset\{z_1,\ldots,z_p\}}W^{ay}(K),\qquad
 L_\pi(z)=G(a,z_{\pi(1)})\cdots G(z_{\pi(p)},y).
$$
Use $L_\varnothing=G(a,y)$ for $p=0$. For any finite list of assignments $z(\omega)$ with weights $m(\omega)\ge0$, **one order** $\pi$ suffices for the entire weighted sum,
$$
 \sum_\omega m(\omega)V(z(\omega))
 \ \le\ (2p+1)!\sum_\omega m(\omega)L_\pi(z(\omega)).
$$
The pointwise estimate is the special case of a single assignment. Replacing its chain by the sum over all permutations proves (manyvisit). Applying that weaker version before summing the locations would cost another factorial. The displayed formulation allows separate weights for each occurrence and even a non-product measure.

Here is a short way to keep the split connected. Distinguish the $2p+2$ occurrence labels. The external partition pairs the endpoints, then the two labels of each marker. The internal partition starts as one block, representing one coefficient. Each internal block has positive even size. Two labels are connected if every colouring constant on each block of both partitions gives them the same colour. This formulation replaces the choice of an Euler tour.

1. At a block $A$ to be split, omit its colouring constraint. Choose $i\in A$. The resulting exterior component of $i$ is a union of external pairs. It meets every other internal block either everywhere or nowhere. Subtracting those whole even blocks shows it meets $A$ evenly, so it also contains some $j\in A$ with $j\ne i$. Every split assigning $i,j$ to opposite children preserves connectivity, since they must still have the same colour. See [CJNLinks.lean](../formal/CJNLinks.lean).
2. Pay $(|A|-1)!$ per block. The possible assignments of the other $n=|A|-2$ labels have total child cost $\sum_{r=0}^n\binom nr r!(n-r)!=(n+1)!$, already including the zero terms with an odd child. Thus the product of costs pays for all terminal terms, also when the choice of the next block and its two labels depends on the earlier splits. [CJNChainCount.lean](../formal/CJNChainCount.lean) and [CJNResolve.lean](../formal/CJNResolve.lean) prove this simultaneously for all assignments.
3. At a terminal pairing, start at the first endpoint and follow the internal pair. A direct arrival at the second endpoint ends the entire connected circuit. Otherwise take the marker at the other end of this pair. Remove that internal pair and the marker, moving the initial endpoint to the far side of the marker. A colouring on the remainder extends by colouring both removed labels with the final endpoint colour. Connectivity therefore persists. See [CJNCircuit.lean](../formal/CJNCircuit.lean) and [CJNOrder.lean](../formal/CJNOrder.lean).
4. Each terminal pairing gives an order independent of site assignments. Choose an order maximizing its weighted chain sum. This pays for every terminal pairing within the initial factorial budget. [PointwiseVisit.lean](../formal/PointwiseVisit.lean) implements this maximization. For a common one-site weight, [CJNAssignment.lean](../formal/CJNAssignment.lean), [CJNChain.lean](../formal/CJNChain.lean) and [ManyVisit.lean](../formal/ManyVisit.lean) identify the chain with the recursive ordered kernel directly.

The coefficient hypotheses of the reduction are recorded in [CJNRules.lean](../formal/CJNRules.lean). The actual spin input comes from [CJNSplit.lean](../formal/CJNSplit.lean). The lower estimate there retains $2^p$. The simpler upper bound above uses only $2^p\ge1$.

## Reflection with one current

For the reflected-current estimate of Duminil-Copin and Panis (arXiv 2404.05700, §2), let $r$ be a reflection of a finite graph. Assume a specified involution of the edge labels, preservation of the nonnegative coupling profile, and no edge running directly between the two open half-spaces. Plane vertices are fixed. Parallel edges can be paired by the involution. Put $D(n)_e=n_e+n_{r e}$. Call a vertex wet if it connects to the plane in $D(n)$ and write $U(n)$ for the wet set. Let $W^A$ denote the current mass with boundary $A$ divided by the sourceless partition function. It has total mass $G(A)$.

The first step is a tested switch. Under any bounded test of $D(n)$ supported on the event that $y$ is wet, the mass is unchanged when toggling the pair $yr y$ in the boundary, for $y$ on the nonnegative side. [FoldWeight.lean](../formal/FoldWeight.lean) and [FoldRaw.lean](../formal/FoldRaw.lean) add a zero-coupling auxiliary current and permute its counts with those on the negative side of the original. This moves both colours onto the nonnegative side. Plane bonds can stay in the first colour. Summing over the second boundary gives exactly the original mass. The first plane point accessible to $y$ is chosen using the uncoloured folded total. A path to it requires no plane bond. Switch to that point and reindex the second boundary. The two plane labels cancel because the point is fixed by $r$. The construction is in [FoldPaths.lean](../formal/FoldPaths.lean) and [FoldSwitch.lean](../formal/FoldSwitch.lean).

For $a,x$ on the nonnegative side every original path from $a$ to $r x$ hits the plane. Thus [FoldTouch.lean](../formal/FoldTouch.lean) gives
$$
 W^0(y\in U)=G(y,r y),\qquad
 W^{ax}(x\notin U)=G(a,x)-G(a,r x).
$$
[FoldExposure.lean](../formal/FoldExposure.lean) and [FoldComparison.lean](../formal/FoldComparison.lean) give the bondwise estimate for $a,x,y$ on this side,
$$
 \sum_n W^0(n)\,\mathbf 1_{\{y\in U(n)\}}G_{D\setminus U(n)}(a,x)
 \ \le\ [G(a,x)-G(a,r x)]\,G(y,r y).
$$
Here $D\setminus U(n)$ denotes the original graph with the wet vertices deleted. Expose $U(n)$ to insert the two exterior sources $a,x$, using the zero convention when either is deleted. On the resulting event $x$ is dry and $y$ wet. Fix the union $K$ of the folded component of $x$ with its reflection. It contains $a,x$, avoids $y,r y$, and misses the plane. Switch $y,r y$ while preserving $K$ and all wet indicators. Now drop the indicator on $y$ and expose $K$. The exterior pair contributes $G_{D\setminus K}(y,r y)\le G(y,r y)$, while fixing $K$ still forces $x$ dry. Summing the dry mass gives the claimed difference. This reasoning never divides by the potentially small probability of a dry configuration. The finite statement and the choice of symmetric lattice volumes are separate steps.
