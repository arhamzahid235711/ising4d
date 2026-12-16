# From count currents to a single tested switch

**Finite-volume Lean results.** The modules through `ToggleCriterion`, `Exposure` and `Hole` compile on Lean 4.19.0 with mathlib v4.19.0. The proofs below do not assume the scaling law or the annular estimates. Their statements stop at the finite graph. The project declaration inventory records types and foundation dependencies. All probability language in this note presupposes nonnegative couplings.

The relevant paper text is [the switching lemma and partition defect](../proofs/toggle.tex), [the one-visit identity](../lemmas.tex), [the local annular path step](../proofs/crossings.tex) and [the uncapped insertion](../proofs/mixing.tex). All declarations below use `IsingCurrent`, except for the original `CurrentSwitch` lemma.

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
