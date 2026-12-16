# Why the earlier disconnection survives in the finite comparisons

The [switching correspondence](formal-switch.md) gives the law and the labelled toggle. This note maps the additional tests and changing graphs to the paper. Read the exact declarations in the [Lean inventory](../../context/LEAN_DECLARATIONS.md). These results apply to **finite graphs**. They leave the size of crossings, the lower tail of the intersection count and all passages to the thermodynamic limit to separate arguments.

Throughout, `G : Bonds E V` has finitely many nonloop bond labels and finitely many vertices. A count vector takes arbitrary natural values. Nonnegative strengths $J_e$ may vanish. A supplementary current always has empty sources. Write $W_J^A$ for the mass with source vector $A$, divided by $Z_J^\varnothing$, and $u_A=Z_J^A/Z_J^\varnothing$. The two-current integral `pairW G J K A B` uses $Z_J^\varnothing Z_K^\varnothing$. It has total mass $u_Au_B$ when $K=J$. [Observe.lean](../formal/Observe.lean) gives monotonicity in bounded tests and $|W_J^A[F]|\le M u_A$ for $|F|\le M$. This explains the factors multiplying every error below.

## Identity on a random complement

[Adaptive.lean](../formal/Adaptive.lean) proves [eq:adaptiveswitch and eq:adaptivesandwich](../proofs/adaptive.tex). For the paper take $A=px$. The code allows any first source vector $A$.

* `Exposed G S` requires that, for every $n,m,m'$, equality of $m,m'$ on every edge incident to $S(n,m)$ implies $S(n,m)=S(n,m')$. `ReadsExposed` requires the same implication for the test $f$. It may read the entire first current. All signed tests have an explicit absolute bound.
* `remaining G J S b y` is the correlation on the graph with all edges incident to $S$ set to zero, with value **zero** if either designated terminal is in $S$. This condition is enforced even for $b=y$. Missing terminals of the original graph must be discarded before instantiating the result.
* `retained G J S b y m` is zero in the same missing-terminal case. Otherwise it is the sourceless probability, on the graph with $S$ deleted, that $m+k$ joins $b$ to $y$ along edges with both ends off $S$. A present repeated pair uses a path of length zero.

For a fixed value $T$ of $S$, `fixed_set_switch` moves the pair $by$ from a third current $k$ on the complement to $m$ on the full graph, holding the counts of $m$ incident to $T$ fixed. A nonzero $k$-mass gives a path off $T$. The path switch is made on the uncoloured total $m+k$. The denominator for $k$ is the sourceless partition function on the actual complement. `pairW_by_selection` partitions the bounded integrals over the finite set of possible $T$, and `adaptive_switch` proves stability of the test multiplied by the selector $\mathbf 1_{\{S=T\}}$ in **both** directions. The resulting exact identity is
\[
 W_{J,J}^{A,0}[f\,G_{D-S}(b,y)]
 =W_{J,J}^{A,by}[f\,R_S(m;b,y)] .
\]
The proof sums over all counts with the factorial weights. No source normaliser is inverted.

For a forbidden edge set $I$, `localCluster G N I a` is the component of $a$ in $N$ using edges outside $I$. For a box $U$ take $I$ to be edges incident to its complement. `localCluster_exposed` proves that the local sum component $S$ is exposed. `retained_of_miss` gives $R_S=1$ if the whole single component of $b$ in $m$ misses $S$ and $\partial m=by$. If $b\in S$, $R_S=0$. Thus `adaptive_sandwich` puts the middle mass between the single-component avoidance and the earlier **local disconnection** mass, with the same nonnegative test on all three. Larger deletions in an upper bound are allowed by `remaining_antitone` in [Deletion.lean](../formal/Deletion.lean).

If $S$ is closed under all positive bonds of $m$, `closed_second_identity` gives exact avoidance of $b$. Closure under the sum suffices by inclusion. In particular, `cluster_weighted_disconnection` gives the mass in `eq:Jdef` with the first full component fixed to a specified set $T$, multiplied by $G_{D-T}(b,y)$. The law of the second source pair still depends on $T$.

The same mechanism proves `eq:annular-avoidance` in [the alternative price argument](exterior-price.tex). Begin with the whole first single component intersected with $H$. `annularSites` closes this seed under sum paths in $H$, and `annularUnion` closes the result under all second-current paths. `reachFrom_exposed` proves stability under each operation. `annularEvent_iff` identifies the path event precisely with $b$ in the final union. `annular_avoidance` gives the corresponding difference of correlations. The hypothesis of second-current closure is the reason for the last operation.

## One graph for each side of a joint test

[Remote.lean](../formal/Remote.lean) proves the finite part of [eq:remoteexchange](survival-bridge.tex). In `remote_exchange` the two graphs have strengths $J,K$ agreeing off an exterior bond set $O$. Every tested inner edge $I$ has at least one endpoint in a vertex set $L$. Every exterior edge has at least one endpoint in $R$. The root $a$ of the first source pair $ax$ lies in $R$. For any joint test $F$ reading only the first input on $I$ and the second on $O$, $|F|\le M$, the theorem is
\[
 \left|W_J^{ax}[F(n,n)]-W_{K,J}^{0,ax}[F(n,m)]\right|
 \le 2M W_{J,K}^{ax,0}[L\leftrightarrow R\text{ in }n+m].
\]
No factorisation of $F$ is assumed. On a noncrossing total with boundary $ax$, `remote_movable` exchanges all copies in all sum components touching $R$. This includes $x$ by parity, including $x=a$. `graph_exchange` swaps the graphs along with the exterior counts. The product denominator is unchanged. On the exceptional totals, swapping every count gives equal untested masses in the two orders. `graph_exchange_error` charges each of them once. The analytic source-hit and neutral-crossing estimates are still needed for the small relative error in the paper.

## Two simultaneous hits and the local error

Let $S=S(n+m)$ be exposed and closed under the sum. For $A=ax$, $B=by$ and a bounded exposed test $F=f(n+m)$, `two_pair_avoidance` proves
\[
 W_{J,J}^{A,B}[F\,\mathbf 1_{\{a,b\notin S\}}]
 =W_{J,J}^{0,0}[F\,G_{D-S}(a,x)G_{D-S}(b,y)].
\]
The first removal keeps the other avoidance indicator. The second keeps the first depleted correlation. For $S$ the union of sum components meeting any fixed set $T$, `set_union_hit` gives `eq:set-union-hit` in [the alternative proof](exterior-price.tex), counting the event once regardless of the number of hit sites.

In [eq:testremote](../proofs/charges.tex) take $S$ to be the full sum component of the mark $v$. Write $\Delta_A=W_J^A-u_A W_J^0$ and $D_A=u_A-G_{D-S}(a,x)$, with $D_B$ defined analogously. Let $H_A=\{a\in S\}$ and $H_B=\{b\in S\}$. `test_remote` is the unnormalised identity
\[
 \begin{aligned}
 &W_{J,J}^{A,B}[(\mathbf 1_{H_A\cup H_B})F]
 -u_B W_{J,J}^{A,0}[\mathbf 1_{H_A} F]
 -u_A W_{J,J}^{0,B}[\mathbf 1_{H_B} F]\\
 &\qquad=(\Delta_A\otimes\Delta_B)[F]-W_{J,J}^{0,0}[F D_A D_B].
 \end{aligned}
\]
For positive $u_A,u_B$, division by their product gives the paper's probability identity. The mass identity includes zero correlations. For $x=a$ the vector $A$ vanishes and $\Delta_A=0$, yet $H_A$ still uses the designated root. Here $G_{D-S}(a,a)$ is the indicator $a\notin S$. Thus the designation survives even at an isolated root.

[Peel.lean](../formal/Peel.lean) supplies the following estimates for [lem:peel](../lemmas.tex) and `eq:testremote`.

1. For a fixed seed set $U$, `swept` means the union of **single** components meeting $U$. `ReadsSwept` permits all counts incident to that union. `peel_exact` expresses the $A$-mass of a bounded signed test with the source component missing $U$ as the sourceless integral against the correlation after deleting the swept set. `peel` bounds this integral for nonnegative tests by $u_A$ times the sourceless integral. `peel_integrable` extends the inequality to all nonnegative real tests with summable sourceless integral, proving summability on the left by truncation.
2. Put $p_A=W_J^A[\mathcal C_a\cap U\ne\varnothing]$. `peel_delta` expresses $\Delta_A$ on the permitted tests as a difference of two nonnegative measures of mass $p_A$ each. Thus `peel_tv` gives $2Mp_A$ on signed tests bounded by $M$, and `peel_tv_nonneg` gives $Mp_A$ on $[0,M]$.
3. `product_variation` applies the nonnegative bound in one coordinate, then the signed bound in the other. This gives $2Mp_Ap_B$ for a single joint test taking values in $[0,M]$ and reading counts incident to the designated regions. The two regions and the two graphs can differ in this step.
4. `localCluster_observes` and `localCluster_reads_full` discharge the two support conditions for $F=g(\mathcal C_v\text{ within }U)$. `test_remote_local` bounds the left side of the displayed identity by $2Mp_Ap_B$. It uses the sign of the last term and requires $0\le g\le M$. In particular, after fixing an independent component containing $v$, a reciprocal intersection count can be used with $M=1$, defining the test as zero when the intersection is empty. This supplies no inverse-bubble gain on its own.

## Reproduction and remaining scope

From the repository root, `lake build Ising4D.formal.Peel` imports all four modules. The integrated build and separate inspections of the theorem types, definitions and transitive axioms succeeded on Lean 4.19.0 with the pinned mathlib. The direct inspection covered 60 public theorems and 12 definitions. It found only subsets of `propext`, `Classical.choice` and `Quot.sound`. The project-wide check is `python3 context/build/audit.py`.

The statements here concern realised terminal labels. Summing the inequalities under nonnegative terminal weights preserves the indicated full weights if every missing designated term is discarded. The separate infinite-volume and summability arguments, admissibility of shifted endpoints, quantitative crossing bounds, and use of the estimate after random deletions still require verification. See [the survival audit](audit-survival.md) and [the finite error budget](price-inputs.md).
