# Localising a connection to the root

[The local path corollary](../proofs/crossings.tex) is needed when a loss of survival is detected outside an earlier observation box. A current can return to a site inside the box after first travelling a long distance. Reading the counts in a slightly larger box would then miss that connection. Summing a separate error for each inner site would cost its entire volume. The proof below bounds the event that **any** site is missed.

## Statement and inputs

Write $L(r)=(\log(r+2))^8$ and $d(n,N)=L(N)^2\sqrt{n/N}$. Use the sup norm with any lattice centre $o$, including a centre absent from the graph. For $a\in\Lambda_n(o)$ write $E_{n,N}$ for the event that some $z\in\Lambda_n(o)$ is connected to $a$ in the positive-count support and is not connected to $a$ using only edges in $\Lambda_N(o)$. A path may have length zero. In a pair the support is that of the sum. The two currents have the **same** starting site.

[Detnear.lean](../formal/Detnear.lean), theorem `IsingLattice.detnear`, assumes two homogeneous spin bounds at one ceiling $\theta$.

* `InfraredMajorant θ I` means $I\ge G_\theta(v)(1+|v|)^2$ for every lattice site $v$. Assume $I\ge0$.
* `SharpEnvelope θ A B c` means $\theta,c>0$, $A,B\ge0$, and for some $\delta>0$, every $0<t\le\delta$ admits $\ell>0$ with $\ell\sqrt t\le A\log(1/t)$ and $G_{\theta-t}(v)\le B\exp(-c|v|/\ell)$ for all $v\ne0$. In this statement $B$ is an envelope constant. [SpinBounds.lean](../formal/SpinBounds.lean) gives one conditional construction at $\theta=\beta_c$ in `DP13.envelope`, using the precise spin inputs there. No susceptibility exponent enters either hypothesis.

There is one $K>0$ for all integers $1\le n\le N$, temperatures $0\le\gamma\le\theta$, finite subsets $S$ of the lattice, couplings $0\le j_e\le\gamma$ on their nearest-neighbour bonds, roots $a\in S\cap\Lambda_n(o)$ and nonnegative weights $h,k$. The condition `RowBound γ o N h F` requires
\[
  \sum_y G_\gamma(y-z)h(y)\le F \qquad(z\in\Lambda_{2N}(o))
\]
with convergence expressed by `HasSum`. For $k$ the bound is $H$. The original support restriction on $h,k$ is unnecessary here. Let $W_h=\sum_x h(x)\mathcal W_j^{ax}$ and $W_k=\sum_y k(y)\mathcal W_j^{ay}$. An arbitrary mask in each sum discards the term if its root or terminal is masked. Site deletion additionally requires zero strength on each incident edge. These laws are divided by their own vacuum partition functions, with no renormalisation of $h,k$ after any change of graph. Then
\[
 W_h(E_{n,N})\le F K d(n,N),\qquad
 (W_h\otimes\mathcal W_j^\varnothing)(E_{n,N})\le F K d(n,N),\qquad
 (W_h\otimes W_k)(E_{n,N})\le F H K d(n,N).
\]
The first formula is `missMass`, the next `supplementedMiss`, and the last `pairMissMass`. The finite row restriction follows from `ambient_row_le` in [AmbientRow.lean](../formal/AmbientRow.lean). The `PathScales` specialisations also work with just the indicated row bounds on the finite graphs.

## How the stopping argument works

1. **Exact prefix factorisation.** In [PrefixSwitch.lean](../formal/PrefixSwitch.lean), fix an inspected bond set $D$, a vertex $u$ and a predicate $P$ which reads only counts on $D$. The second field of `Certificate` requires that whenever $P$ holds, the boundary on $D$ is $au$ in mod-two notation. Write $j'$ for $j$ erased on $D$ and $b_D n$ for the counts off $D$, extended by zero. For every bounded signed test $f$, `prefix_switch` gives
   \[
     \mathcal W_j^{ay}[\mathbf 1_P f(b_D n)]
         =\mathcal W_j^{au}[P]\,\mathcal W_{j'}^{uy}[f].
   \]
   Add a vacuum current on $j'$. Fix the uncoloured total $T$ with $P(T)$ and boundary $ay$. The predicate reads the first colour alone on every positive-weight split, since the second has no units on $D$. Toggle **all** units off $D$. This labelled set has boundary $uy$ by the certificate and is fixed across every split of $T$. Off $D$ the couplings agree. On $D$ there is no toggle. The resulting sources are $au,uy$ and the residual test has moved to the second colour. [WeightedSwitch.lean](../formal/WeightedSwitch.lean) supplies the factorial weights and absolute summability. The vacuum denominators are unchanged, even when a source weight vanishes.
2. **One exposed set at a first visit.** [OddTrail.lean](../formal/OddTrail.lean) picks an unexamined incident edge as a function of the current vertex and previously examined set. It reads the whole count, moving along the edge precisely when the count is odd. An even count consumes the edge without moving. The exposed boundary after every step is the pair of the start and current head. Until reaching the actual terminal $y$ the remaining boundary is nonempty at the head. Thus the scan reaches $y$ within the number of bonds. If $a=y$ the first visit is at step zero. The event that the first visit to $u$ has inspected set $D$ is certified by `prefix_certificate`. Replaying the scan uses only the counts on $D$ through that time. For each $u$ two different $D$ cannot both be first. The scan may continue beyond $y$, which is useful for upper bounds on mark events.
3. **Disintegration without dividing.** In [TrailMass.lean](../formal/TrailMass.lean) `firstMass_sum` sums the prefix factors over $D$ to exactly $G_j(a,u)$. Indeed under the $au$ source every scan reaches $u$. For a continuation event `after_mass` multiplies each prefix by its own remaining-domain mass before summing. The continuation after reaching $y$ is sourceless. At a mark $u$ the source is $uy$. For an upper bound on a hit by this continuation, add a sourceless copy on **the same** $j'$, retaining the original terminal rule and allowing the discarded labels back. This is `after_hit_terminal`.
4. **A simultaneous cover.** Fix an inner radius $U$, an intermediate $m$ and $16m\le N$. In [TrailGeometry.lean](../formal/TrailGeometry.lean) run through the first visit to $y$. If a visited head of height at most $m$ fails local attachment to $a$, a preceding head is outside $\Lambda_N$. Look at the visited set up to that excursion. Either it uses at most $b=N^2/L(N)$ distinct sites in the window $V=\{\lceil N/4\rceil\le |z-o|\le\lfloor N/2\rfloor\}$ or at least $b$ distinct sites $u$ in $V$ satisfy the continuation hit of $\Lambda_m$ after their first visit. Every traversed edge between that first visit and the return was still present at the visit.

   In the other case every visited site of height at most $m$ is locally attached. For any missed $z$ of height at most $U$, let $K_z$ be its residual component after the first visit to $y$. If $K_z$ stayed strictly below $m$, it would be disjoint from the visited set. Every edge off the visited set is unexamined. Any possible original edge leaving $K_z$ must therefore meet the visited set. Its visited endpoint has height at most $m$ because the lattice height changes by at most one. Such an edge would give the missing local connection. Hence $K_z$ would be closed under every original edge and contain $a$, a contradiction. This proves `residual_escape`. A missed site thus forces a residual crossing from $U$ to $m$. The argument makes no choice of a unique trail for a support path and charges no sum over $z$.
5. **Actual costs.** [TrailCover.lean](../formal/TrailCover.lean), `miss_price`, gives short-path mass plus row mass times residual crossing probability plus $b^{-1}\sum_{u\in V}G_j(a,u)$ times the uniform continuation hit mass. [TrailRate.lean](../formal/TrailRate.lean) combines `detnear_short` from [ShortPrefix.lean](../formal/ShortPrefix.lean), `annulus_cost` from [AnnulusRate.lean](../formal/AnnulusRate.lean) and `hitbox_row` from [HitExitRate.lean](../formal/HitExitRate.lean) for **every** inspected set. For $8|a-o|\le N$ the first-visit sum is at most $64\,\mathrm{boxFactor}\, I N^2$. With $g(u,v)=\mathrm{neutralFactor}(B,I)\,u^2 L(u)L(v)/v^2$ the resulting single cost is $F$ times
   \[
    D(U,m,N)=\frac{\mathrm{shortFactor}(B,I)}{N^4}
      +g(U,m)+\mathrm{returnFactor}(B,I)\frac{m^2 L(m)L(N)}{N^2}.
   \]
   This is `localPathRate`. The numerical requirements are `GapScale θ B I U m`, `CrossingReady θ B N` and $16m\le N$. The first requires $32U\le m$ and readiness at $U,m$. Readiness is stated in [NeutralRate.lean](../formal/NeutralRate.lean) and holds uniformly above a fixed threshold by `eventually_crossingReady`.

## The pair and the uniform constants

[PairCover.lean](../formal/PairCover.lean) gives a deterministic cover for a failure in the sum inside $\Lambda_M$. A missed $z$ must have a sum component reaching radius $N$, since otherwise its whole component would be local. From $z$ take a path to height $\lfloor U/2\rfloor$ and follow it backwards to $2M$. This gives a crossing in the belt $[M,U]$. If the belt component touches a single-current component of the root, the contact site $w$ is at height at most $U$ and attached to $z$ inside $\Lambda_N$. Local attachment of $w$ in that single colour contradicts failure at $z$. Thus one of the two single-colour failures inside $\Lambda_U$ occurs or the crossing is missed by both source components.

[ClearPrice.lean](../formal/ClearPrice.lean) charges the last event by the neutral count. The helpers `localCluster_pad` and `clear_pad` ensure that translating the centre to zero preserves the comparison, since a positive-count path cannot leave the embedded graph via a zero extension. For fixed terminals the neutral cost includes **both** correlations. [TrailPair.lean](../formal/TrailPair.lean) and [TrailPairRate.lean](../formal/TrailPairRate.lean) first give the bound
\[
 M_h R_k + R_h M_k + R_h R_k g(M,U),
\]
where $M_h,M_k$ denote the two single-colour failure masses at $(U,N)$ and $R_h,R_k$ the original row masses. This is at most $FH[2D(U,m,N)+g(M,U)]$. Here $32M\le U$ and readiness is required at $M$ as well. Even differing strengths are allowed outside the common belt in `detnear_pair`. For a vacuum supplement use $k=\mathbf1_{\{a\}}$ with empty mask and the same couplings, so the second boundary is $aa=\varnothing$ and every shifted row is bounded by one by `correlation_le_one`.

[TrailScale.lean](../formal/TrailScale.lean) takes a fixed integer $d_0\ge32$ above the readiness threshold. For $N\ge d_0^4 n$, take $p=\lfloor(N/n)^{1/4}\rfloor$, $M=d_0 n$, $U=pM$, $m=pU$. Then $p\ge d_0$ and $pm\le N\le(2p)^4 n$. All three costs are bounded by fixed multiples of $L(N)^2/p^2\le4d(n,N)$. Enlarge the single and pair events from $n$ to $U$ and $M$ respectively. For the smaller ratios use the full mass bound and $1\le d_0^2 d(n,N)/L(0)^2$. This proves a common integer-scale constant with no rounding losses or support cutoff.

## Downstream use and verification

In [DetourControl.lean](../formal/DetourControl.lean), `detour_le_misses` covers `detourMass` at the two cuts $C,D$ by the sum of the two single failures at $(C.M,C.R)$ and $(D.M,D.R)$. The terminals have weight $1/\chi(\gamma)$, with $\sum G_\gamma<\infty$. `cutData_of_paths` uses two explicit intermediate radii and the single-colour bound. Alternatively [DetourUniform.lean](../formal/DetourUniform.lean), `uniform_cutData`, supplies the path hypothesis for **all** windows from the one numerical inequality
\[
 K[d(C.M,C.R)+d(D.M,D.R)]\le t_0 .
\]
The constant precedes the choice of $\gamma\le\theta$ and the windows. For the radii in [the endpoint ledger](formal-free-endpoint.md), each ratio is of order $\exp(-5H)$ with $H=j^{1/100}$, and the logarithmic factor is $O(j^{16})$. Thus this path cost beats every fixed inverse power. The independent `Costs` inequalities, `ProductsAt`, the relative bound on $q_R/q$ and `MarkedAt` are still required. This calculation supplies no inverse-moment bound and no estimate of the marked deficit.

Each of the fourteen modules linked above was checked with Lean 4.19.0 in an ignored draft directory before `lake build Ising4D.formal.<Module>`, exit 0. A joint rebuild target is `lake build Ising4D.formal.DetourUniform`. For the thirteen modules through `Detnear`, a separate import checked all 97 public theorem types and printed 31 public definitions or structures. The same check added four theorem types and one definition in `DetourUniform`. Each declaration also had a transitive `#print axioms` check. Both scans exited 0, with dependencies confined to subsets of `propext`, `Classical.choice` and `Quot.sound`. The homogeneous envelope and infrared hypotheses remain arguments of the theorem. Compilation and axiom inspection cannot establish them.
