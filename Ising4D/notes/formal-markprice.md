# From a two-window comparison to the earlier survival factor

This continues [the finite price ledger](formal-price.md). It records what the hypotheses of `eq:Kapprox`, `eq:Lapprox`, `eq:survfactor` and the weighted parts of `prop:price` amount to for the spin graph. The last step below proves one explicit version of `eq:qroughstep`. The radius and error choices in the manuscript still need verification in that version.

## The input and its units

In `IsingCurrent.Price`, `test G J a h F` sums the single-current mass for sources \(a,x\) against \(h(x)F(n)\), divided by the vacuum partition function. Its mass can be strictly less than one. In `PriceProduct.lean` the exact `ProductGap G J K L a b h h₀ k I O ε` assumption is
\[
 T_{J,a,h}[F(n,n)]
 \le T_{K,a,h_0}\!\left[T_{L,b,k}[F(n,m)]\right]+t\varepsilon
\]
for every real \(t\ge0\) and every \(0\le F\le t\) reading the counts on \(I\) in its first argument and \(O\) in its second. No factorisation of \(F\) is required. Here the masks \(I,O\) designate **allowed** edges. In `markWindow` and `above` the masks designate **forbidden** edges. Taking the complement at the interface matters.

* `PriceGap.spin_product` in namespace `IsingLattice` specialises `spin_gap`, giving this conclusion with \(\varepsilon=121U^4d\) for the `TwoEnds` graph, the three prescribed terminal masks and the inner and outer cuts. Its premises include `ChainCounts`, three `RowTolerance` bounds, the two profiles at the near root, profiles at all the insertion sites, the exterior root profile and two `SeriesRate` bounds. The one-sided test follows by taking the signed bound with a terminal-independent test. The theorem still requires the geometric and row bounds at **each** invocation.
* `PriceRestore.Restore` records \(0\le K\le J\), agreement on the read edges, and \(1-\text{partition_ratio}\le\kappa\). For \(h\le h'\), \(h\ge0\) with mass \(\le p\) on \(K\), `Restore.test_le` adds \(\kappa p t\) when passing to \(J,h'\). This uses `sgdom` and the bound before dividing by any small correlation. `GapScale.restore_union` first erases one tested region in both graphs to estimate the second defect. This avoids an assumption of independence of the windows.
* `PriceLeg.Reversed` requires \(p>0\), a nonnegative ambient graph \(U\), nonnegative reference terminal \(u\) of mass at most one at \(v\), the ambient finite two-point mass \(\le p\), and a comparison from \(v\) with the pin at \(a\) of weight \(1/p\) versus \(u\) near \(v\). `fixed_pin` and `reverse_pin` take \(p=G_\gamma(v-a)\) in both readings. `Outgoing` requires a nonnegative terminal dominated by \(t\) times a subprobability terminal on \(U\), itself either \(u\) or comparable near \(v\). For the susceptibility treatment `weighted_outgoing` has \(t=1\) and uses \(u=1/\chi(\gamma)\). `PalmRule` permits any further masks bounded by \(u\).

## What survives a random deletion

`PriceLocal.first_of_products` proves the joint first comparison from the product at \(a\) with a pin at \(v\), the reversed product, two restorations and the exchange bound. The exchange uses the remote switch on the second leg. `second_of_products` applies the later comparison at each supported first observation \(w\). Write \(D=w_1\cap L\) for the later deletion and \(A=w_{2,1}\) for the earlier component. `marked_earlier` proves \(A\subseteq D\), \(A\subseteq\Lambda_s\). The comparison is on the graph with \(D\) deleted, restored to the earlier graph with \(A\) deleted, and the earlier terminal is masked at \(A\). When a required root is erased the contribution is zero. The second-product hypothesis is uniform in all deterministic \(A\subseteq\Lambda_s\) avoiding the two endpoints. Thus the argument holds after freezing \(w\) and the test of the far components can depend jointly on both of them.

The following names in `IsingLattice` fix all radii and normalisations.

| File and statement | Input at a retained mark \(v\) |
|---|---|
| `PriceWeighted.MarkScale` | \(0\le\gamma\le\beta\), `GapScale β B C s M`, `GapScale β B C m N`, \(4M\le R\), \(m\le M\). Here \(B,C\) are envelope constants. |
| `PriceWindow.MarkSite` | \(0\le j\le k\le\gamma\), equality \(j=k\) for bonds whose left endpoint has radius \(\le M\), \(j=\gamma\) when its distance to \(v\) is \(<N\), \(R\le |v|\). All three restorations are uniform in the choice of erased sites outside distance \(N\) from the mark. |
| `PriceRetained.EarlierProduct` | `ProductGap` for \(k,k,\gamma\), both roots \(a\), terminal \(v\) pinned in full \(G_\gamma(v-a)\) units, earlier terminal \(h_0\), both windows \(\Lambda_s(0),\Lambda_m(v)\). |
| `PriceRetained.LaterProduct` | `ProductGap` for \(k-A,k-A,\gamma\), both roots \(b\), terminal \(v\) pinned in full \(G_\gamma(v-b)\) units, masked earlier terminal \(l_0\), only \(\Lambda_m(v)\) read. |
| `PriceEstimate.PairInputs` | Above, `ReverseAt` for both roots, \(\operatorname{dist}(v,L)>N\) and \(\Lambda_m(v)\) within the far test set. |

Put \(g_1=\text{gapError}(B,C,s,M)\), \(g_2=\text{gapError}(B,C,m,N)\). The switching exception from `MarkScale.exchange` costs
\[
 X=g_1+\text{windowFactor}(B)\,144C\,M^2\,\text{crossingLog}(M)/(1+R)^2.
\]
The first error is \(3\varepsilon+g_1+2g_2+2X\), the later error \(3\varepsilon+2g_2\). Their sum is `priceError`. For \(\varepsilon\ge0\), \(|a|\le s\), \(d\le s\), \(\Lambda_s\subseteq L\), `Summable (G γ)` and the four `PalmRule` conditions, `MarkScale.pair` bounds the contribution of \(v\) by
\[
 G_\gamma(v-a)G_\gamma(v-b)\bigl[J_d(k;h_0,l_0)\,
          \text{pairInverse}(\text{markRef}_v)+\text{priceError}\bigr].
\]
The earlier \(J_d\) appears by integrating the conditional mass on the graph depleted by \(A\), before doing any division by \(q\). `MarkScale.side` replaces the far reciprocal by the test against a prescribed subset containing \(v\) and requires a uniform additive amount bound for every earlier \(A\). `PriceSum.MarkScale.ordered` sums that side with error \((\text{firstBound}+\delta)\sum_{v\in P}G_\gamma(v-a)\) plus full cost \(\sum_{v\in P\setminus V}G_\gamma(v-a)\). Its integrated leading term is still \(J_d\) times `remoteRow`. The dependence of that row on the original generating currents must be treated when averaging it.

## From a local reciprocal to a lattice quantity

1. `PriceInverse` proves `single_cut` and `pair_cut`. All positive-mass components contain the mark. The reciprocal is bounded by one on its support. At a smaller radius \(n\le m\), extending one restriction costs at most the missed-visit mass. Extending twice costs at most twice this error. This step compares the actual weighted law to the reference in the preceding display without postulating a density for a random depleted domain.
2. `PriceWhole` proves `pairPalm_tendsto` for every fixed bounded test. `volumeReciprocal_in` identifies the finite test for every volume containing \(\Lambda_n(v)\). `volumeReciprocal_tendsto` uses the translated whole-component pair and fixed \(\gamma\) with summable \(G_\gamma\).
3. `PriceMoment.mark_inverse_eventually` applies `PathScales β B C K n m` and gives, simultaneously at all \(v\) of a fixed finite set and eventually in the volume,
\[
 \text{pairInverse}(\text{markRef}_v)\le
 \text{meanReciprocal}(\gamma,n)+2K\,\text{pathProfile}(n,m)+\delta
 \qquad(\delta>0).
\]
Here `meanReciprocal` is the expectation of \(1/\#(P_1\cap P_2\cap\Lambda_n)\) for independent actual Palm components. `meanReciprocal_le` proves an upper bound \(\text{momentBudget}(C',1,\sigma)/a\) from the explicit tail `small γ (box n) x ≤ C'*(x/a)^σ` for all \(x>0\), \(a>0,C'\ge0,\sigma>1\). Weak convergence alone does not supply this assumption.

## The free disconnection step

Use \(e\) with \(\|e\|_1=1\). Write \(P_l=\sum_{|v|>l}G_\gamma(v)G_\gamma(v-e)\) and \(P_l^{\rm bad}\) for the same sum omitting the retained finite set \(V\). `PriceTail.MarkScale.extend` gives the finite bound. `PriceQ.localQ_price` and `apart_price` identify both finite quantities. In `PriceQ.MarkScale.qroughstep` the volume limit at fixed \(V,\gamma\) precedes \(\delta\downarrow0\). The exact conclusion is
\[
\begin{split}
 0\le q_W(\gamma,e)-q(\gamma)
 \le{}&P_l\bigl[q_d(\gamma,e)
    (\text{meanReciprocal}(\gamma,n)+2K\,\text{pathProfile}(n,m))
    +\text{priceError}\bigr]\\
 &+P_l^{\rm bad}
    +K(\text{pathProfile}(l,D)+\text{pathProfile}(D,W)).
\end{split}
\]
The assumptions are `MarkScale` as above, `PathScales` at \((n,m),(l,D),(D,W)\) with common \(K\ge0\), summable \(G_\gamma\), \(\varepsilon\ge0\), \(n\le m\), \(d\le s\le l\le D\le W\), \(R\le l\), and \(|v|>l+N\) whenever \(v\in V\) and \(|v|>l\). `QProductsAt` requires the four products above on the full graph simultaneously for all such marks in all sufficiently large volumes. The earlier terminal in each case uses the full-lattice \(1/\chi\). No lower bound on \(q\) was used.

## Audit and remaining dependencies

`lake build Ising4D.formal.PriceEstimate` and `lake build Ising4D.formal.PriceQ` passed, as did the intermediate module builds under Lean 4.19.0. After importing the nine modules from `PriceRestore` to `PriceEstimate`, then the six from `PriceInverse` to `PriceQ`, separate `lake env lean -j1` runs printed the types of 61 and 41 public theorems and the definitions of 21 and 11 additional declarations. All 134 transitive `#print axioms` outputs listed only `propext`, `Classical.choice` and `Quot.sound`. These checks do not establish the product or tail hypotheses. Match the profiles and price errors on retained marks, bound the omitted mass, and transfer the ordered side estimate through the actual weighted earlier-hole average before claiming `prop:narrow`.
