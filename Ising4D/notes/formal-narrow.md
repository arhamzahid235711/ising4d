# The narrow disconnection estimate on the free lattice

This continues [the weighted-mark ledger](formal-markprice.md). The conclusion in [NarrowQ.lean](../formal/NarrowQ.lean) is a model-specific, unconditional version of `eq:qnarrow`. It does not prove the contact-price assertion `eq:wnarrow` or the main theorem.

## Statement and point of the argument

Write \(T=\log(1/t)\), \(H=T^{1/100}\), \(\beta=\beta_c-t\),
\(R_a=\lfloor\exp(T/2-aH)\rfloor\), and let \(q_{\beta,W}(e)\) be the mass of disconnection for paths confined to the box of integer radius \(W\). Both terminal labels are summed with weight \(1/\chi(\beta)\). The source pairs are \(0,x\) and \(e,y\). The decreasing limit equals the full disconnection \(q(\beta)\) by `qInfinity_eq`. All sufficiently small \(t>0\) are included.

`IsingLattice.Narrow.narrow_q` proves that for each \(a>0\) there is \(K>0\) such that, simultaneously for every integer \(W\ge R_a\) and every signed unit step \(e\),
\[
  q(\beta)\le q_{\beta,W}(e)
      \le (1+K T^{-99/100})q(\beta).
\]
For the manuscript choice \(T/2\le j+C_0j^{1/100}\) and \(T/2\ge j\), one may take \(a=C_0+4\) and \(W=\lfloor\exp(j-4j^{1/100})\rfloor\), since \(j^{1/100}\le H\). `narrow_cut` gives the variant with \(1+\varepsilon/2\) for any \(\varepsilon\ge K'T^{-99/100}\). This is one of the comparison conditions for `CutData` and `RatioCuts`.

The factor on the right is relative. The inverse-intersection estimate alone bounds an absolute probability of a lost connection. Keeping the earlier disconnection in front of that price lets three applications make the last absolute contribution small even compared with \(q\).

## What is discharged in the current model

* [PriceShell.lean](../formal/PriceShell.lean) uses `Charges.sum_pole` for both shifts to bound the total marked mass beyond \(l\) by \(B-B_p\) when \(1+p\le l\). For each mark \(v\) in `priceSet`, \(l+N<|v|\), both \(|v|\) and \(|v-e|\) are at most \(A\), and \(G_\beta(z)(1+|z|)^2\ge\xi\) on both legs \(z=v,v-e\). For \(A\le 2^i\), \(p>0\), \(N\le l\), the omitted mass costs at most
\[
  1000 Nl^3 (I/p^2)^2+ 2I\chi/A^2
       +\xi(81+625i+B).
\]
Here \(I\) is the pointwise infrared constant and \(B=\sum G_\beta^2\). The first term comes from the actual width of the forbidden strip. The others charge each of the two legs separately, before using any reciprocal.
* [PricePin.lean](../formal/PricePin.lean) specialises `Grid.admissible_gap` at a pin \(y\), normalised by \(G_\beta(y-o)\) with centre \(o\). The exterior root is \(o\), even when the first root is displaced. The inner profile can be reduced anywhere inside the cut and the inner mask can remove arbitrary labels except the two named endpoints. A product estimate holds for each nonnegative bounded test of the two observed sets of counts. No joint law has been obtained by multiplying two marginal claims.
* [PriceMask.lean](../formal/PriceMask.lean) uses the bound on an erased inner graph, allowing two steps for the change of centre and incident edges. [PriceFamily.lean](../formal/PriceFamily.lean) applies the same theorem centred at the far mark with the pin in reverse. `PinFamily.q_products` gives every field of `QProductsAt`, including the conditional second comparison uniformly over all earlier subsets. Both powers of \(G\) multiplying the price are the actual shifted two-point functions. The thresholds for the required volumes can depend on the fixed finite retained set.
* [PriceStep.lean](../formal/PriceStep.lean) supplies `reciprocal_near` with a single \(U\ge0\) and mean reciprocal at most \(U/B_n\) for every integer \(n\) and every sufficiently small \(t\). It uses `PalmEstimate.lower_tail` at exponent \(3/2\), proved for the actual Palm pair. No sharp equivalence of the visit and spin bubbles or Gamma limit is a premise. `MarkScale.qstep` packages the two numerical obligations
\[
 (B-B_p)\,U/B_n\le\theta,\qquad
 B(2K_{\rm path}\,\text{pathProfile}(n,m)+\text{priceError})
       +\text{priceDiscard}+\text{routeError}\le\theta/B.
\]
They give \(q_{\beta,W}(e)-q(\beta)\le\theta q_{\beta,d}(e)+\theta/B\). The second budget bounds every exceptional term without any factor of \(q_{\beta,d}\).

## The numerical choices

Each entry in the table denotes \(R_{a+\text{offset}}\). Thus larger offsets mean smaller radii. These choices exploit the homogeneous graph for disconnection. A mark near an earlier random hole would need a separate omission bound.

| Offset | Purpose |
|---:|---|
| 0 | target window \(W\) |
| 1, 2 | intermediate radius \(D\), first possible priced mark \(l\) |
| 3 | bubble cutoff \(p\) for both legs |
| 5, 7 | common outer and inner comparison cuts \(P,r\) for the pins |
| 6, 9 | restoration radius \(M\) and earlier observation \(s\) |
| 10, 14 | clearance \(N\) and local mark observation \(m\) |
| 15 | inner reciprocal count \(n\) |
| 20 | earlier disconnection \(d\) |

[NarrowScale.lean](../formal/NarrowScale.lean) controls rounding and the logarithmic gaps. [NarrowBubble.lean](../formal/NarrowBubble.lean) applies `Sliding.slide` up to \(A=\lfloor t^{-1/2}T^2\rfloor\), then the coarse susceptibility and infrared tail beyond \(A\). This gives \(B-B_{R_a}\le (\text{farCost}+4\,\text{relativeCost}(a+2)) BH/T\) and \(B\le 2 B_{R_a}\) for fixed \(a>0\). There is no use of the spatial limit.

[NarrowDecay.lean](../formal/NarrowDecay.lean) and [NarrowCosts.lean](../formal/NarrowCosts.lean) show that the route costs, joint gap cost, partition defects and remote exchange cost are bounded by every inverse integer power of \(T\). The threshold \(\xi=4^8/T^8\) suffices for the pins since \(\log(2+P)\ge T/4\). [NarrowDiscard.lean](../formal/NarrowDiscard.lean) takes \(i=\lceil T/\log 2\rceil\). The strip contribution is rapidly small since \(4(a+3)<(a+10)+3(a+2)\). The remaining omitted mass is \(O(T^{-3})\). Together the absolute terms cost at most \((H/T)/B\) for sufficiently small \(t\).

[NarrowStep.lean](../formal/NarrowStep.lean) now yields the step with \(\theta=C_a H/T\). [PriceNarrow.lean](../formal/PriceNarrow.lean) proves `QStep.chain`. Take the maximum constant for the three offsets \(a,a+20,a+40\). For small \(t\), \(\theta\le1\), \(\theta^2 B\le1\) and \(1\le16Bq\). Using \(q_{\beta,W}\le1\) at offset \(a+60\) gives \(q_{\beta,R_{a+20}}\le50q\) after two steps. The third gives \(q_{\beta,R_a}\le(1+66\theta)q\). Antitonicity handles every larger window.

## Two temperatures

[NarrowShift.lean](../formal/NarrowShift.lean) applies `Temperature.q_matching` to the two radii separately. For every fixed \(a,b>0\), uniformly in \(0<s\le t\) and \(R_a(t)\le d\le D\le R_b(t)\), `Narrow.q_short` gives
\[
 0\le q_{\beta_c-s,d}(e)-q_{\beta_c-s,D}(e)
       \le K T(t)^{-99/100}q(\beta_c-t).
\]
Both radii and the reference mass on the right are measured at the warmer temperature. `q_absorb` uses \(T^{-3}\le(H/T)q(\beta_c-t)\), a consequence of the coarse bubble and susceptibility bounds. `q_upper_shift` additionally gives \(q(\beta_c-s)\le(1+KT^{-99/100})q(\beta_c-t)\). No monotonicity in temperature is assumed.


## Build evidence and open interfaces

Each of the 14 modules above passed its direct `lake env lean -j1` test and the pinned Lake build of `Ising4D.formal.<Module>`. Separate Lean runs over the six price modules from `PriceShell` to `PriceNarrow`, the seven modules from `NarrowScale` through `NarrowQ` and `NarrowShift` printed the types of \(25+58+4\) public theorems and \(9+11\) other declarations. All 107 transitive `#print axioms` outputs listed only `propext`, `Classical.choice` and `Quot.sound`.

The remaining contact estimate in `PriceNarrow.WStep.chain` is conditional. It assumes the three lower comparisons
\(w_j-g\le\theta w_{j'}+\theta/B\) and one upper comparison \(g-w_j\le\theta/B\), with \(g\le4/B\) and the same scalar smallness. The upper comparison has a pointwise route via `Charges.g_le_w`. For the lower comparison the next obligations are averaging the finite marked row over the true generating pair, and controlling its product with the earlier price before passing to the bond integral. The wider two-temperature comparison `eq:gest` also needs an upper cutoff in the marked annulus. These issues do not enter the proof of `narrow_q`.
