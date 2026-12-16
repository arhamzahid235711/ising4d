# The last scales for the two contact currents

## What is now discharged

Write \(T(t)=\log(1/t)\), \(H=T^{1/100}\),
\(R_a(t)=\lfloor\exp(T/2-aH)\rfloor\),
\(\eta=H/T\), \(B(t)=\sum_x G_{\beta_c-t}(x)^2\).
For every fixed \(0<a<b\), `IsingLattice.Narrow.narrow_w_at` gives a
\(K>0\) such that for all sufficiently small positive \(t\),
\[
 w_{\beta_c-t}(R_b,R_a)\le K/B(t),\qquad
 |w_{\beta_c-t}(R_b,R_a)-g(\beta_c-t)|\le K\eta/B(t).
\]
Here `Charges.w` averages the bond integral over the genuine full-space Palm
cluster, retaining earlier holes through radius \(R_a\) and testing local
disconnection at \(R_b\). Both terminals have the full-lattice weight
\(1/\chi\). The conclusion has no critical comparison, spatial amplitude or
limiting susceptibility asymptotic as a hypothesis.

This is a subcritical version of `proofs/narrow.tex`, `eq:wnarrow`,
at fixed offsets, sufficient to feed a subcritical mesh. The constants
may depend on both offsets. The result does not supply a simultaneous
constant over arbitrary varying narrow pairs or the finite critical pin
identity `eq:criticalw`. See `formal-narrow.md` for `eq:qnarrow`.
The wider-window result below concerns the annulus error at a different
temperature. Temperature replacement of the earlier observable and the
exterior factor still have to be used separately.

## Why the earlier disconnection remains

Let \(0<s\le t\), \(T(s)\le 3T(t)/2\), \(\gamma=\beta_c-s\).
`PriceWindowActual.physical_price` (the namespace is `IsingLattice.Narrow`)
gives `BandControl` for all sufficiently large finite volumes after \(t,s\)
are fixed. At fixed interpolation strength \(u\in[0,\gamma]\), each of
the side loss and the intersection loss, averaged against the same
full-space Palm law, costs at most
\[
 C\eta(t)\,\mathbb E[\mathrm{early}(\gamma,u,R_{b+60}(t),R_{b+50}(t))]
       +T(t)^{-3}.
\]
The roots can be any sites at graph distance at most one from zero.
The two ordered side losses are used separately. The summation domains
and terminal masks are as in `formal-windowprice.md`. In particular
the estimate requires an upper bound `bandMass b t s` on the spin square
sum in each marked band. The earlier term is the unnormalised local
disconnection with exactly the earlier holes in the smaller window.
The proof has no division by a survival probability.

For `eq:gest` in `proofs/flow.tex`, `gest_prices` supplies
`Gest.PricesAt` with \(a=385,b=395\), detection band \(R_{405}\) to
\(R_{300}\), retained exterior beyond \(R_{330}\), and earlier detection
and hole cutoffs \(R_{455},R_{445}\). These are the two averaged price
inputs. The finite cut, its factorisation, integration and exterior
matching are separate steps.

## Scale and error ledger

* `PriceScale` and `PriceFast` separate powers of \(T\) (`Poly`) from
  errors smaller than every inverse integer power (`Rapid`).
  Put \(m_i=R_i(\exp(-T(t)/8))\). The remote comparison uses the
  \(m_2,m_1\) gap, with inverse intersections observed through \(m_3\).
  In particular \(m_i^2/R_c(t)\le\exp(-T(t)/8)\) eventually for fixed
  positive offsets. This pays the cost of noise from the older holes
  after polynomial factors, including the weak-pin threshold.
* `PriceInputs.price_scales` checks the full order of the radii.
  The lower mark radius is \(R_{b+10}\), with \(R_{b+15}\) separating
  the Palm tests and \(R_{b+30},R_{b+40}\) for pin comparisons.
  The origin comparison uses \(R_{b+55},R_{b+52}\), so even the outer
  radius plus one lies within the earlier hole cutoff \(R_{b+50}\).
  This last inequality is essential to agreement of the two profiles.
* `PriceBubble` combines the sliding estimate from \(m_3\) to
  \(R_1(s)\) with a last-shell bound at \(s\). Thus the bubble up to
  \(m_3\) is a fixed fraction of \(B(s)\). `mark_reciprocal` uses the
  earlier Palm lower-tail estimate and `mark_gains` controls both
  inverse costs by \(U/B(s)\), including the two finite-volume
  tolerances of size \(1/B(s)\). The restricted band costs at most
  \(\mathrm{shellCost}(b+10)B(s)\eta(t)\). Their product leaves just
  \(\mathrm{rootFactor}^2\mathrm{shellCost}(b+10)U\eta(t)\) after the
  two root comparisons.
* `PriceScalar` and `PriceLedger` use the coarse bound \(B(s)\le T(t)^2\).
  The exterior, weak-pin and strip contributions to `skipCost` are
  bounded in total by \(3/T(t)^8\). Truncating the exterior test at
  \(T(t)^{12}\) and paying a Palm split error \(T(t)^{-24}\) leaves
  the absolute budgets `sideBudget` and `crossBudget` at most
  \(T(t)^{-3}\) each, after the fixed constants.

## Returning to the unrestricted charge

For \(s=t\) send both upper cutoffs beyond the finite graph.
`BandControl.full` uses the full shell bounds and route estimate with
intermediate radius \(R_{b+5}\). `FullStep` integrates the three earlier
terms and charges the three absolute errors and route error with factor
\(16\gamma\). The isolated diagonal has favourable sign here.
`NarrowWStep.charge_step` yields
\[
 w(R_b,R_a)-g\le K\eta\,w(R_{b+60},R_{b+50})+K\eta/B.
\]
The opposite direction `g_le_local` keeps the \(1/\chi^2\) diagonal,
using `Charges.g_le_w`, the gap estimate and \(\chi\ge 1/(8t)\).
`NarrowW` uses three successive instances of the first inequality,
the uniform bound on \(w\) and the Palm upper bound \(g\le 4/B\).
In this iteration the sharper \(B=O(T)\) from the clock bounds permits
\((K\eta)^2 B\le1\) eventually. This step does not use a lower bound
of order \(T\) on the bubble.

## Reproduction

With the pinned toolchain each of `PriceScale PriceFast PriceBubble
PriceScalar PriceLedger PriceInputs PriceWindowActual NarrowWStep NarrowW`
passed `lake env lean -j1` on the source draft and
`lake build Ising4D.formal.NAME` on installation, exit zero.
A separate run of `lake env lean -j1` on imports with `#check @` for
43 public theorems, `#print` for 14 definitions and structures and
`#print axioms` for all 57 returned exit zero. Each listed only
`propext`, `Classical.choice` and `Quot.sound`. The offset for the
outer origin comparison was adjusted during drafting to \(b+52\)
to fit inside the earlier cutoff. The dependency chain was rebuilt
with that choice before this audit. The axiom check certifies neither
the translation of a paper statement nor the physical interpretation
of a definition.
