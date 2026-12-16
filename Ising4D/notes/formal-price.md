# From marked current measures to a relative price

These are finite-graph results for `IsingCurrent.Price` except for the
explicit estimates in `IsingLattice`. The intended paper dependencies
are in `proofs/charges.tex`, `proofs/comparison.tex` and
`proofs/narrow.tex`. Standing assumptions on the finite model are a
finite vertex type, a finite indexed bond set, endpoint maps, nonnegative
strengths and nonnegative weights. No positivity of a source mass is
assumed. Missing vertices are isolated and both root and terminal are
tested in the row weights. There is no division by a depleted correlation.

## Definitions and first inequalities

Write `amount G J h a S` for the row at a after deleting S. Existing
deletions in the input graph J must be present in h as well. A terminal
rule can be arbitrary on the ambient lattice before applying the mask.
A homogeneous susceptibility denominator, for example, stays fixed.

* `PriceDeletion` defines `apart`, the disconnection mass after deleting a set,
  `cutRow`, the first exposure with K∩L deleted from the second row,
  and `between`, the mass of a second supplemented arm meeting K∩T
  under this precise deletion. `arm_avoid` compares atoms avoiding a
  new hole set after earlier deletion. `addcost` bounds loss on adding
  holes by both ordered `sideLoss` terms via exchange of the two
  exposed components. `extendcost` bounds the loss between nested
  cut rows by `between`. Neither bound asserts monotonicity of the
  disconnection itself under arbitrary deletions.
* `localJ` in `PriceSandwich` is the weighted mass of no path inside the radius-d
  ball in a pair of currents, one for each arm. A vertex function r
  defines radii. `localAmount` exposes a first supplemented arm with
  the local component deleted from the continuation row. For d≤s,
  `survfactor` bounds the latter expression at s from above by
  `localJ` at d. This is the one-sided adaptive identity and
  antitonicity of the remaining row. `sandwich_upper` has zero error.
  The reverse inequality `sandwich_lower` pays exactly the displayed
  `detourError` budget, a single-current failure multiplied by a row and
  a supplemented failure multiplied by the other row.
* `PriceExtend` proves the finite cutoff and full-graph versions of
  `eq:extendcost`, `localJ_antitone` in the radius and positivity and
  row bounds. `PriceRate` supplies the numerical estimate
  `IsingLattice.uniform_sandwich` under `SharpEnvelope θ A B c` and
  `InfraredMajorant θ I` with I nonnegative. For 0<l, p≤l≤d≤s,
  reduced strengths in [0,γ] with γ≤θ, both roots within p, arbitrary
  finite volume and translated centre, and full row bounds F,H on
  the prescribed neighbourhoods, the error is at most
  `F*H*K*(pathProfile l d + pathProfile d s)`. K is uniform in the
  listed data. The spin estimates still have to be supplied at the
  relevant temperatures.

## Marking and the true conditional law

Fix one mark v. The forbidden bond predicates I,O define where paths
are *not* allowed in the two local components. Consequently the tests
read the complements of I,O. All sums over components here are ordinary
finite sums. Current counts themselves range over all natural values.

* `PriceLaw` pushes the two generating currents forward to the triple
  `(K,S,H)` of whole, earlier local and displaced local components.
  The latter two are extracted separately from the uncoloured sum,
  before discarding the paths. `law_visit` switches a visit to v
  into sources av,vX preserving the complete sum, graph and masks.
  `earlier` is λ in `eq:Kapprox`. `remote` is the two-arm reference ν
  with total mass the product of its two rows, possibly below one.
* `PriceMark` proves the inverse count identity and the exact
  decompositions `between_eq_sum`, `sideLoss_eq_sum`. A reciprocal
  is assigned zero for an empty intersection and is only used with a
  valid mark. `PricePoint` gives raw bounds by the product of full
  visit legs for the first price, or one visit times a continuation row
  for the second. For retained marks, `pairAt_local` requires every edge
  incident to the complement of T forbidden in the displaced test.
  `sideAt_local` accepts a subset R of the marked set containing v.
  These are the deterministic geometric requirements for restricting
  the denominators. `payment_le` needs a continuation bound on **every**
  earlier S inside the specified box.
* `PriceJoint` states `First` and `Second` in the unnormalised units of
  `eq:Kapprox` and `eq:Lapprox`. The second law can depend on all of
  `(K,S,H)`. Its bound is required at each supported triple. If μ has
  mass ≤p, each second price is ≤q times its reference plus qδ, and
  the first error is pε, then `jointpriceI` pays p q (ε+δ).
  The test may couple all three local sets. `jointpriceII` similarly
  pays p (ε+δ) with the continuation row instead. `M(S)` stays inside
  the reference integral. The assumptions `M∈[0,1]` and ν a nonnegative
  subprobability are used to bound the resulting first test by one.
* `retained_pair` and `retained_side` in `PriceModel` apply these estimates at arbitrary positive or
  zero mark cost. The earlier average of M is ≤`localJ` on the earlier
  graph at d by `earlier_survives`. Thus the retained pair price is
  bounded by `p*q*(localJ*pairInverse ν + (ε+δ))` and the retained
  ordered price by `p*(localJ*singleInverse ν R + (ε+δ))`. The
  reciprocal integrals are still explicit. No inverse moment estimate
  is hidden in these results.

## Splitting the switched pair

`PriceRows` rewrites the integrals as repeated single-current observations
with full weights. `test_comm` uses absolute summability and `regroup`
in `PriceSplit` takes the two inner colours together and the two outer
colours together.

* `PriceSplit.first_of_split` takes `Front` on the av current and
  `Back` on the vX current. With t an upper bound on the latter row,
  the first test has size t and the second size one. The result is
  `First` at scale p t with error ε+δ. The reference rows are bounded
  by one. The exact product input to `Back` has a vacuum near zero.
* `PriceSecond.second_of_split` takes `ToMark` on bv and `FromMark`
  on vY, at each supported first triple. Both currents are on
  `eraseSites G (K∩L) J`, with the weight `terminalWeight k (K∩L) b`
  for vY. A missing root or mark gives zero by the visit mass identity.
  `ToMark` carries M(S) as a multiplier only on its main term.
  The output is `Second` with error ε+δ, with no operation of
  conditioning by division.
* `PriceExchange.exchange_test` proves `eq:remoteexchange` with TV cost
  at most twice the test bound times `remotePrice`. The two strengths
  need agree only off the bonds meeting the outer set. The observed
  outer support can be strictly smaller than the exchanged set.
  `back_of_exchange` needs `remotePrice≤t*η` and `FromMark` at error δ.
  It gives `Back` at error 2η+δ.
* `PriceRemote` supplies `GapScale.source_crossing` and
  `GapScale.source_weighted`. For m,M satisfying `GapScale β B C m M`
  and any two strengths in [0,β] agreeing on the closed belt m through
  M, the cost with inner radius m and outer threshold M is at most
  the v-row times `gapError B C m M` plus the v-arm hit of the M-box.
  A bad total missing that single-arm hit gives a neutral component
  counted with sources vx and vv. The repeated second label makes
  avoidance of a second source automatic, even if a vacuum component
  touches v. When |v|≥4M and the continuation cap on the 2M-box is F,
  the last cost is at most
  `windowFactor B * (144*C*F) * M² * crossingLog M / (1+|v|)²`.
  This is an absolute upper bound valid for general nonnegative
  weights. To obtain a relative error choose a cap appropriate to the
  terminal and compare to the **full** v-row.

## Verification record

From the pinned root, `lake build Ising4D.formal.<module>` exited 0 for
all fourteen files named above. A temporary module importing all
fourteen ran `#check @` on the 101 public theorems and `#print` on
35 definitions and abbreviations, then `#print axioms` on all 136
declarations. `lake env lean -j1` exited 0. Three declarations used no
axioms, one used only `propext, Quot.sound`, and the other 132 used
only `propext, Classical.choice, Quot.sound`. This records kernel
dependencies separately from the analytical inputs above.
