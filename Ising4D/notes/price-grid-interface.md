# From individual marks to a temperature step

## Proved finite and infinite comparisons

All names below lie in `IsingLattice.Charges` unless another namespace is given.
Use `β ∈ (0,βc)`, the full susceptibility in each weighted row, and the
ordinary spin bubble `infiniteBubble β`.

* `PriceGrid.three` in `formal/ThreeGrid.lean` is the current infinite-volume
  comparison. Its hypotheses include a `PriceGrid`, infrared and geometric
  estimates, three `MarkRegion` instances, three `UniformLower` estimates,
  and the displayed radius inequalities. Its target is the expectation of
  `freeApart β a b (retain 0 (box (W+r)) T)` under `palmLaw β 0`.
  This deletes **only** the lexicographically earlier vertices outside
  the indicated box. The poles for its three comparisons are
  `(a,0), (b,0), (a-b,0)`.
* Set `p = q · (infiniteBubble β − x)`, where q is a price parameter,
  unrelated to the nearest-neighbour survival denoted by q in the text.
  Write ε for `gridError`, δ for `lowerError`, A and Y for the ordinary
  supplemented laws at a and b, and O for the law at zero. Subtracting
  `1−3p` from the displayed expectation leaves an error at least
  `−3ε − (G β (a−b)+second A Y)/2` and at most
  `4ε+5δ+G β a+G β b+total A Y O+3 second A O+3 second Y O`.
  In `formal/LatticeLoss.lean`, `second A Y = E_A[P_Y(hit)^2]`, with P_Y
  evaluated on each sampled component. `total` adds all six ordered
  squares. The bound uses two separate ordered upper estimates and
  only the lower estimate on the matching total.
* `PriceGrid.upper_ordered` gives each ordered expectation ≤ p+ε and
  the inner omission ≤ ε. `interaction_of_ordered` and
  `MarkRegion.interaction_lower` applied after translation give the
  interval from `p−δ` to `p+ε+(G β (a−b)+second A Y)/2` for
  `freeInteraction β a b ∅`. The factor two in the ordered cost is
  cancelled by the half-space bubble in `OrderedUpper.half_price`.
* `pin_lower` in `formal/SignedMark.lean` moves a retained
  mark from two weighted rows to one deterministic pin per pair.
  The inner holes are exactly `beforeMark`. The cost per retained
  pole is `16β·(pinError+ε+pinDebt(a)+pinDebt(b))`. Both debts refer
  to the full finite box and vanish only after taking its limit.
  `PinIdentity.lean` proves `siteMass_pin` and `pinDeficit_eq`, so the
  remaining error is exactly the price deficit for extending the local
  disconnection and deleting the earlier remote sites. The target bound
  on that deficit has the form `ζ·poleWeight + γ·lossWeight`. Its proof
  is separate from both signed comparisons. `PinRemainder.lower` in
  `formal/PinDeficit.lean` proves the exact transfer to `UniformLower`
  under `PinProducts` and `PathScales`. It permits every α with
  `α ≥ 16β·(pinError+ε)+ζ` and retains the coefficient γ without
  changing the exterior cutoff r.

## Physical-temperature specialisation

Work in `Thermal.Physical`. Write R(k) for `Narrow.radius k t`,
T for `Thermal.T t` and B for `Thermal.B t`. Take `Window t s`, i.e.
`0 < s ≤ t` and `T(s) ≤ 1.5 T`, and `β = betaC−s`. The radii in this
table always use the earlier temperature distance t.

| Quantity | Value |
|---|---|
| detector d, earlier local holes r, shifted loss cutoff | R(395), R(385), R(400) |
| first mesh m, outer mesh cutoff M, exterior membership l | R(375), R(365), R(363) |
| retained pole threshold R, second separation P | R(360), R(351) |
| centres | any a,b with all three sup distances between R(350) and 2R(350) |
| L, D, W, J | 2R(350), R(340), R(330)−R(385), R(325) |
| far cutoff N, bin count n | `farRadius s`, `binCount s` |
| weak pin threshold ξ, cutoff C for bounded mixing tests | `Narrow.threshold s = (4/T(s))^8`, T⁶ |
| x, q | B, `w (betaC−s) d r` |

`RatePins.pin_products`, `RateGrid.rate_grid`, `RateDiscard.bad_cost`
and `RateDiscard.discard_cost` are in the namespace `Thermal.Physical`
with the file names given before each dot. They construct the actual
signed grids at this temperature, with `τ=1/T^10`, and bound both
discarded masses by `1/√B`. These constructions use no slope for B.
`RateRegion.lean` packages the common admissibility inequalities.

[RateResponse.lean](../formal/RateResponse.lean) proves
`Thermal.Physical.price_response`. For every fixed $K\ge0$ it gives
a finite nonnegative $C$, eventually in t for every s and every
separated a,b, under the following two hypotheses.

1. `windowPrice t s ≤ K / B t`.
2. For each $z\in\{a,b,a-b\}$, `WindowRemainder K t s z 0`.
   This uses `PinRemainderAt` in [PinRadius.lean](../formal/PinRadius.lean)
   with $\zeta=T^{-2}$ and $\delta=K/B^2$. The exterior four-term
   loss starts at R(400), inside the observed disconnection radius.
   The separation is reserved for the detector estimate.

Under these hypotheses the two conclusions are

$$
  |I_{ab}-p|\le C\,\mathrm{budget}(t,s),\qquad
  |\mathbb E_{P\sim\mu_0}J_{ab}^{W(P)^c}-(1-3p)|
       \le C\,\mathrm{budget}(t,s)
$$

where $p=w(\beta,d,r)(B(s)-B(t))$, $W(P)=P_{<0}\setminus\Lambda_{R(330)}$
and $\mathrm{budget}(t,s)=(B(s)/B(t)-1)^2+1/\sqrt{B(t)}$.
Here I and J use full star normalisation. The six ordinary square
bounds have been discharged via `SquarePrice.six_price`.
The coefficient three and the conversion of every preceding error
use no assumption on a limit for $B(t)/T(t)$. The two hypotheses
are discharged for these cutoffs in [PhysicalResponse.lean](../formal/PhysicalResponse.lean).

## Unconditional exports for this window

* `Thermal.Physical.actual_remainder` in [WindowRemainder.lean](../formal/WindowRemainder.lean)
  provides the second hypothesis at all pairs separated by at least R(350).
  The statement keeps the quantifiers over positive slack and eventual
  free volumes in `PinRemainderAt`. `actual_lower` then gives `WindowLower`.
* `Thermal.Physical.window_w395` in [WindowW.lean](../formal/WindowW.lean)
  provides the first hypothesis. Both estimates permit a common larger
  constant. The supporting mixed-pin proof and all displaced-leg costs
  are described in [the audit, section 18](audit-endpoint-rates.md).
* `Thermal.Physical.actual_response` now gives both estimates above
  for every separated pair with one constant and no price assumptions.
  `actual_triple_defect` cancels p to give
  $|1-\mathbb E J_{ab}^{W(P)^c}-3I_{ab}|\le C\,\mathrm{budget}(t,s)$.
  This comparison concerns the average over the earlier holes. No
  pointwise estimate in those holes is asserted.
