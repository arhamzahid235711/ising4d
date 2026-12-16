# Proof dependencies and separation of claims

This map records proposed implications. No verification of an upstream estimate is implied by the display of an arrow. See the [frozen graph](../Ising4D/dependency_graph.md) for the earlier node nomenclature. Below the diagram we retain its full node tables and cycle warnings with a separate update for J–M. [All explicit references](LABELS.md) provide a second way to trace the source. Citation graphs alone miss uses of previous arguments by analogy.

See the [continuation ledger](CORE_AUDIT.md) for proof details and scope changes. The exact finite `eq:partdefect` reduces the partition ratio to a neutral crossing. `eq:togglebad` supplies the joint test in `eq:insjoint`. The four contributions to `eq:inserror` use `lem:hitexit` and `lem:neutral` after the switch. The separate cap uses `eq:chaincount` for growing orders. `lem:threevisit` suffices for the two-increment moment in `prop:laplace`. `eq:adaptivesandwich` supplies the upper part of `lem:sandwich` and `eq:survfactor` without a crossing estimate. The lower part of the sandwich still needs detours. `eq:visitlower` uses only elementary visit identities, the four-colour count and subcritical free limits. Both sides of `eq:fourarm` now have fixed-total proofs. It has no dependence on the Gamma law or on endpoint or spatial estimates.

The formal derivative route starts from the finite spin law and a compact summable interval. The parity covariance estimate gives uniform continuity of the fixed-label limit. Dominated convergence of the joint volume and temperature derivative, followed by the absolute double sum over endpoints, gives $F'=8q$ for the direction average. The first-exit proof of `eq:ag-bound` requires only fixed-temperature summability. The [threshold proof](../Ising4D/notes/sharpness.md) uses plus pinning, a contour witness, a free finite-set contraction and a ghost-component derivative. This supplies the summable interval, its critical endpoint and $F(0+)=0$. The window construction and lattice symmetry identify the derivative with any fixed direction. Neither route takes the main asymptotic as input. See [the paper mapping](PAPER_TO_LEAN.md#free-limit-differentiation-and-first-exit).

In the [current formal crossing chain](PAPER_TO_LEAN.md#from-the-spin-inputs-to-an-unnormalised-insertion) the critical pointwise infrared bound and the lattice Aizenman–Graham estimate imply a coarse upper bound and a uniform spin difference. The two MMS inequalities and DP (1.13) then suffice for the soft subcritical envelope by the finite exit criterion. Thus neither the logarithmic susceptibility law nor its desired exponent enters the crossing input. The law of the intersection count requires the additional local product comparisons and visit-weight meshes. The moment-based spatial estimate requires both ordered mark tests, one for a clipped square and the other for its complement, and a separate bound on the price minus the marked mass.

The current [real-space route](../Ising4D/notes/sliding-rp.tex) derives the critical majorant from integer spin reflection positivity, coordinate comparison and subcritical summability by taking finite-radius limits. It has no Fourier input. In §4, the labelled switch gives `eq:labelledfield`, then `eq:cjn` and `eq:cjnH`. The one-bond secant advances coefficient positivity and monotonicity, which give `eq:splitphi` and `eq:weightedchain`. These complete the current moment step of `joint_annulus`. Independently, the physical pivot bound and $g\le\mathbb E(1/X)$ are proved at fixed subcritical temperature. In the [conditional spatial route](../Ising4D/formal/PowerBubble.lean), `PowerCuts` controls both $D$ and $B/T$ through a cubic integral. Neither pointwise asymptotic inversion nor the later correction to the visit profile is a premise of this route.

## Minimal interfaces for this route

At the last integration step the original model needs only $F(0+)=0$, the justified exact derivative $F'=8q$, the asymptotic $B/T\to b_*\in(0,\infty)$ and $qB^{1/3}\to Q\in(0,\infty)$. These last two are conclusions to be proved. Substituting the target derivative as an assumption would merely restate the hard part.

For the current candidate the following are the essential **new estimates to check**, grouped by mathematical use. This is a sufficient set for the route, with no claim of formal logical minimality across all possible proofs.

1. Two-sided, unnormalised annular transmission with the geometry and uniformity of `thm:gap`, including `lem:neutral` and `lem:partgap`. Together with `lem:tempTV` it must compare the same finite tests across temperatures. The faster Appendix A rate is unnecessary.
2. An upper bound $g\lesssim1/B$ and the local higher inverse moment `lem:invlocal`. The current proof uses a one-mark Laplace recursion and a separate inverse-tail argument. The [second-moment alternative](../Ising4D/notes/minimal-inverse.tex) needs just fixed-fraction log gaps for a smaller inverse power. The downstream identification $\bar B/B\to1$ is unnecessary.
3. The local disconnection and ordered response estimates through `prop:price` and `prop:narrow`, including retention of earlier survival. They must give the common critical coefficient and relative thermal comparison before spatial matching.
4. The second-order endpoint variation, uniform moment comparison and inversion giving $D_*>0$, `eq:Gcrit` and `eq:asB`. The candidate uses these to control actual increments and the temperature scale.
5. The equal first-order outer and earlier-site losses, higher-order joint error and two finite scale changes (`eq:thermalstep` and `eq:quarticstep`). A wrong coefficient here changes the exponent.
6. An exclusion of the zero marginal branch, supplied either by the visit bound `eq:visitlower` or by `prop:pivlower` and the thermal recurrence, and the model-specific transfer to summable discrete errors and back to all temperatures. The algebraic product limit alone cannot supply those errors.

```mermaid
flowchart TD
  A[Physical spin inputs] --> B[Coarse spin and current bounds]
  B --> C[Crossings, partition ratios and gap mixing]
  B --> P[Four-colour visit bound or pivotal argument]
  C --> I[Palm intersections and inverse moments]
  C --> T[Temperature comparison and local arms]
  I --> K[Ordered contacts and cutoff prices]
  T --> K
  K --> W[Narrow matching]
  W --> E[Endpoint variation and moments]
  E --> S[Spatial amplitude and bubble]
  S --> R[Ordered losses and scale changes]
  K --> R
  W --> R
  R --> L[Discrete flow and interpolation]
  P --> L
  L --> Z[Leading susceptibility]
  S --> Z
  B --> Z
  C --> F[Faster transmission]
  Z --> M[Mass and auxiliary developments]
  Z --> H[Field identities and estimates]
  F --> J[Several contacts and extra visit]
  M --> J
  L --> J
  J --> D[Two summed deletions]
  B --> X[Finite mixed derivative]
  X --> D
  J --> Y[Conditional cancellation]
  D --> U[Differential equations and finer rate]
  Y --> U
  H --> U
  Z --> U
```

## Detailed node ledger from the manuscript workspace

In the following preserved node ledger, “proves” describes the content of the candidate manuscript. The status register governs certification. The separate updated graph of higher-order dependencies follows the ledger.

## Core proof

| Node | Inputs | Source and output |
|---|---|---|
| 0 | External | Griffiths inequalities, subcritical sharpness and the free state, reflection inequalities, infrared and Duminil-Copin–Panis bounds inside and beyond the sharp length. There is no logarithmic equivalent here. |
| 1 | 0 | known_results.tex derives the gradient, sliding bubble bound eq:slide, interior lower bound and lem:hardy. The latter gives divergence at least as fast as log log of the radius. |
| 2a | 0, 1 | lemmas.tex derives labelled switching, two visits, deletion representation eq:exchangeI, the derivative F′ = 8q and the depleted three-current estimate prop:ag. Outputs include χ ≤ CT/t, q ≥ c/B, the coarse length window, and temperature continuity eq:temperatureG. |
| 2b | 0, 2a | lemmas.tex derives the component deletion identity lem:clock, eq:hole, coefficient inequalities eq:cjnH, connected chain count eq:manyvisit and single-current exploration lem:peel. Deletion and coefficient comparisons are also used on graphs with reduced couplings. |
| 3 | 1, 2 | crossings.tex proves lem:hitexit, lem:neutral and cor:detnear. These bound paths that leave and return, or reach across an annulus on components carrying no specified sources. |
| 4 | 1–3 | mixing.tex proves thm:nearmix and thm:gap. The first separates one arm's inner and outer data and moves its remote terminal or its root. The second retains these estimates in unnormalised form with arbitrary reductions on both sides, using the partition function comparison lem:partgap. This follows from a component exchange on two graphs sharing the intervening annulus. |
| 4b | 1–4 | supplements/transmission.tex proves thm:fastmix using one visit with a truncated reciprocal, bilinear comparison on the two half intervals, and a dyadic recursion. This improvement is not needed in the susceptibility argument. |
| 5a | 2a, 4 | avoidance.tex constructs local critical arm limits and q° at finite radii. No control of the tail of q° is assumed. |
| 5b | 2a | avoidance.tex proves prop:pivlower. Counting oriented support bridges followed by Cauchy–Schwarz over translations gives 4Bg ≥ (8βq)⁴. |
| 6 | 1–4 | palm.tex and laplace.tex use the three-site path bound and full joint TV to derive a Gamma limit on the **actual visit sum**. inverse.tex separately iterates lower-tail bounds and transfers them to local counts. This gives $g\le C/B$ and `lem:invlocal`. Only the arbitrary positive moments in moments.tex require the corresponding higher-order chains at this stage. |
| 7 | 1–4 | gap.tex supplies temperature comparison lem:tempTV, local tests and bounds for two balls. |
| 8 | 2–4, 6, 7 | charges.tex defines a positive ordered site contribution eq:chargeexact. Its estimates include the remote test eq:testremote, inverse bound eq:invpower, and local disconnection sandwich lem:sandwich. |
| 9 | 1–4, 6–8 | comparison.tex proves prop:price. Bounds preserve the cost of an earlier, smaller disconnection. The interaction w at the earlier scale is still an unknown bounded quantity. |
| 10 | 1–9 except 5b | narrow.tex matches w and q with critical local tests in eq:criticalw. At a temperature whose upper scales occupy O(H) logarithmic shells, prop:narrow gives w ≤ C/B and *relative* accuracy O(H/T) for q. |
| 11 | 1–4, 6–10 | endpoint.tex proves lem:endpoint and lem:detect, then eq:TVwave for the endpoint difference. Normalised moments are bounded before variation is used with unbounded tests. Their second-order evolution gives a strictly positive finite limit D* in eq:Dlimit. |
| 12 | 1, 2a, 11 | spatial.tex proves thm:spinlimit. It determines the critical two-point amplitude and B ∼ b* T with power errors. The independent variable in the Fourier estimate is χ, whose logarithmic exponent is still unknown. |
| 13 | 2–4, 6–12 | rates.tex evaluates a connection of the two outgoing arms, two ordered arm losses and their simultaneous errors. The first-order costs coincide by eq:Prate and eq:meanhalf. Their sum gives eq:threeprice. |
| 14 | 2–4, 6–13 | flow.tex derives eq:thermalstep and eq:quarticstep with respective linear costs p and 3p. These are estimates between a local critical test and actual subcritical observables. |
| 15 | 2a, 5b, 10, 12, 14 | flow.tex uses two temperatures per step to derive eq:udisc and eq:vdisc. The drift excludes all limits except zero and 1/3, node 5b excludes zero. Summable log increments yield Q in (0,∞), with rates and interpolation. |
| 16 | 2a, 11, 12, 15 | thermal.tex proves thm:main. It integrates F′ using F(0+) = 0. This is the first conclusion of an explicit susceptibility equivalent in t. Coordinate symmetry gives the specified second-moment length. |

## Potential cycles and how to test for them

1. **Mixing and disconnection.** Node 4 uses the deterministic-graph chain count and a capped product. Its marker estimate needs a lower bound on the *one-arm* propagator on some intermediate annuli. This comes from nodes 1–2. It uses neither an inverse intersection count nor a small disconnection probability.
2. **Which bubble?** Node 6 uses one quarter of the square sum of the visit function m. The pointwise bounds G ≤ m ≤ 2G hold before the flows. Equivalence of the visit sum and B is a consequence in a supplement. No factor needed in node 13 comes from substituting the ordinary bubble into a Gamma normalisation.
3. **Absolute versus relative errors.** In node 9 the survival factor is bounded by a test shifted back by 70H. A finite number of substitutions at the same temperature and the coarse upper and lower bounds from nodes 6 and 2a suffice in node 10. There is no division by w. The recursion for the quartic quantity has an additive error.
4. **Positivity of the field strength.** The comparison used in node 11 needs the upper bound on the mass of an encounter *and* an estimate for the deficit of the mass. Only their combination gives the second-order error. The early bound B ≤ CT suffices. The estimate B ≥ cT comes later, through the resulting spatial amplitude.
5. **One-sided estimates.** The two separate upper estimates for the earlier and later parts of a cluster in node 13 are used with a calculation of the total. Symmetry of the lexicographically ordered integrand is not an input. Joint losses require the higher inverse moment from node 6.
6. **Positive limiting amplitude.** The bound below on q alone allows vanishing of the candidate amplitude. The convergent log series in node 15 needs the drift estimate and the exclusion of a zero limit. No derivative is inferred by differentiating an asymptotic equivalent.

## Downstream results

These use the indicated portions of the core and feed no conclusion back into it. File names other than mass.tex and energy.tex are relative to supplements/.

| Branch | Inputs | Output |
|---|---|---|
| M | 1–4, 6–12, 15–16 | proofs/mass.tex, thm:mass. The exponential length requires uniform control of oppositely tilted arms and a separate divergence criterion. The two-point crossover also uses the spatial inversion argument. |
| E | 1–10, 12, 15 | proofs/energy.tex, thm:energy. Two disconnection tests, one at either end of two fixed arms, give the connected energy amplitude. Tail summation gives the specific heat. |
| R | 0 with separate reflection and length proof, then 1–16, M, E with the stated modifications | range.tex, thm:extension. Only the specified family and the indicated conclusions are covered. |
| H1 | 1–16 | field.tex and field_transfer.tex. Field deletion transform, ordered pressure estimate, concentration, two-terminal transform and resolvent. Covers bounded scaled nonnegative fields. |
| H2 | H1, 2, 4, 5a, 15 | field_boundary.tex, thm:field. The ghost bond estimate extends the homogeneous equation of state up to the critical point. |
| H3 | H1, H2, 12 | field_covariance.tex, thm:fieldcov. The real-field covariance requires a further chord estimate near the boundary. |
| H4 | H1, M, 12 | pde.tex, thm:pde and cor:moderate. The pressure for nonnegative profiles gives a one-observable deviation law by spin reversal and exponential tilting. |
| Q1 | 1–16, M | quartic.tex, thm:four. Four separated sites use terminal estimates with fixed legs. |
| P | 1–16, M, Q1 | palm_normalisation.tex, thm:visitcorrection, cor:palmB. Mean-square approximation of a neutral-component response, the relative ζ(3)/(3 log² d) visit correction, and the finite difference of the two bubbles. The discrete fractional integration bound proved there is elementary and independent of this theorem. |
| Q2 | 1, 2, M, Q1, fractional integration as in P | blocks.tex, thm:blocks and cor:continuumfour. Quantitative analytic source estimates and a smeared fourth-cumulant limit. |
| Q3 | Q2, H2, reflection positivity and subcritical estimates | lattice.tex, thm:lattice. A lattice local limit needs extra characteristic-function bounds at intermediate and high frequencies. |

## Isolated formal checks and separate routes

* The file formal/Transfer.lean checks the bilinear error estimate of node 4b for finite test partitions, and a dyadic induction with the polynomial cost of the reciprocal. The four tested mass comparisons and the choice of the initial scale are external to the formal lemmas.
* The file formal/Switch.lean covers a labelled change of colours with protected edge tests. Existence of the required toggle in any particular random configuration must be proved geometrically.
* The file formal/Residual.lean proves the capped product identity, endpoint variation and residual contraction assuming the one-visit estimates in node 4.
* The file formal/Overlap.lean proves the infinite translation identities and the second-moment implication in node 5b. Inputs are the size lower bound, the hit mass upper bound and the two-visit bound. The calculation uses nonnegative extended real sums on an arbitrary commutative group.
* The file formal/Flow.lean concerns the convergence part of node 15. The two recurrence estimates, the external lower inequality and summability assumptions must be supplied before it applies.
* The scripts under checks/ test finite examples and bookkeeping. None of the arrows require a computed inequality.
* **Conditional alternative**. A polymer renormalisation group proof via the weakly coupled continuous-spin theory would require entry in its specific norms, locality, control of the critical parameter and differentiated observable matching. No such implication from the block or finite-dimensional estimates is used. The recurrence in node 15 acts on current observables of the actual spin law.

## Later work absent from the earlier ledger

The latest `lem:partgap` has a geometric proof via `lem:neutral` and component exchange. The inspiration appeared during the mixed-derivative investigation. The lemma belongs to the leading proof and must stand without any conclusion of J–M. The earlier temperatures argument using a derivative on the exterior has been replaced. The new proof of `lem:tempTV` requires the unnormalised comparison and finite-box Hellinger control. Recheck old audit notes accordingly.

| Node | Inputs needed in addition to standing hypotheses | Output and source |
|---|---|---|
| J0 | Earlier spatial, mass and leading estimates, node 4b, earlier local and hole controls | Separation, `eq:pointtail`, local laws and majorants in `higher/contacts.tex`. |
| J1 | J0, single and double visits, supported switches, local inverse moments and reduction bounds | `eq:extravisit` in `higher/extra.tex`. Check the argument independently of the product proposition it supports. |
| J2 | J0–J1, endpoint projections, ordered contact costs and mixing | `prop:product` in `higher/contacts.tex` with proof in `higher/contact_proof.tex`. |
| K0 | Finite switches, exposure, normalisation, fixed bond differentiation | `lem:mixbond` in `higher/mixed.tex`. The finite identity can be examined without the leading result. Infinite sums require separate domination. |
| K1 | J0–J2, K0, lexical telescoping, geometric sums and absolute signed-term bounds | `eq:mixstar` and `eq:mixpair`, with unnormalised mass of total $q$. |
| L | Earlier localisation and charge concentration, fast transmission, J estimates, endpoint reversal | `prop:cancel`, `eq:sizeunder` and `eq:costunder` in `higher/survival.tex`. The centring input is unconditional before multiplying by survival. |
| M1 | Small-field identities from Appendix C, K0–K1, L and the physical temperature derivative | `eq:gfieldder`, `eq:derqexact`, `eq:prederg`, `eq:prederq` in `higher/derivative.tex`. The coefficient still contains $T_3/\chi$. |
| M2 | Sharpened weighted endpoint control, earlier spatial matching and moments | `eq:dotbubble`, `eq:finespace` and `eq:T3`. Check the order of the refinements and the claimed errors independently of the desired improved rate. |
| M3 | M1–M2 plus the leading constants and asymptotics | `thm:dotflow` and the proposed relative susceptibility error. These must never enter nodes 0–16. |

A proof of a deleted-system response is not automatically transferable to the full law conditioned on disconnection. A field identity used in M1 may depend on the leading result. No part of the zero-field integration in node 16 may invoke M1. The finite-range branch must verify its own reflection and length inputs. A proof for a different interaction cannot substitute for them. The archived transport, inverse-covariance and polymer approaches have no outgoing edge to the current leading argument.

## Subcritical route added on 16 December

In the core chain, replace the earlier dependence on DP (1.13) as follows.

1. The finite folded switch and exposure imply `eq:foldexit`. Minimise inside $\Lambda_N$ for each separate face, pass only spin products to the limit and intersect the finite minimisers. The real-space infrared and axial unit bounds give `eq:faces`, `eq:dpden` and hence `eq:dp`. This proves the uniform lower bubble bound and the sharp-scale envelope. The [proof](../Ising4D/proofs/fold.tex) and [Lean endpoint](../Ising4D/formal/DPHardy.lean) include the equality case of the sharp length.
2. The two grid series use the soft envelope, infrared estimate and factorial chain bound to give [the joint estimate](../Ising4D/formal/GridTransmission.lean) in sufficiently large free volumes. This covers all three terminal classes in full-lattice weights. The equal-graph restriction, the detector bounds and the annular mesh imply [`eq:gamma`](../Ising4D/formal/PalmGamma.lean), including uniform integrability via a separate tail bound. No use of $\bar B\sim B$, an asymptotic for $D$, or the susceptibility equivalent occurs here. The arbitrary-profile free [temperature estimate](../Ising4D/formal/TemperatureTV.lean) is parallel to this path.
3. [The two conditional inputs](PAPER_TO_LEAN.md#two-comparison-hypotheses-for-the-main-result) are `RatioCuts` and `Physical.Comparisons`. The former implies positive $D$ and $B/T$ limits with errors via a cubic integral. The latter and the positive slope give the actual subcritical mesh with samples $B=i^4$, both scalar recurrences and summable logarithmic errors. Here the physical pivotal inequality is exact with no transfer. The mesh gives both amplitude and rate at every small temperature. Combining the two paths with the derivative, integration and inversion proves the three quantitative thermal conclusions **conditionally**. Neither the critical infinite-current disconnection equivalent nor pointwise Fourier inversion is needed by this implication.

## Dependencies for the subcritical displacement

The [displaced-root proof](../Ising4D/proofs/displaced.tex) needs the sharp-scale upper spin bounds, sliding, the free temperature comparison, the joint gap for the two reversed pins, the local reciprocal before any sharp visit equivalent, and a one-point Palm visit bound. None requires the slope $B/T$. The thermal route then uses `Narrow.narrow_q`, `Gest.q_exterior` and `Physical.q_free`. For the quartic route use the integrated `Gest.PricesAt` comparison and the preceding price bound before `Physical.g_free_of_exterior`. The still conditional `Physical.price_response` compares the free interaction and retained mass to the same loss. Its simultaneous losses now follow from `six_price`. Both this and the endpoint comparison require the [signed pin condition](PAPER_TO_LEAN.md#displaced-roots-marked-costs-and-actual-windows). The route through those two estimates does not require the critical Fourier pointwise limit or the sharper supplementary transmission.

## From the marked charges to the main theorem

For this proof use the [actual subcritical window](PAPER_TO_LEAN.md#end-to-end-derivation). Arrows here refer to the proved Lean versions in that ledger.

1. `uniform_price` with the physical scales gives `physical_price`. Its unrestricted use and three iterations prove `narrow_w_at`, via $B=O(T)$ only. `window_w_both` transports this to colder temperatures. Its restricted use gives `gest_prices` at every incident strength. Together with the earlier upper bound these give `g_precise`, hence `outer_price`.
2. The earlier bound at $430,425$, the mixed pin law and the two shifted losses give `actual_remainder`, hence `signed_price`. It uses the local inverse estimate and the actual previously sampled holes. Neither the final bubble slope nor the thermal recurrence is an input.
3. At $s=t$, `signed_price` and `warm_price` give `physical_cuts`. The complementary clipped tests give the spatial moment, the uniform Fourier matching and the cubic integral. This proves $B/T\to1/(4\pi^2D^2)>0$ with a power error independent of `physical_comparisons`.
4. On the two-temperature interval, `price_response` uses the three signed estimates with the six square bounds. Combine it with `q_free`, `g_free_of_exterior` and the earlier upper bounds. This gives `physical_comparisons` and consumes no limiting slope.
5. Combine 3 and 4 to choose the mesh, rule out the zero branch using the actual pivotal comparison, interpolate and integrate. [Main](../Ising4D/formal/Main.lean) applies the three proved estimates in [PriceMain](../Ising4D/formal/PriceMain.lean). No extension or pointwise critical equivalent enters this import chain.
