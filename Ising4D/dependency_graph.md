# Logical dependencies of the candidate argument

This graph records the direction of mathematical implication. An arrow into a node means the full stated hypotheses of the input are required there, including its range of scales. Numbers are identifiers within this file. File names in the first table after node 2 are relative to proofs/. TeX labels identify estimates independently of numbering in the PDF.

* **External** denotes an input from published work. The register in literature.md gives scope and checks.
* **Derived** denotes a proof in the manuscript, subject to the scrutiny in referee_report.md. No claim of independent verification is implicit.
* **Conditional** refers to a separate route for which the required hypotheses have not been obtained. It supplies no arrow into the proof.
* **Formal** marks selected mathematical steps checked by a proof assistant under explicit upstream hypotheses. These checks certify no statistical mechanics estimates beyond their statements.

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
| 6 | 1–4 | palm.tex proves thm:intersections, uniform integrability and lem:invlocal. A collision seen from one common site has a Gamma limit on the scale of the **actual visit sum**. This yields g ≤ C/B and a higher inverse moment for a local intersection count. |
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
