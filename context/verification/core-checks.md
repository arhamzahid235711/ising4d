# Reproduction of the core finite checks

Run at the root on a case-sensitive checkout with Python 3.12.14. The following programs were inspected and run with assertions enabled on 16 December 2026, exit status 0 for each. None uses Monte Carlo, third-party packages or a numerical convergence criterion.

```sh
python3 -B Ising4D/checks/marked_currents.py
python3 -B Ising4D/checks/annulus_switch.py
python3 -B Ising4D/checks/survival_exchange.py
python3 -B Ising4D/checks/replica.py
```

* [Original marked currents](../../Ising4D/checks/marked_currents.py) exercises 444 single-unit and 444 support-pivotal identities, 66,566 local peelings, 8,855 remote tests, 562 spin derivatives, 214 Palm transforms, 2,434 two-exposure, 345 marked-cluster and 156 ordered-sum cases. Distinct identities may agree on some instances.
* [Annulus](../../Ising4D/checks/annulus_switch.py) verifies 279,936 factorial splits and classifies 10,632 feasible and 3,642 infeasible triples at fixed totals. In every infeasible case the observed joint supports are disjoint. One selected example has equal marginals. Summing all multiplicities gives 96 source triples (47 with positive visit mass, 36 with repeated labels), 16 unequal-domain comparisons, 1,024 neutral comparisons, eight partition defects (six strictly below the crossing bound), eight partial reductions and four joint variation bounds.
* [Adaptive and remote exchanges](../../Ising4D/checks/survival_exchange.py) uses four six-cycle graphs and all multiplicities. There are 288 adaptive comparisons (88 involving repeated pairs), 42,672 tested adaptive atoms, 144,468 exposure atoms and 24 strict upper inequalities. The exposed integral and adaptive integral differ strictly in 96 cases before the crossing correction. There are 113,628 tested two-domain count-class pairs and 144 remote variation bounds, including 66 with positive joint distance and positive good mass.
* [Four colours](../../Ising4D/checks/replica.py) uses all 435 totals on four vertices with at most six labelled units and up to two on each of six bonds. It checks 733,161 colourings and 331,185 factorial identities. Of 1,992 mark multisets compatible with these totals, 1,942 have repetitions and 1,797 give rooted allocations. In 1,117 cases the three intersection sizes can differ. On the six-site path with multiplicities $(1,2,2,2,1)$ the test finds four assignments where meeting of the two source colours does not imply meeting of the supplemented groups. The proof uses the inverse on the image of a 49-to-56 injection of complementary allocations, checked explicitly. Separately it sums all multiplicities at five temperatures on a cycle, compares with the spin sum and checks the actual normalisations, the upper and lower bounds, and two strictly positive tail corrections. The square-root computation rounds downward on rational inputs to bound the expression for $f$ **from above**. All probability arithmetic here is rational.

The finite tests concern exact identities and specific graph instances. They do not verify convergence of a critical sequence, decay of a crossing probability or smallness of an accumulated error in the lattice model.

## Further tests of the price, derivative and simultaneous losses

The following four checks were inspected and rerun at the root on 16 December 2026 with Python 3.12.14. Each exited 0. Keep assertions enabled. The last two programs import the support and parity enumerator in `marked_currents.py`.

```sh
python3 -B Ising4D/checks/endpoint_derivative.py
python3 -B Ising4D/checks/interaction_derivative.py
python3 -B Ising4D/checks/exterior_price.py
python3 -B Ising4D/checks/quadratic_loss.py
```

* [Endpoint derivative](../../Ising4D/checks/endpoint_derivative.py) uses the quotient $x\mapsto x_1+2x_2+4x_3+8x_4\bmod 17$. The shifts permuted by multiplication by two are precisely the eight unit directions. With $e^\beta=1,8/7,3/2$, the spin energy and four-spin disconnection computations agree for all 51 displacement derivatives, three susceptibility and three bubble derivatives, including the orientation factor 8. The computation uses 393,216 spin configurations, 6,936 directed terminal pairs and 24 directional convolutions. The signed bubble correction is nonzero at both positive temperatures tested. Polynomial moments on the lattice cannot be tested by folding the coordinate modulo 17.
* [Interaction derivative](../../Ising4D/checks/interaction_derivative.py) differentiates the four-spin expression by an energy insertion. Independently it computes component masses recursively over induced subgraphs. The two expressions agree for all $4^6$ label choices on a four-cycle and a path with a zero coupling, and all $6!$ distinct-site assignments on a six-cycle with two chords. Strictly positive derivatives number 3,024, 1,080 and 720 respectively. Occurrences at a deleted site are checked before parity reduction.
* [Exterior price](../../Ising4D/checks/exterior_price.py) gives 13,002 cases each of annular exposure, set avoidance and the hit inequality, and 64,542 enlarged-region bounds. On the single bond $01$ with $e^J=2$, $a=x=0,b=y=1,H=\{0\}$, the true annular event has mass $1/5$. Deleting just the reached part of $H$ gives zero. Deleting the entire component of the sum gives $9/25$. The correct deletion takes the whole **second-colour** components meeting the reached part of $H$.
* [Quadratic loss](../../Ising4D/checks/quadratic_loss.py) uses three terminal profiles including a diagonal profile and one depending on the root. It verifies 678 row and marked masses, 186 decompositions on disconnection, 2,574 connected-hit inequalities, 684 ordinary and marked exchanges and 684 remainder identities. The normalising row is always that of the full graph. No conclusion on the size of the remainder as a function of the bubble follows from these equalities.

## Reflected cuts and subcritical mesh

The intermediate manuscript after integrating [the single-plane proof](../../Ising4D/proofs/fold.tex) rebuilt to 137 pages. The first run exited 0 with one overfull proposition paragraph. A shorter opening sentence removed it. After adding [the two-temperature criterion](../../Ising4D/proofs/sample.tex) the same command in `Ising4D/`, `latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build/pdf manuscript.tex`, returned 0 with 139 pages. The final engine log had no warnings or overfull boxes. From the project root `python3 -B context/build/index_tex.py .build/pdf/manuscript.aux` exited 0 with 62 named results, 442 labels, 1,376 references and no unresolved or unnumbered labels. Neither preserved PDF was changed.
