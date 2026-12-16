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
