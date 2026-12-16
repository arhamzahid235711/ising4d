# Theorem-status register

**Formal derivation of the main equivalent and rates.** [Main.lean](../Ising4D/formal/Main.lean) supplies the three quantitative conclusions of `thm:main` from the actual free lattice laws and the plus boundary threshold. [The kernel replay](verification/lean-resume.md) used only the three standard foundational axioms. The [paper mapping](PAPER_TO_LEAN.md#end-to-end-derivation) specifies the subcritical proof. The project is private and under review. No independent referee approval, novelty or correctness of every paper statement is inferred.

The [live ledger](CORE_AUDIT.md) records the exact claims, proofs and remaining dependencies of the continuation. Source and statement indexes track the current TeX. Both preserved PDFs refer to the earlier checkpoint. A reconstruction by internal reviewers is not an independent validation of the project.

The [displaced-root analysis](../Ising4D/proofs/displaced.tex) and [price comparison](../Ising4D/proofs/matched.tex) concern a sufficient subcritical window. The weaker error in `prop:displaced` does not imply the full `eq:extshift` rate. Read the later extensions as claims under investigation.

* [Named results](STATEMENT_INDEX.md) gives every theorem, proposition, lemma and corollary in manuscript order with section, page, source line, TeX label and verbatim statement. [Label inventory](LABELS.md) also records intermediate equations and explicit references. Interpret the hypotheses in context.
* [Lean theorem types](LEAN_DECLARATIONS.md) gives source links and axiom output. See the [premise ledger](PAPER_TO_LEAN.md) and [reproduction record](verification/lean-resume.md) for the original 50 theorems and ten proof projections. Definitions, local variables, structures and coercions in the original files govern their interpretation.
* [398 earlier result occurrences](ARCHIVED_STATEMENTS.md) locates archived versions. These are historical candidates or fragments, often duplicated. A matching TeX label is insufficient to identify unchanged hypotheses.

**Current formal boundary.** The [latest ledger](PAPER_TO_LEAN.md#reflection-chains-and-comparisons-on-the-physical-graph) records lattice reflection positivity for signed tests, MMS order, the real-space sliding and gradient estimates including criticality, the finite many-visit chain and the subcritical pivot bound. The [reflected-current inequality](../Ising4D/formal/DPLattice.lean) and [annular Hardy lower bound](../Ising4D/formal/DPHardy.lean) are now proved for the free lattice. The near-critical finite-volume annular bound for signed joint tests, the unnormalised free temperature comparison and the actual [intersection law](../Ising4D/formal/PalmGamma.lean) with reciprocal convergence have proofs. The [new conditional reduction](PAPER_TO_LEAN.md#two-comparison-hypotheses-for-the-main-result) assumes the bounded endpoint comparisons (including the complementary common-price estimates) and two specified comparisons at different subcritical temperatures. Under them the physical flow, all-temperature interpolation and final rates are proved. Both sets of hypotheses are now proved for the actual lattice by `physical_cuts` and `physical_comparisons`. A [two-site counterexample](FAILED_APPROACHES.md) rules out two shortcuts in an alternative proof of the price.

## External evidence

The [literature register](../Ising4D/literature.md) and [bibliography](../Ising4D/references.tex) give the actual references. The following are the roles recorded in this project. The dated continuation note in the register records the additional source checks.

| Standing | Result and scope | Local role |
|---|---|---|
| Established background | Griffiths, subcritical sharpness and exponential decay, reflection comparisons and infrared bounds for the stated nearest-neighbour model | `known_results.tex` section 2.1, `eq:mms`. Free limits and initial bounds only. |
| Published | Aizenman–Graham, 1983, derivative and susceptibility inequalities. The register distinguishes the accessible IMA version | `eq:Fprime` and the comparison in section 3. Check bond conventions and the specific depleted refinement separately. |
| Published | Aizenman–Duminil-Copin, marginal triviality, reflection estimates, separated-current mixing and Proposition A.3 with one and two visits | Sections 2–6. Does not automatically provide the draft's quantitative gap theorem on two-sided reductions. |
| Published | Duminil-Copin–Panis, reflected and self-referential lower bounds within the sharp length | `eq:sharpdecay` through `eq:DPinput`. Later sharp spatial constants are manuscript claims. |
| Published in a different model | Bauerschmidt–Brydges–Slade, small positive bare coupling in the four-dimensional continuous $n$-component model | $(n+2)/(n+8)$, including $1/3$ at $n=1$. No Ising transfer established here. |
| External comparison only | Panis IIC article as cited, particularly the conjecture and bounds around (1.27)–(1.28). The 2026 mass manuscript is treated as provisional. See register also for the inspected openai/math files | No unverified manuscript supplies a premise. |
| Provisional preprint with reconstructed counting proof | Huang, 12 December 2026, Prop. 3.1 and Thm. 1.1 | Four-colour bound. The local proof in `proofs/replica.tex` handles repeated marks directly and keeps the joint sizes of all three intersections. |

## Current paper

“Candidate” means the draft supplies an analytical argument. “Partly checked” refers to a recorded narrower check or earlier audit. All entries including familiar identities are subject to checks on how they are used. Files below are relative to `Ising4D/`. See [audit 1](../Ising4D/notes/audit1.md) and [audit 2](../Ising4D/notes/audit2.md). The audits cover different revisions.

| Sections and labels | Source | Status and limits |
|---|---|---|
| 1, `eq:target` | problem.tex | The plus-spin critical point, subcritical summability and divergence from below are formalised. `IsingLattice.susceptibility_asymptotic` proves the stated free-law equivalent. |
| 2, `lem:hardy`, `eq:slide`, `eq:grad` | known_results.tex | Interval lower bound `eq:annularhardy` reconstructed from DP and axial comparison. Fourier and gradient estimates require their separate hypotheses. |
| 3, `prop:ag`, `eq:one`, `eq:two`, `eq:Jdef`, `eq:exchangeI`, `eq:Fprime` | lemmas.tex | Finite first exit, depleted bound and `eq:ag-bound` formalised. The derivative uses any fixed unit direction, equivalent to the direction average throughout the subcritical interval. |
| 3, `lem:testedtoggle`, `cor:partitiondefect` | proofs/toggle.tex | Exact finite proof, arbitrary bounded joint test and exchanged outer strengths. Uniform decay remains separate. |
| 4, `lem:clock`, `lem:peel`, `eq:hole`, `eq:cjnH`, `eq:manyvisit` | lemmas.tex | Finite deletion and the direct `lem:threevisit` (proofs/three-visit.tex) formalised. General coefficient argument reconstructed internally. Many-visit constant depends on order. |
| 5, `lem:hitexit`, `lem:neutral`, `cor:detnear` | proofs/crossings.tex | Cost-bounded switch and unequal-graph neutral estimate reconstructed. The two spin estimates of the formal neutral comparison have now been supplied. Detours require separate control. |
| 6, `lem:partgap`, `thm:gap`, `thm:nearmix` | proofs/mixing.tex | Internal reconstruction includes `eq:insjoint`, with endpoint label retained and a weighted error in `eq:inserror`. `Grid.paper_gap` supplies a joint signed measurable lattice comparison for the profiles in the ledger. |
| 7, local limiting arms, `prop:pivlower` | proofs/avoidance.tex | The physical pivotal inequality is proved in Lean. Keep the stronger local-arm claims separate. |
| 8, `lem:colourcount`, `prop:visitbounds` | proofs/replica.tex | Reconstructed subcritical upper and lower bounds with the actual visit bubble. The distributional refinement alone uses `eq:gamma`. |
| 8, `prop:laplace`, `prop:annular`, `thm:intersections` | proofs/palm.tex, laplace.tex | Internal derivation from three visits, local paths, neutral crossings and full weighted mixing. A one-mark recursion replaces the original merger argument. The rate is in the visit normalisation. |
| 8, `prop:palmminimal`, `lem:invlocal`, `cor:palmrange` | proofs/inverse.tex, moments.tex | Separate lower-tail iteration, local powers $-1-\kappa$ for $0<\kappa<1$ and a sharp $-2$ threshold under the stated inputs. Arbitrary normalised deletions are excluded. |
| 9, `lem:tempTV` | proofs/gap.tex | The finite-collar and midpoint proof is reconstructed for fixed profiles, uniformly even for unbounded temperature gaps. A changing random profile needs its own exchange. |
| 10, `eq:adaptiveswitch`, `eq:adaptivesandwich` and 11, `eq:survfactor` | proofs/adaptive.tex, comparison.tex | Exact finite third-current switch on the complement of the tested component. Removes the crossing error in these upper bounds. |
| 10–12, `lem:sandwich`, `prop:price`, `prop:narrow`, `eq:criticalw` | proofs/charges.tex, comparison.tex, narrow.tex | `narrow_q` and `narrow_w_at` are proved for fixed positive offsets. The physical comparison retains the earlier survival up to integration. The critical parametrisation is separate. |
| 13–14, `lem:endpoint`, `lem:detect`, `eq:TVwave`, `eq:Dlimit`, `thm:spinlimit` | proofs/endpoint.tex, spatial.tex | Lean proves the bounded complementary comparisons, the $D$ limit and the subcritical bubble slope. The broader total variation claim and pointwise inversion have separate proof obligations. |
| 15, `eq:Prate`, `eq:meanhalf`, `eq:threeprice` | proofs/rates.tex | `actual_triple_defect` proves the coefficient three in the subcritical version with both orders, the signed total and the six second losses. Original critical-scale errors require separate checking. |
| 16, `eq:thermalstep`, `eq:quarticstep`, `eq:udisc`, `eq:vdisc`, `thm:inbubble` | proofs/flow.tex | Subcritical version via `prop:physicalflow` and `prop:matched`, formal $O(B^{-1/4})$ rates with interpolation. Original sharper displacement claim separate. |
| 17, `thm:main` | proofs/thermal.tex | `IsingLattice.main` proves the three relative estimates with $\epsilon=1/80$ and positive amplitude, no analytic premises. Independent review of the correspondence remains outstanding. |
| 18–19, `thm:mass`, `thm:energy` | proofs/mass.tex, energy.tex | Separate candidates for directional mass, crossover, bond energy and heat. |
| A–B, `thm:fastmix`, `thm:extension` | supplements/transmission.tex, range.tex | Candidates. Abstract induction verified separately. Only the specified reflection-positive family. |
| C, `thm:field`, `thm:nonconstant`, `lem:occupation` | supplements/field.tex, field_transfer.tex, field_boundary.tex | Candidate homogeneous equation, nonnegative profiles and occupation control. Corrected bridge test only. |
| D–E, `thm:fieldcov`, `thm:pde`, `cor:moderate` | supplements/field_covariance.tex, pde.tex | Candidate real-field covariance, nonlinear response and one-observable deviations in stated regimes. |
| F–G, `thm:four`, `thm:visitcorrection`, `cor:palmB` | supplements/quartic.tex, palm_normalisation.tex | Candidates for four sites and late visit correction. No need for G's equivalence in section 8. |
| H–I, `thm:blocks`, `cor:continuumfour`, `thm:lattice` | supplements/blocks.tex, lattice.tex | Candidate analytic bounds, continuum fourth cumulant and local limit. No strong-to-weak polymer theorem. |
| J, `prop:product`, `eq:extravisit` | higher/contacts.tex, extra.tex, contact_proof.tex | Latest candidate, detailed audit pending. Check conditioned marks. |
| K, `lem:mixbond`, `prop:twosums` | higher/mixed.tex | Finite derivative has exact instance tests. The two summed asymptotic formulas and signed error are candidate arguments only. |
| L–M, `prop:cancel`, `thm:dotflow` | higher/survival.tex, derivative.tex | Latest candidate, detailed audit pending. A remainder bound is proposed. A specific next coefficient is unresolved. |

## Formal scope

All five original files returned exit code zero in the [checkpoint run](verification/lean.txt). A second check printed every theorem's type and transitive axiom dependencies using [the inventory script](build/check_declarations.py). Of 50 declarations, 43 reported `propext`, `Classical.choice` and `Quot.sound`, five reported `propext` and `Quot.sound`, and two only `propext`. No other axiom appeared. These counts describe the frozen five. They were reproduced on the continuation branch. The [current inventory](LEAN_DECLARATIONS.md) also covers model-specific finite switches and spin identities, ordered costs, free limits, the physical critical point, derivative and Aizenman–Graham estimates, and the lattice Hardy argument with the spin inputs now discharged. See the [premise ledger](PAPER_TO_LEAN.md) for the scope of these additions. The historical bridge column below records what the original five left open.

| Source and namespace | What was verified | Missing bridge |
|---|---|---|
| [Switch](../Ising4D/formal/Switch.lean), `CurrentSwitch`, 11 | `from_components`, `constrained_switch`, `unrestricted_switch` and helpers for labelled units | Realisation of the required geometric toggle, weights and allowed tests in the actual current law |
| [Residual](../Ising4D/formal/Residual.lean), `IsingResidual`, 6 | `telescope`, `capped` and `Estimates.remainder_bound` with the fields of `Estimates` | Statistical one-visit, capping, endpoint and support hypotheses |
| [Overlap](../Ising4D/formal/Overlap.lean), `IsingOverlap`, 13 | Nonnegative extended-real sums on an additive commutative group, translation identities and `pivotal_bound` | Model-specific size, hit and two-visit estimates and the specialisation to the lattice |
| [Flow](../Ising4D/formal/Flow.lean), `IsingFlow`, 14 | `persistent_drift`, `log_amplitude`, `positive_amplitude` and auxiliary results | Bounded nonnegative marginal sequence, positive thermal and bubble sequences, step relations and smallness, nonsummable steps with summable squares, summable recurrence errors and eventual fourth-power lower comparison up to vanishing error. See exact quantifiers in the inventory. |
| [Transfer](../Ising4D/formal/Transfer.lean), `AnnulusTransfer`, 6 | `quadratic_error` for finite weighted comparisons and `dyadic_decay` | Tested comparisons, choice of initial scale and passage to the full uniform measures |

## Computational evidence and exceptions

These are records of the research run, not newly performed mathematical experiments. See [checks](../Ising4D/checks), [reports](PROGRESS_REPORTS.md), the [log](../Ising4D/research_log.md) and [counterexamples](FAILED_APPROACHES.md). No asymptotic law follows from the counts.

* `exact_clocks.py` records 4,373 four-index generator checks over five graphs and their induced subgraphs (log line 34). `marked_currents.py` tests exposure, ordered sums, switching and visits on six graphs. [An earlier run](../scratch/mark.log) reports 66,566 local peeling, 8,855 remote tests, 2,434 two-exposure and 276 pivotal checks. A later progress report records 444 fixed-bond checks for each of two bridge versions. Keep counts attached to their run.
* `mergers.py` checked the polynomial through moment 64 and direct histories through six. `fields.py` recorded 1,362 deletion comparisons, 79 covariances, 315 bond derivatives, 1,000 profile sums, 13 translation-invariant examples and 98 corrected bridge checks. The unrestricted bridge rule failed.
* `folds_and_layers.py` recorded 177 folded comparisons and 177 source differences, 18 folded hits, 644 rung responses and 142 each for bilayer and first-exit identities. `sharp_chain.py` revisited 14 apparent floating-point failures using rational arithmetic. These were not counterexamples.
* `disjoint.py` recorded 17,542 derivative and triple instances, 40 partition ratios and 1,475 restricted Aizenman–Graham tests. In 28 cases at least one component pair had negative double-deletion difference. Pointwise nonnegativity is disproved.

## Historical and conditional statements

* [Earlier clocks](../scratch/firstproof/clocks.tex), `thm:bubble`, `lem:jump` and `prop:termvar`, contain a separate candidate $D\le CB^9$, $B\ge cT^{1/19}$ and a power saving. [Transport](../scratch/firstproof/transport.tex), `prop:fourflow` and `cor:transport`, concerns exact generator and submartingale expressions. These historical arguments are outside the active main proof.
* [Inverse covariance](../scratch/firstproof/regression.tex), `prop:inverse` is explicitly conditional on H (`eq:Kcompare`). The sign and cubic estimate for the inverse, $B\gtrsim\sqrt T$ and associated susceptibility bound have no unconditional status by this route.
* Open proposals include the coefficient-one multi-visit estimate, the graph-specific colour comparisons, signed profile generalisation, complete strong-coupling RG entry, general finite-range universality and exact higher corrections. Negative results and scope limits are indexed in [failed approaches](FAILED_APPROACHES.md). Other earlier results such as `thm:power`, `thm:half` and `thm:incipient` remain historical candidates under their own hypotheses.
