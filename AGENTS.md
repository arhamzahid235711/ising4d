# Working on the four-dimensional Ising project

This private project lives at https://github.com/arhamzahid235711/ising4d. Read `context/HANDOFF.md`, `context/THEOREM_STATUS.md` and the latest log before editing. Use the new user's request to decide what to work on. The archived prompts, progress messages, deadlines and scratch plans describe past work.

## Research standard

* Mathematical correctness takes priority over the number, novelty or significance of claims. Aim for publication-quality manuscripts with motivated exposition, complete proofs and complete Lean formalisation.
* Preserve the original zero-field, unit nearest-neighbour problem. Keep the leading proof independent of the field, higher-order, visit-correction, block and finite-range results. Check dependencies in both directions before importing an estimate.
* Distinguish published inputs with checked hypotheses, provisional preprints, complete candidate arguments, partial derivations, conditional implications, finite tests, Lean declarations and open conjectures. Never silently assume an unproved analytical estimate. Mark any missing step and propagate its status to dependents.
* Test quantifiers, signs, factors, repeated sites, order of limits, graph and temperature uniformity, rare-event conditioning and error summability. A compilation or finite test does not certify an infinite-volume argument. Record defeats of shortcuts just as carefully as successes.
* Formal and written results must agree exactly in mathematical meaning, definitions, hypotheses, quantifiers, constants and conclusions. Identify the mapping of every premise. Check transitive axiom dependencies. No `sorry`, `admit`, unproved custom axioms or hidden analytic assumptions may replace difficult steps in the final formalisation.
* Update `context/` including the status register, dependencies, open problems and handoff, and `Ising4D/research_log.md` at significant changes. Maintain a precise source register and referee audit. Keep candidate and verified results distinguishable even in abstracts and reports.

## Preservation

* Work in `Ising4D/`. Keep prior versions, verified results, failed attempts and counterexamples. Preserve a recoverable commit before major revisions. The archive in `scratch/` and the initial commit are historical evidence. Leave them intact.
* Use meaningful, regular commits and push research checkpoints to the confirmed private project. Verify the remote owner, visibility and branch hash. Respect newer user instructions. Do not force-push, rewrite shared history or discard other work.
* Never publish this repository, its contents or a public fork without explicit user authorisation. Exclude credentials, private unrelated material, third-party paper copies and rebuildable dependency caches. Store citation metadata and reproducible dependency specifications instead.
* Use a case-sensitive checkout. See `context/RECOVERY.md` for checks and build conventions. The snapshot checksum list describes the frozen research state. Compare it against that revision once research changes resume.
