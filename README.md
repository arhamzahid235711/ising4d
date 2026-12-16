# Exact Critical Behaviour of the Four-Dimensional Ising Model

**Private research in progress.** The manuscript contains a complete candidate argument for the original zero-field unit nearest-neighbour model. The claim is under review. Lean verifies the free spin limit, [sharpness at the physical critical point](Ising4D/notes/sharpness.md), the fixed-direction thermal derivative, the lattice Aizenman–Graham bound and the oriented support-bridge formula. The [lattice results](context/PAPER_TO_LEAN.md#reflected-cuts-and-the-physical-hardy-inequality) include the reflected axial estimate inside the sharp length, an annular Hardy bound and the Gamma and reciprocal intersection limits under the marked law. [The quantitative reduction](Ising4D/formal/PhysicalMain.lean) derives the main result from two explicit comparison hypotheses. The bounded marked endpoint tests and the two-temperature price estimates are still open. The susceptibility equivalent remains unverified.

$$\chi(\beta_c-t)\sim A\,t^{-1}[\log(1/t)]^{1/3},\qquad 0<A<\infty.$$

Start with the [handoff](context/HANDOFF.md) and the [live proof ledger](context/CORE_AUDIT.md). The continuation branch is `research/core-audit-20261216`. Use a case-sensitive checkout to retain both exploratory Lean files in `scratch/`.

| Need | Where to look |
|---|---|
| Candidate paper | [TeX entry point](Ising4D/manuscript.tex) · [preserved 117-page PDF](Ising4D/output/pdf/manuscript.pdf) · [checkpoint rebuild](context/verification/manuscript.pdf) · [build current sources](context/RECOVERY.md#latex-and-indexes) |
| Proof review | [Internal referee report](Ising4D/referee_report.md) · [Status](context/THEOREM_STATUS.md) · [statement index](context/STATEMENT_INDEX.md) · [labels and cross-references](context/LABELS.md) · [dependency graph](context/PROOF_DEPENDENCIES.md) |
| Notation and unresolved checks | [Mathematical context](context/MATHEMATICAL_CONTEXT.md) · [open problems](context/OPEN_PROBLEMS.md) · [failed approaches](context/FAILED_APPROACHES.md) |
| Formal and numerical evidence | [Paper to Lean](context/PAPER_TO_LEAN.md) · [Lean declarations](context/LEAN_DECLARATIONS.md) · [Lean sources](Ising4D/formal) · [experiments](Ising4D/checks) · [recovery and build](context/RECOVERY.md) |
| Provenance | [History](context/PROJECT_HISTORY.md) · [log](Ising4D/research_log.md) · [reports](context/PROGRESS_REPORTS.md) · [literature register](Ising4D/literature.md) · [prior versions](scratch) |
| User instructions | [Original mission](context/ORIGINAL_RESEARCH_PROMPT.md) · [checkpoint](context/CHECKPOINT_REQUEST.md) · [upload](context/UPLOAD_REQUEST.md) · [repository instructions](AGENTS.md) |

The [initial commit](https://github.com/arhamzahid235711/ising4d/commit/c936ce9fed2c6242ed3a7f68c92214e64f7542cb) preserves the original research files. The preservation commit `b8b55c9` left this research state intact. The later branch revises the mathematics and records new checks. The [manifest](context/SNAPSHOT.sha256) covers the initial 629 files.
