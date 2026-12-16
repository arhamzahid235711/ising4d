# Lean reproduction, 16 December 2026

## Toolchain and sources

Linux x86-64, Python 3.12.14, Git 2.56.1. The official Lean 4.19.0 Linux distribution (compiler prefix `6caaee842e94`) was unpacked under the local home directory. SHA-256 of `lean-4.19.0-linux.tar.zst` was `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`. The only Lean selection needed here was prepending its `bin` directory to PATH. The root `lean-toolchain` and `context/build/lean-toolchain` compare byte for byte. See [routine build instructions](../RECOVERY.md#lean).

| Package | Verified Git revision |
|---|---|
| mathlib v4.19.0 | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| plausible | `77e08eddc486491d7b9e470926b3dbe50319451a` |
| LeanSearchClient | `25078369972d295301f5a1e53c3e5850cf6d9d4c` |
| importGraph | `e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b` |
| proofwidgets | `c4919189477c3221e6a204008998b0d724f49904` |
| aesop | `5d50b08dedd7d69b3d9b3176e0d58a23af228884` |
| Qq | `fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02` |
| batteries | `f5d04a9c4973d401c8c92500711518f7c656f034` |
| Cli | `02dbd02bc00ec4916e99b04b2245b30200e200d0` |

The eight inherited revisions equal the name-to-revision map of [the preserved dependency manifest](../build/lake-manifest.json). Each installed checkout was checked by Git against the root lockfile. No tracked dependency file was changed, including the ProofWidgets Lake configuration. Packages and build products are excluded from the research tree.

## Baseline with the five original imports

| Operation | Exit and observation |
|---|---|
| `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` | 0. Generated the root lock from the exact mathlib commit. This was a setup step. |
| `lake exe cache get` | 1. The Azure cache endpoint repeatedly returned HTTP 403. Stopped the failing transfer. A single-object retry also failed, and an alternative cache sample returned 404. |
| `lake build` with the five-file umbrella | 0. Built the needed mathlib modules from source. Lake completed its 1,814-job plan. |
| `python3 context/build/audit.py --baseline --write --trust-zero` | 0 after correcting the new driver. Rechecked the five SHA-256 hashes from the frozen manifest. Built those modules, requested the environment inventory and printed individual types and axiom results. `--write` in baseline mode writes `.build/baseline.md` only. |

Two earlier development runs exited 1. The first inventory included ten generated proof projections in the public theorem count. The driver now separates them. The first signature script used the unsupported option `pp.width`, replaced by `format.width`. Both failures concerned inspection tooling.

| Public theorem or proof projection | Count | Transitive axioms |
|---|---:|---|
| Theorem | 43 | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem | 5 | `propext`, `Quot.sound` |
| Theorem | 2 | `propext` |
| Proof field of `IsingResidual.Estimates` | 10 | `propext`, `Classical.choice`, `Quot.sound` |

The joint traversal covered 131 safe project declarations including definitions and private helpers. All dependencies came from the three listed foundations. `--trust=0` was passed to Lean when importing for this traversal. This is a check using Lean's environment and axiom collection. It does not establish the analytical hypotheses enumerated in [the correspondence ledger](../PAPER_TO_LEAN.md).

To verify the printed signatures in their original local namespaces, the preserved script was also run in an isolated copy of just the five files. The initial attempt with relative Lake paths exited 1 because the child process changed directory. With absolute paths the check and `cmp` both returned 0. The regenerated output is byte-identical to the inventory from `b8b55c95`. In the new joint inventory notation can render differently after importing other modules.

```bash
checkdir=$(mktemp -d)
mkdir -p "$checkdir/Ising4D/formal" "$checkdir/context"
cp Ising4D/formal/{Flow,Overlap,Residual,Switch,Transfer}.lean "$checkdir/Ising4D/formal/"
git show b8b55c95:context/LEAN_DECLARATIONS.md > "$checkdir/reference.md"
checker="$PWD/context/build/check_declarations.py"
paths=$(lake env printenv LEAN_PATH | python3 -c 'import os,sys;print(os.pathsep.join(os.path.abspath(x) for x in sys.stdin.read().strip().split(os.pathsep)))')
(cd "$checkdir" && LEAN_PATH="$paths" python3 "$checker" && cmp context/LEAN_DECLARATIONS.md reference.md)
```

## First model-specific target

At the 35-module checkpoint, `python3 context/build/audit.py --trust-zero --write` exited 0 including the umbrella build. All original modules were included, as well as the 30 additions listed in the [mapping](../PAPER_TO_LEAN.md). The joint traversal covered 907 declarations. Individual checks gave these counts.

| Declarations | None | `propext` | `propext` and `Quot.sound` | All three listed above |
|---|---:|---:|---:|---:|
| Public theorems | 17 | 5 | 18 | 454 |
| Proof projections | 1 | 0 | 0 | 10 |

In particular 494 public theorems were queried, plus the proof of distinct endpoints in `Bonds` and the ten projections from `Estimates`. The earlier 29-module development run also passed, with 410 public theorems. These counts refer to specific checkpoints. The generated inventory describes the current checkout.

## Free lattice and derivative checkpoint

`python3 context/build/audit.py --trust-zero --write` returned 0 with 64 modules in the umbrella. The build passed. The joint traversal covered 1,606 safe project declarations. The public theorem and proof-field queries were run again, with these results.

| Declarations | None | `propext` | `propext` and `Quot.sound` | All three |
|---|---:|---:|---:|---:|
| 863 public theorems | 21 | 6 | 27 | 809 |
| 18 proof projections | 8 | 0 | 0 | 10 |

The additional projections record endpoint and embedding compatibility, among other hypotheses. See the [current ledger](../PAPER_TO_LEAN.md#free-limit-differentiation-and-first-exit) for the summability hypotheses and the normalisation of the infinite-volume results.

## Critical point and fixed-direction checkpoint

For the 118 modules in the umbrella the command `python3 context/build/audit.py --trust-zero --write` returned 0. The Lake build and the project traversal succeeded. All 3,039 safe declarations including definitions and private helpers had at most the three standard axioms in the table. The inventory was regenerated using fresh individual queries with these results.

| Declarations | None | `propext` | `propext` and `Quot.sound` | All three |
|---|---:|---:|---:|---:|
| 1,632 public theorems | 28 | 7 | 46 | 1,551 |
| 35 proof projections | 15 | 0 | 0 | 20 |

The proof of existence of order and sharpness is internal. [The critical theorem](../../Ising4D/formal/CriticalIsing.lean) uses no external witness of an ordered phase. Its final implication explicitly assumes two asymptotic limits. Read the [ledger](../PAPER_TO_LEAN.md#critical-point-and-fixed-direction) for their status. A proof using `SharpEnvelope` or `CountTV` still needs an estimate on the physical model even though the corresponding declaration has no new axioms.

## Annular estimates, infinite currents and endpoint criteria

The command `python3 -B context/build/audit.py --indexed --trust-zero --write` ran from 06:11:58 to 06:37 UTC and returned 0. The 210 indexed modules and umbrella compiled jointly, the joint traversal covered 4,960 safe declarations, and the driver obtained all 2,672 individual type and axiom records. Untracked work on later modules was excluded. No tracked Lean source changed during this run.

| Declarations | None | `propext` | `propext` and `Quot.sound` | All three |
|---|---:|---:|---:|---:|
| 2,568 public theorems | 43 | 10 | 51 | 2,464 |
| 104 proof projections | 21 | 0 | 0 | 83 |

The first combined import during development failed with status 1 because two modules had a declaration named `IsingLattice.Cylinder.componentTest`. The names are now distinct. The next build and joint traversal succeeded, but the individual inspection script exhausted the Lean interpreter stack after 1,784 records. Lake returned 134 and Python returned 1. The driver now uses the standard axiom line to delimit records, removes the repeated `#eval` commands, bounds the batch size and sets `-s65536`. With those changes `python3 -B context/build/audit.py --baseline --trust-zero --write` returned 0. A `cmp` against the previously regenerated baseline also returned 0. The table is from a fresh run of all batches.

## Real-space reflection and many-visit checkpoint

To reduce repetition in the declaration inventory, the audit additionally constructs the reverse graph of direct kernel dependencies. Its edges follow Lean 4.19.0's `Lean/Util/CollectAxioms.lean`, including the type and value of opaque and theorem constants, and constructors of inductives. No new project axiom can be concealed by this optimisation since the independent union check still invokes `Lean.CollectAxioms.collect` on the full project. Per-theorem graph output identifies the subset of these axioms reaching that declaration.

* `lake env lean -s65536 --trust=0 .build/ReverseTest.lean` returned 0 in the development test. The graph matched all 2,672 sets independently obtained by the direct checks in `f0ee49f`. The driver now has this test built in using [Inventory.lean](../build/Inventory.lean).
* With that 210-module umbrella, `python3 -B context/build/audit.py --trust-zero --indexed --shared-axioms` returned 0 in 65 seconds. Every type and list matched the previously regenerated file byte for byte, with 42 new direct axiom queries.
* `lake build Mathlib.Algebra.Ring.MinimalAxioms` returned 0. The [spectral notes](../../Ising4D/notes/audit-spatial-flow.md#reproducibility-of-the-spectral-calculation) record the five additional mathlib targets built from the same pinned sources. Two drafts initially collided under `CJNOrder`. The coefficient-order file was recovered as `JetOrder` and its importers rebuilt, leaving the unrelated circuit-order file as `CJNOrder`.
* For all 400 modules `python3 -B context/build/audit.py --trust-zero --indexed --shared-axioms --write` returned 0. The joint build passed, the official traversal covered 8,116 safe declarations and the reverse graph gave the dependency sets of all 4,240 individually queried types. Of these, 67 were also checked directly during that run. The counts below use the graph for all entries. The full individual comparison is a separate command.

| Declarations | None | `propext` | `propext` and `Quot.sound` | All three |
|---|---:|---:|---:|---:|
| 4,001 public theorems | 53 | 18 | 75 | 3,855 |
| 239 proof projections | 29 | 0 | 7 | 203 |

The full direct comparison at `7ae40aa` used `python3 -B context/build/audit.py --trust-zero --indexed`. It exited 0 in 33m55s. All 4,240 individual `#check @name` and `#print axioms name` results matched the graph-based file byte for byte. The seven categories in the table above with nonzero counts are unchanged. The comparison was made before including any later modules.

## Reflected cuts, intersection law and sampled physical flow

* Pinned Lake targets `Ising4D.formal.DPLattice`, `DPHardy`, `PhysicalMain` and `PalmGamma` built successfully. The first two individual test drivers used `lake env lean .build/directDP.lean` and `lake env lean .build/directDPHardy.lean`. Each returned 0. The latter followed the improvement to the $4n-1$ cutoff and included direct types, printed definitions and six transitive axiom lists, namely `dp_lower`, `dp_lattice`, `annular_hardy`, `uniform_loglog`, `critical_loglog` and `sharp_envelope_lattice`.
* `lake env lean .build/directPhysical.lean` returned 0. It included the individual declarations `IsingLattice.main_of_comparisons`, `IsingLattice.PalmEstimate.intersections`, `IsingLattice.Grid.transmission` and `IsingLattice.Temperature.tempTV`. Each of these ten transitive lists had exactly `propext`, `Classical.choice` and `Quot.sound`. The local probes were inspection files. The public types, their source and their lists are all reproduced by the inventory driver. The displayed fields of `Physical.Step` and the definition of `RatioCuts` show why the new main implication remains conditional.
* During development there were failed single-module Lake runs for `FoldIntersection`, `DPFace`, `DPHardy`, `PhysicalMesh`, `PhysicalStep`, `PhysicalWindow` and `PhysicalLog`. The issues included dependent rewrite targets, casts, names in the pinned API, inference of a filter predicate and clearing positive denominators in inequalities. The strengthened versions all built with exit 0. Extra exploratory name queries for unavailable lemmas returned 1. No changes to the toolchain, dependency revisions or original five imports were required.
* `python3 -B context/build/audit.py --trust-zero --indexed --shared-axioms --write` returned 0 in 1m58s for the 529-module project. The umbrella built, the kernel traversal covered 9,904 declarations, and all 5,187 public types and dependency sets were generated. Eighty-two lists were checked again by direct `#print axioms` during this run. This is a graph audit with a sample of direct comparisons. The previous complete direct comparison applies to the 400-module revision.

| Declarations | None | `propext` | `propext` and `Quot.sound` | All three |
|---|---:|---:|---:|---:|
| 4,811 public theorems | 55 | 25 | 83 | 4,648 |
| 376 proof projections | 29 | 0 | 7 | 340 |

## Physical window snapshot, 07:55 UTC

The indexed umbrella contained 666 modules, including the five original ones. The committed change to `MarkTotals.lean` uses `ThinLoss.lean` to permit different radii for disconnection and erasure. All new source files had a successful separate Lake build before inclusion. With the same Lean 4.19.0 and dependencies, `python3 -B context/build/audit.py --trust-zero --indexed --shared-axioms --write` exited 0 in 1m55.7s. The build succeeded, the traversal read 11,787 project declarations, and actual types and dependencies were checked for 5,570 public theorems and 517 proof fields. Of the former, 55 used no axioms, 25 used `propext`, 84 used `propext` with `Quot.sound` and 5,406 used the three standard foundations. The corresponding field counts were 29, 0, 7 and 481. The 96 individual `#print axioms` checks agreed with the shared graph. This does not discharge structure premises such as `PricesAt`. The new TeX source including the spectral reduction and displaced-root estimate rebuilt with `latexmk`, exit 0, 148 pages, no warning or overfull box. The index command returned 0 with 66 named results, 464 labels and 1,435 references, all resolved.

## First end-to-end derivation, 08:19 UTC

* With the above pins, separate Lake builds for the new comparison modules, [PriceMain](../../Ising4D/formal/PriceMain.lean) and [Main](../../Ising4D/formal/Main.lean) passed. `python3 -B context/build/audit.py --trust-zero --indexed --shared-axioms --write` exited 0 in 2m26.6s on all 750 modules. There were 12,569 declarations in the project kernel traversal, 5,896 public theorems and 572 proof fields. All types were checked. Of the theorem dependency lists, 55 used no axioms, 25 used `propext`, 84 used `propext` and `Quot.sound` and 5,732 used those two and `Classical.choice`. The corresponding projection counts were 29, 0, 7 and 536. All 102 sampled `#print axioms` checks agreed.
* `lake env lean -s65536 --trust=0 context/build/CheckMain.lean` passed in 29.5s, exit 0. [Actual output](main-type.txt) includes the two main declarations, the three previous premise definitions and eight direct transitive axiom checks. An initial check of the expanded target used the wrong namespace for `pair` and failed. The corrected expression uses `IsingCurrent.pair`.
* `lake env lean -s65536 --run context/build/Replay.lean Ising4D.formal.Main` passed in 4m56.3s, exit 0. [Replay output](main-replay.txt) records 707 project modules, 12,127 safe project declarations and 56,114 constants including their dependencies. Only `propext`, `Classical.choice` and `Quot.sound` were encountered as axioms. The first experimental replay of `PriceMain` grouped unrelated private names in one elaborator table, causing a duplicate normalised name diagnostic. It was interrupted, exit 130. [The corrected driver](../build/Replay.lean) retains the kernel environment and resets only elaborator bookkeeping at original module boundaries. It checks every dependency for presence and type equality at the end. The driver is external to the proofs.
* The trust-level option by itself does not supply the same evidence as an explicit reconstruction of the declarations. This replay starts with `mkEmptyEnvironment 0` and uses Lean 4.19's kernel to check the dependency closure. It uses the same implementation of the kernel as the original build. It does not verify the implementation of Lean, the intended meaning of the model or unrelated manuscript claims.
* A separate clean rebuild with direct axiom reporting was started at 08:16 UTC on indexed tree `9f4f6a1c2cc388353e5927c24aa80a273c578bf6`. This identifies the source selection before the documentation edits. See [rebuild.py](../build/rebuild.py) for exact selected paths. Results will be recorded separately.
* `latexmk` on the updated source (including [matched.tex](../../Ising4D/proofs/matched.tex)) exited 0, 152 pages, no warnings or overfull or underfull boxes in the final log. The first layout had one 7.37pt overfull line and was adjusted. The rebuilt index returned 0, 67 named results, 469 labels, 1,464 explicit references, none unresolved.
