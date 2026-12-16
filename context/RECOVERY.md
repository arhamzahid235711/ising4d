# Recovery, provenance and reproducibility

## Restore and verify

The canonical remote is [arhamzahid235711/ising4d](https://github.com/arhamzahid235711/ising4d), private, default branch `main`. The project title is **Exact Critical Behaviour of the Four-Dimensional Ising Model**. Use an authenticated Git client. Verify visibility and ownership before any upload. Use a **case-sensitive filesystem**, for example Linux. The original experiments include both `scratch/Try.lean` and `scratch/try.lean`. Both survive in Git and the backup even if a case-insensitive checkout cannot display both.

```sh
gh api repos/arhamzahid235711/ising4d --jq '[.full_name,.private,.default_branch]'
git clone --branch research/core-audit-20261216 https://github.com/arhamzahid235711/ising4d.git
cd ising4d
git rev-parse HEAD
git ls-remote origin HEAD refs/heads/main refs/heads/research/core-audit-20261216
git fsck --full
```

The frozen base `c936ce9fed2c6242ed3a7f68c92214e64f7542cb` contains exactly 629 original research files. The context additions are later. The main research content was unchanged during the checkpoint. Verify the original manifest on an extraction of that commit. The continuation edits the active tree. All paths below start at the checkout root.

```sh
base=c936ce9fed2c6242ed3a7f68c92214e64f7542cb
dir=$(mktemp -d)
git archive "$base" | tar -x -C "$dir"
manifest=$(pwd)/context/SNAPSHOT.sha256
(cd "$dir" && sha256sum -c --quiet "$manifest")
```

The separate downloadable ZIP contains the full checkpoint tree and Git history as `ising4d.bundle`, with its own `RESTORE.md` and `SHA256SUMS`. After extracting it, verify the checksums from the extraction directory. Restore Git offline with `git clone -b main ising4d.bundle restored`. The clone's origin initially points to the bundle. Use the verified private HTTPS URL above when reconnecting. Never upload the archive to a public file host.

## Contents and limits

* [Original inventory](INVENTORY.md) and [SHA-256 manifest](SNAPSHOT.sha256) cover 97 active and 532 earlier, working and supporting files. This includes 363 files with `.tex` suffix, 26 with `.lean`, 68 Python and 23 C++ files, six project PDFs, experiment logs and the twelve timestamped text backups. The active tree contains 39 TeX sources, 22 verification programs and five Lean files. [Archived results](ARCHIVED_STATEMENTS.md) include versions from partial trees. `scratch/firstproof/originals/` is retained. No earlier Git database was present in the source project.
* The root of the checkout intentionally contains sibling `Ising4D/` and `scratch/` directories to preserve relative paths. `scratch/js-helpers` is a historical session utility copied separately, with environment-specific paths. [Freeze script](build/freeze.py) records the initial selection from the original workspace. It is provenance only. Do not run it on an existing checkout. [Archive catalogue script](build/archive_catalog.py) requires the original workspace and external reading cache.
* The original [render](../Ising4D/output/pdf/manuscript.pdf) predates the last source adjustment. [Freshly rebuilt render](verification/manuscript.pdf) is the preservation build from the frozen TeX. Both are 117 pages. The source determines the mathematical text. The final referee report remains incomplete.
* The GitHub repo is the durable project memory. No separate memory-writing capability was available. Compaction affected conversation context. The accessible user text and research reports were recovered through the conversation record and checked twice. Only recorded versions and logs can be restored. See [history](PROJECT_HISTORY.md).
* External full texts, scanned pages, OCR, downloaded third-party code and releases, library build products, HTML and API response caches are excluded. See [source catalogue](EXTERNAL_SOURCES.md), [retrieval requests](../scratch/search/search.log), [literature](../Ising4D/literature.md) and [references](../Ising4D/references.tex). The search log describes attempted requests. Do not replay it blindly. Compiled executables, Python caches, TeX intermediate files, routine build logs, unrelated information and authentication data are outside this snapshot. The archive is a source and evidence backup, not an offline mirror of external dependencies.

## LaTeX and indexes

The checkpoint used latexmk 4.86 with pdfLaTeX, Latin Modern and the packages in [manuscript.tex](../Ising4D/manuscript.tex). Build outside the frozen output directory. Run from the repository root.

```sh
mkdir -p .build/pdf
(cd Ising4D && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build/pdf manuscript.tex)
pdfinfo .build/pdf/manuscript.pdf
```

The fresh build succeeded. The final log had no reported unresolved references. [Indexing script](build/index_tex.py) parsed 44 named statements, 364 labels and 1,242 explicit reference occurrences. To refresh the two indexes after a future revision run `python3 context/build/index_tex.py .build/pdf/manuscript.aux`, inspect the changes and update the status register. Generated indexes describe file contents, not mathematical validity.

## Lean

Use the [root toolchain](../lean-toolchain) and [root Lake project](../lakefile.toml). The [root lockfile](../lake-manifest.json) pins mathlib itself and every dependency. The old [manifest](build/lake-manifest.json) supplies only the dependencies of mathlib. The [preservation log](verification/lean.txt), [pinned record](../scratch/tools/pinned.json), [old direct checker](build/check_declarations.py) and [old environment](../scratch/tools/env.sh) are historical. The v4.37.0 record in `scratch/tools/` is exploratory.

With the official Lean 4.19.0 distribution selected through elan or on PATH and Python 3.10 or later, run from the root of a fresh case-sensitive checkout.

```sh
lean --version
lake build
python3 context/build/audit.py --baseline --trust-zero
python3 context/build/audit.py --trust-zero
```

The first build can fetch the pinned sources and build from source. If binary caches are available, `lake exe cache get` is optional before `lake build`. No separate `LEAN_PATH`, historical workspace or changes in a dependency are required. Avoid updating the lockfile to perform a routine build. Add each new file to [the umbrella](../Ising4D.lean), run `python3 context/build/audit.py --trust-zero --write`, inspect changed types and update the [paper mapping](PAPER_TO_LEAN.md).

[Reproduction record](verification/lean-resume.md) documents the actual commands, dependency revisions and failures. The baseline mode checks the frozen hashes of the five original files, builds just those modules and queries them afresh. Full mode builds the umbrella and checks that the project module set agrees with all files in `Ising4D/formal/`, then compares its newly rendered declarations to the [inventory](LEAN_DECLARATIONS.md). The [driver](build/audit.py) invokes the [environment traversal](build/Inventory.lean) and generates individual `#check @name` and `#print axioms` commands for public theorems and proof fields. Its trust option applies to the import for the joint traversal. This uses the Lean toolchain and does not independently certify Lean or any mathematical interpretation of a parameter.

During concurrent work `--indexed` checks that tracked Lean sources and the umbrella agree with the Git index, uses the indexed module list, and rejects imports outside that list. This allows other drafts to stay untracked during an audit. Omit this flag for the ordinary whole-checkout test. For reproducibility perform the same check after a fresh checkout of the commit. The driver batches the individual queries in groups of 256 and requests a 64 MiB Lean stack for the inspection commands.

For faster iteration, `python3 -B context/build/audit.py --trust-zero --shared-axioms` still runs every `#check` and the official joint axiom traversal. It computes each transitive axiom set by traversing the same dependencies in reverse from each axiom, cross-checking one of every 64 with `#print axioms`. See [the implementation](build/Inventory.lean) and [validation record](verification/lean-resume.md). Omit `--shared-axioms` for the default full comparison to Lean's individual axiom command. The inventories have the same format. All printed types need interpretation against the definitions and fields in the source.

## Existing experiments

The environment had Python 3.12.14, NumPy 2.3.5, lxml 6.1.1 for extraction utilities, and GNU g++ 14.2.0. The finite tests use local imports. Typical invocations below are for a later research session. No new mathematical experiments were run for the checkpoint.

```sh
mkdir -p .build
(cd Ising4D/checks && python3 exact_clocks.py && python3 marked_currents.py)
(cd Ising4D/checks && python3 mergers.py && python3 fields.py && python3 folds_and_layers.py)
(cd Ising4D/checks && python3 disjoint.py && python3 sharp_chain.py ../../scratch/chain3.log)
g++ -std=c++17 -O2 Ising4D/checks/allcolours.cpp -o .build/allcolours
```

Inspect the scripts and [failure register](FAILED_APPROACHES.md) before interpreting an output. Exploration scripts can be stochastic, resource intensive or designed to exit on a counterexample. Archived logs came from successive versions. A trial output is evidence about that particular run.

## Replaying the physical conclusion

After `lake build` run the following at the repository root.

```sh
lake env lean -s65536 --trust=0 context/build/CheckMain.lean
lake env lean -s65536 --run context/build/Replay.lean Ising4D.formal.Main
python3 -B context/build/rebuild.py --direct-audit
```

[CheckMain](build/CheckMain.lean) prints theorem types and proves a ratio limit after expanding the susceptibility. [Replay](build/Replay.lean) reconstructs the kernel declarations needed by every safe project declaration in the import, including library dependencies. Use `Ising4D` for the entire umbrella instead. [The isolated rebuild](build/rebuild.py) requires a Python with `tarfile` data filtering (tested with 3.12), a local Git checkout and the pinned packages already present. It uses `HEAD`, or with `--indexed` the Git index. It extracts only the Lean project and checking files into a fresh directory under `.build/`, verifies library revisions and tracked cleanliness, shares the pinned packages, clears inherited Lean paths and starts with no local project objects. It builds every module, runs the theorem inspection and replay of `Main`, then with `--direct-audit` recomputes every public theorem and proof field's axiom dependencies by the individual Lean command. Logs are in the fresh directory. This does not overwrite an existing checkout. See the [record](verification/lean-resume.md) for the scope of each run.
