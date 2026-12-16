"""Build the Lake project, check coverage, and inspect its kernel declarations.

Run at the repository root. No third-party Python packages are needed.
--baseline checks only the five frozen modules against the original manifest.
--indexed checks the exact Git index during development, excluding untracked drafts.
--shared-axioms reuses the project-wide graph for all but a sample of direct checks.
--write updates the current declaration inventory, or a temporary baseline copy.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

BASE = {"Flow", "Overlap", "Residual", "Switch", "Transfer"}
FORMAL = Path("Ising4D/formal")
INVENTORY = Path("context/build/Inventory.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(*cmd):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(f"{cmd[0]} exited {p.returncode}")
    return p.stdout


def query(tmp, text, trust=False):
    source = tmp / "Audit.lean"
    source.write_text(text)
    flag = ["--trust=0"] if trust else []
    return run("lake", "env", "lean", "-s65536", *flag, source)


def sources(baseline, indexed=False):
    paths = {p for p in FORMAL.rglob("*.lean")}
    if indexed:
        run("git", "diff", "--exit-code", "--", "Ising4D.lean", FORMAL)
        tracked = run("git", "ls-files", "-z", "--", FORMAL).split("\0")
        paths = {Path(x) for x in tracked if x.endswith(".lean")}
        print(f"Checking {len(paths)} indexed sources and the indexed umbrella", flush=True)
    if baseline:
        paths = {FORMAL / f"{name}.lean" for name in BASE}
        manifest = Path("context/SNAPSHOT.sha256").read_text().splitlines()
        hashes = {Path(f): h for h, f in (line.split(maxsplit=1) for line in manifest)}
        for p in paths:
            require(sha256(p.read_bytes()).hexdigest() == hashes[p], f"changed {p}")
    return {".".join(p.with_suffix("").parts): p for p in paths}


def collect(tmp, files, baseline, trust):
    imports = ("\n".join("import " + m for m in sorted(files))
               if baseline else "import Ising4D")
    script = INVENTORY.read_text().replace("import Ising4D\n", imports + "\n", 1)
    output = query(tmp, script, trust=trust)
    modules, info, union = set(), [], None
    by_name = {}
    for item in output.splitlines():
        match item.split("\t"):
            case ["M", module]:
                modules.add(module)
            case [("T" | "P") as kind, module, name, line]:
                require(module in files, f"theorem in unlisted module {module}")
                info.append((module, int(line), name, kind))
            case ["D", name, axioms]:
                require(name not in by_name and re.fullmatch(r"\[[\w., ]*\]", axioms),
                        f"malformed axiom list for {name}")
                by_name[name] = axioms
            case ["A", n, axioms]:
                union = (int(n), axioms)
    expected = set(files) if baseline else set(files) | {"Ising4D"}
    require(modules == expected, f"Lake coverage mismatch: {modules ^ expected}")
    require(union and info, f"no environment inventory\n{output}")
    require(len(set(x[2] for x in info)) == len(info), "duplicate declaration")
    projections = sum(k == "P" for *_, k in info)
    if baseline:
        require(len(info) - projections == 50 and projections == 10,
                f"unexpected baseline count {len(info)} with {projections} projections")
    print(f"{len(files)} modules, {len(info)-projections} public theorems, {projections} proof fields, "
          f"{union[0]} declarations in kernel traversal, axioms {union[1]}", flush=True)
    require({x[2] for x in info} == set(by_name), "incomplete shared axiom inventory")
    return imports, sorted(info), union, by_name


def signatures(tmp, imports, info, by_name, shared):
    header = [imports, 'set_option pp.fullNames true',
              'set_option pp.proofs false', 'set_option format.width 110']
    counts, blocks = Counter(), {}
    # Each axiom line ends a record. This avoids compiling a fresh #eval
    # command per label, and bounds the interpreter's stack and memory use.
    marker = re.compile(r"^'(\S+)' (?:depends on axioms: \[([^\]]*)\]|"
                        r"does not depend on any axioms)$", re.M)
    size = 512 if shared else 256
    direct = 0
    for offset in range(0, len(info), size):
        batch = info[offset:offset + size]
        commands = list(header)
        for idx, (_, _, name, _) in enumerate(batch):
            commands.append(f"#check @{name}")
            if not shared or idx % 64 == 0:
                commands.append(f"#print axioms {name}")
                direct += 1
            else:
                commands.append(f'#print "END_TYPE {name}"')
        output = query(tmp, "\n".join(commands) + "\n")
        if shared:
            def shared_line(match):
                name = match[1]
                ax = by_name[name]
                if ax == "[]":
                    return f"'{name}' does not depend on any axioms"
                return f"'{name}' depends on axioms: {ax}"

            # Use a unique identifier for each sentinel when printing types.
            output = re.sub(r"^END_TYPE (\S+)$", shared_line, output, flags=re.M)
        tails = list(marker.finditer(output))
        require(len(tails) == len(batch), f"missing individual checks at {offset}")
        start = 0
        for (_, _, name, kind), tail in zip(batch, tails):
            body = output[start:tail.end()].strip()
            start = tail.end()
            require(tail[1] == name and name in body.splitlines()[0],
                    f"bad type or axiom record for {name}\n{body[-300:]}")
            require((tail[2] or "") == by_name[name][1:-1],
                    f"dependency traversal mismatch for {name}")
            axioms = tuple((tail[2] or "").replace(",", " ").split())
            require(set(axioms) <= ALLOWED, f"unexpected axioms {name} {axioms}")
            counts[kind, axioms] += 1
            blocks[name] = body
        require(not output[start:].strip(), f"unexpected trailing output at {offset}")
        print(f"  Checked {len(blocks)} of {len(info)} types and axiom lists", flush=True)
    print(f"  Cross-checked {direct} dependency lists with #print axioms", flush=True)
    for (kind, axioms), count in sorted(counts.items()):
        print(f"  {count} {kind} declarations with {', '.join(axioms) or 'no axioms'}")
    return blocks


def render(files, info, union, blocks):
    projections = sum(k == "P" for *_, k in info)
    lines = ["# Formal theorem inventory", "",
             "Generated by `python3 context/build/audit.py --write`. "
             "See the [paper correspondence](PAPER_TO_LEAN.md) for the mathematical scope. "
             "Lean prints each public theorem with its leading arguments and transitive axioms. "
             "A hypothesis inside a parameter, definition or structure still has to be proved "
             "in the intended application.", "",
             f"The imported project contains {len(files)} formal modules and {len(info)-projections} "
             f"public theorems plus {projections} generated proof-field projections.  A joint traversal of {union[0]} safe "
             f"kernel declarations, including private helpers and definitions, found "
             f"`{union[1]}`. Compiler-only unsafe helpers are excluded.", ""]
    for module, p in sorted(files.items()):
        entries = [(i, name, kind) for m, i, name, kind in info if module == m]
        lines += ["## " + p.name, "", f"[{len(entries)} entries](../{p})", ""]
        for i, name, kind in entries:
            tag = " · field projection" if kind == "P" else ""
            lines += [f"### [`{name}`](../{p}#L{i}){tag}", "", "```lean", blocks[name], "```", ""]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--indexed", action="store_true",
                    help="check the indexed formal sources and umbrella during development")
    ap.add_argument("--shared-axioms", action="store_true",
                    help="check all types and full dependency graph, sample #print axioms")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--trust-zero", action="store_true",
                    help="also request Lean --trust=0 when importing for the joint audit")
    args = ap.parse_args()
    files = sources(args.baseline, args.indexed)
    targets = sorted(files) if args.baseline else ["Ising4D"]
    print(run("lake", "env", "lean", "--version").strip(), flush=True)
    build = run("lake", "build", *targets)
    require("declaration uses 'sorry'" not in build, "unfinished proof reported by Lean")
    print("lake build passed", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        imports, info, union, by_name = collect(Path(tmp), files, args.baseline, args.trust_zero)
        blocks = signatures(Path(tmp), imports, info, by_name, args.shared_axioms)
    output = render(files, info, union, blocks)
    path = Path(".build/baseline.md" if args.baseline else "context/LEAN_DECLARATIONS.md")
    if args.write:
        path.parent.mkdir(exist_ok=True)
        path.write_text(output)
        print(f"Wrote {path}")
    elif not args.baseline:
        require(output == path.read_text(), "stale declaration inventory, rerun with --write")


if __name__ == "__main__":
    main()
