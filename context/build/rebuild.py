"""Build a Git snapshot with no existing Ising4D objects.

Run at the repository root, after fetching the pinned dependencies. Reuse
only the verified dependency directories in .lake/packages. Keep logs,
an exact copy of the Lean sources, and all outputs in a fresh ignored
.build directory. The default snapshot is HEAD. Use --indexed during work.
"""
import argparse
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import time


def read(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(at, log, *cmd):
    start = time.monotonic()
    print(f"Running {' '.join(cmd)} in {at}, log {log}", flush=True)
    with (at / log).open("w") as out:
        p = subprocess.run(cmd, cwd=at, stdout=out, stderr=subprocess.STDOUT)
    seconds = time.monotonic() - start
    s = (at / log).read_text(errors="replace")
    print("\n".join(s.splitlines()[-8:]), flush=True)
    check(p.returncode == 0, f"{log} failed with code {p.returncode}")
    for forbidden in ("PANIC", "declaration uses 'sorry'", "uncaught exception"):
        check(forbidden not in s, f"unexpected diagnostic in {log}: {forbidden}")
    print(f"{log} passed in {seconds:.1f}s", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--indexed", action="store_true")
    ap.add_argument("--direct-audit", action="store_true",
                    help="also compare the full inventory with individual #print axioms calls")
    args = ap.parse_args()
    top = Path(read("git", "rev-parse", "--show-toplevel"))
    check(Path.cwd().resolve() == top.resolve(), "run this from the repository root")
    tree = (read("git", "write-tree") if args.indexed
            else read("git", "rev-parse", "HEAD^{tree}"))
    print(f"Building git tree {tree}", flush=True)
    (top / ".build").mkdir(exist_ok=True)
    dest = Path(tempfile.mkdtemp(prefix=f"clean-{tree[:8]}-", dir=top / ".build"))
    print(dest, flush=True)
    selected = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Ising4D.lean",
                "Ising4D/formal", "context/LEAN_DECLARATIONS.md", "context/build/audit.py",
                "context/build/Inventory.lean", "context/build/CheckMain.lean",
                "context/build/Replay.lean"]
    data = subprocess.check_output(["git", "archive", "--format=tar", tree, "--", *selected])
    with tarfile.open(fileobj=io.BytesIO(data)) as tf:
        tf.extractall(dest, filter="data")
    libs = top / ".lake" / "packages"
    for entry in json.loads((dest / "lake-manifest.json").read_text())["packages"]:
        p = libs / entry["name"]
        check(p.is_dir(), f"missing library {p}")
        check(read("git", "-C", p, "rev-parse", "HEAD") == entry["rev"], f"changed pin {p}")
        check(not read("git", "-C", p, "status", "--porcelain", "-uno"), f"edited {p}")
        print(f"{p.name} {entry['rev']}", flush=True)
    (dest / ".lake").mkdir()
    (dest / ".lake" / "packages").symlink_to(libs, target_is_directory=True)
    env = ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_HOME_OVERRIDE")
    for key in env:
        os.environ.pop(key, None)
    check(not (dest / ".lake" / "build").exists(), "object directory already exists")
    run(dest, "version.log", "lake", "env", "lean", "--version")
    check("version 4.19.0," in (dest / "version.log").read_text(), "need Lean 4.19.0")
    run(dest, "build.log", "lake", "build")
    run(dest, "types.log", "lake", "env", "lean", "-s65536", "--trust=0", "context/build/CheckMain.lean")
    run(dest, "replay.log", "lake", "env", "lean", "-s65536", "--run", "context/build/Replay.lean",
        "Ising4D.formal.Main")
    if args.direct_audit:
        run(dest, "direct.log", sys.executable, "-B", "context/build/audit.py", "--trust-zero")
    print(f"Rebuild passed for tree {tree}", flush=True)


if __name__ == "__main__":
    main()
