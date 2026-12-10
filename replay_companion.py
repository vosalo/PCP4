#!/usr/bin/env python3
"""Replay the required part of Halava's pinned companion with narrow imports.

Run lake exe cache get in the published companion first. This replay creates
a separate scratch copy. It changes only umbrella import lines, never proof
or declaration bodies. The official unmodified Lake build is also supported
by check.sh.
"""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import time

BASE = """\
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
"""
FIN = """\
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Fin
"""
EXTRA = {
    "Section2BinaryDecoder.lean": FIN,
    "Simulation.lean": "import Mathlib.Data.Nat.Log\n",
    "Section2Structural.lean": "import Mathlib.Logic.Equiv.Fin.Basic\n",
    "PCP5Unconditional.lean": "import Mathlib.Data.Fintype.Option\nimport Mathlib.Basic.Finite.Prod\n",
}
TARGETS = (
    "Pcp5Lean.PCP5Unconditional",
    "Pcp5Lean.PCP5TrackComputable",
    "Pcp5Lean.PCP5SourceSeedComputable",
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("companion", type=Path)
    parser.add_argument("work", type=Path, help="a new, empty build directory")
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"))
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    original = args.companion.resolve(strict=True)
    work = args.work.resolve()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if work.exists() and any(work.iterdir()):
        parser.error("build directory must be empty")
    lean_path = shutil.which(args.lean)
    if lean_path is None:
        parser.error("Lean was not found")
    lean = Path(lean_path).absolute()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.35.0,"):
        parser.error("the pinned companion requires Lean 4.35.0")
    libs = sorted(p / ".lake/build/lib/lean" for p in (original / ".lake/packages").iterdir()
                  if (p / ".lake/build/lib/lean").is_dir())
    if not any((p / "Mathlib" / "Computability" / "Reduce.olean").is_file() for p in libs):
        parser.error("Mathlib cache is missing. Run lake exe cache get in the companion.")
    src, out = work / "src", work / "lib"
    (src / "Pcp5Lean").mkdir(parents=True)
    shutil.copyfile(original / "lean-toolchain", src / "lean-toolchain")
    out.mkdir()
    original_sources = original / "Pcp5Lean"
    for file in original_sources.glob("*.lean"):
        data = file.read_bytes()
        header = b"import Mathlib\n"
        if data.startswith(header):
            data = (EXTRA.get(file.name, "") + BASE).encode() + data[len(header):]
        elif file.name == "PCP5Unconditional.lean":
            first, separator, rest = data.partition(b"\n")
            data = first + separator + EXTRA[file.name].encode() + rest
        elif file.name in EXTRA:
            data = EXTRA[file.name].encode() + data
        (src / "Pcp5Lean" / file.name).write_bytes(data)
    search = os.pathsep.join(map(str, [out, *libs]))
    env = dict(os.environ, LEAN_PATH=search)
    modules = {}

    def add(module):
        if module not in modules:
            path = src.joinpath(*module.split(".")).with_suffix(".lean")
            deps = set(re.findall(r"^import (Pcp5Lean\.[\w.]+)", path.read_text(), re.M))
            modules[module] = (path, deps)
            for dep in deps:
                add(dep)

    for target in TARGETS:
        add(target)

    def build(module):
        path = modules[module][0]
        dest = out.joinpath(*module.split(".")).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        result = subprocess.run(
            [lean, "-j1", f"--root={src}", "-Dpp.unicode.fun=true",
             "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3", "-o", dest, path],
            cwd=src, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        return result, time.monotonic() - start

    ready, pending, running = set(), set(modules), {}
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while pending or running:
            for name in sorted(pending):
                if len(running) >= args.jobs:
                    break
                if modules[name][1] <= ready:
                    pending.remove(name)
                    running[executor.submit(build, name)] = name
            if not running:
                raise RuntimeError(f"Unresolved imports: {sorted(pending)}")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in finished:
                name = running.pop(job)
                result, elapsed = job.result()
                if result.returncode:
                    print(f"FAILED {name}\n{result.stdout}", file=sys.stderr)
                    return result.returncode
                print(f"Built {name} ({elapsed:.1f}s)", flush=True)
                ready.add(name)

    (work / "lean-path.txt").write_text(search + "\n")
    print(f"Verified the {len(ready)} required companion modules.")
    print(f"Use PCP5_LEAN_PATH from {work / 'lean-path.txt'} with check.sh.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
