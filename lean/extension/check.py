"""Strict source build and canonical kernel replay for the extension.

Run with the pinned base already built: lake env python3 extension/check.py.
Use --imports to list the extra Mathlib cache roots.
"""
from pathlib import Path
import concurrent.futures as cf
import hashlib
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
FILES = {str(p.relative_to(SRC).with_suffix("")).replace("/", "."): p
         for p in SRC.rglob("*.lean")}
IMPORTS = {name: set(re.findall(r"(?m)^import\s+([\w.]+)", p.read_text()))
           for name, p in FILES.items()}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def hashes():
    entries = {}
    for line in (ROOT / "SOURCE_SHA256SUMS").read_text().splitlines():
        digest, rel = line.split(maxsplit=1)
        entries[rel] = digest
    sources = {str(p.relative_to(ROOT)) for p in FILES.values()}
    if set(entries) != sources:
        raise SystemExit("Source manifest does not match the source set")
    for rel, digest in entries.items():
        if hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source hash mismatch: {rel}")
    print(f"{len(entries)} source hashes verified", flush=True)

def run(argv, env):
    result = subprocess.run(argv, cwd=SRC, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{argv}: exit {result.returncode}\n{result.stdout}")
    for names in re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout):
        if set(names.split(", ")) - ALLOWED - {""}:
            raise RuntimeError(f"Unexpected axiom: {names}")
    return result.stdout

def main():
    if sys.argv[1:] == ["--imports"]:
        print(" ".join(sorted({i for im in IMPORTS.values() for i in im
                                if i.startswith("Mathlib.")})))
        return
    hashes()
    if sys.argv[1:] == ["--hashes"]:
        return
    if sys.argv[1:]:
        raise SystemExit("Use --imports, --hashes or no arguments")
    deps = {m: im & FILES.keys() for m, im in IMPORTS.items()}
    done, pending, active = set(), set(FILES), {}
    with tempfile.TemporaryDirectory(prefix="helly-extension-") as tmp:
        env = os.environ.copy()
        # Lean resolves a namespace at the first matching search root. The
        # extension adds modules under Vale, so expose the pinned base's
        # compiled Vale modules in that same fresh namespace.
        for entry in env.get("LEAN_PATH", "").split(os.pathsep):
            source = Path(entry) / "Vale"
            if not (source / "NonShatter.olean").is_file():
                continue
            target = Path(tmp) / "Vale"
            target.mkdir()
            for artifact in source.rglob("*"):
                if not artifact.is_file():
                    continue
                rel = artifact.relative_to(source)
                module = "Vale." + str(rel).split(".olean")[0].split(".ilean")[0].replace("/", ".")
                if module in FILES:
                    raise RuntimeError(f"Extension object already present in base: {module}")
                link = target / rel
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(artifact.resolve())
            break
        else:
            raise RuntimeError("Pinned Vale base not built. Run lake build Vale, then lake env python3 extension/check.py.")
        env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")
        def check(m):
            obj = Path(tmp).joinpath(*m.split(".")).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            run(["lean", "-j2", "-DautoImplicit=false", "-o", str(obj), str(FILES[m])], env)
            run(["leanchecker", "-v", m], env)
            print(f"{m}: strict build and kernel replay PASS", flush=True)
        workers = min(4, os.cpu_count() or 1)
        with cf.ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or active:
                ready = sorted(m for m in pending if deps[m] <= done)
                for m in ready[:max(0, workers-len(active))]:
                    pending.remove(m)
                    active[pool.submit(check, m)] = m
                if not active:
                    raise RuntimeError(f"Import cycle: {pending}")
                finished, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
                for f in finished:
                    m = active.pop(f)
                    f.result()
                    done.add(m)
        print(f"{len(done)}/{len(FILES)} extension modules passed", flush=True)

if __name__ == "__main__":
    main()
