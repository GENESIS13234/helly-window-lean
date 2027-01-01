"""Build all solution modules, check exact axiom reports and finite semantics."""
import argparse
import difflib
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--replay", action="store_true", help="replay each solution module using Lean's kernel")
parser.add_argument("--comparator", action="store_true", help="run the external Comparator configuration")
args = parser.parse_args()
subprocess.run(["lake", "build", "Vale"], cwd=root, check=True)
out = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=root, check=True,
                     stdout=subprocess.PIPE, encoding="utf-8").stdout.splitlines()
expect = (root / "audit" / "axioms.txt").read_text(encoding="utf-8").splitlines()
if out != expect or len(out) != 72 or any("sorryAx" in line for line in out):
    raise SystemExit("Unexpected axioms or audit output\n" +
                     "\n".join(difflib.unified_diff(expect, out)))
print(*out, sep="\n", flush=True)
for file in sorted((root / "Tests").glob("*.lean")):
    subprocess.run(["lake", "env", "lean", str(file)], cwd=root, check=True)
if args.replay:
    for file in sorted((root / "Vale").glob("*.lean")):
        subprocess.run(["lake", "env", "leanchecker", "-v", "Vale." + file.stem], cwd=root, check=True)
if args.comparator:
    subprocess.run(["lake", "env", "comparator", "ComparatorChallenges/MainWindow.json"],
                   cwd=root, check=True)
