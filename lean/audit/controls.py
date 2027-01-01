"""Reject only the designated type errors, never an unrelated build failure."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent.parent
for name, expected in (("CapScope", "CBadCapScope.WindowTheorem3Target"),
                       ("Coefficient", "CBadCoefficient.WindowTheorem1Target"),
                       ("Deletion", "CBadDeletion.WindowFail")):
    filename = f"MustReject{name}.lean"
    path = Path("audit", "negative-controls", filename)
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=root,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8")
    errors = [x for x in result.stdout.splitlines() if "error:" in x]
    if (result.returncode != 1 or len(errors) != 1 or expected not in result.stdout
            or not re.search(re.escape(filename) + r":113:\d+: error: Type mismatch", errors[0])):
        raise SystemExit(f"Unexpected result for {name}\n{result.stdout}")
    print(f"{name} rejected at the expected comparison")
