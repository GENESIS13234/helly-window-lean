"""Check the local edition and replay finite experiments. Python 3.10+, stdlib."""
from pathlib import Path
from urllib.parse import unquote, urlsplit
import re
import subprocess
import sys
import difflib

ROOT = Path(__file__).resolve().parents[2]


def require(condition, problem):
    if not condition:
        raise SystemExit(problem)


def local_links():
    count = 0
    for page in sorted(ROOT.rglob("*.md")):
        if ".git" in page.parts or ".lake" in page.parts:
            continue
        text = page.read_text(encoding="utf-8")
        for ref in re.findall(r"\]\(([^)]+)\)", text):
            url = urlsplit(ref)
            if url.scheme or url.netloc:
                continue
            target = (page.parent / unquote(url.path)).resolve() if url.path else page
            require(target.is_relative_to(ROOT) and target.exists(),
                    f"{page.name} has a missing or external target {ref}")
            if target.suffix == ".lean" and re.fullmatch(r"L[1-9][0-9]*", url.fragment):
                require(int(url.fragment[1:]) <= len(target.read_text(encoding="utf-8").splitlines()),
                        f"Line outside {ref}")
            elif url.fragment:
                s = target.read_text(encoding="utf-8")
                headings = re.findall(r"^#+\s+(.+)$", s, re.MULTILINE)
                anchors = {h.strip().lower().replace(" ", "-") for h in headings}
                anchors.update(re.findall(r'<a (?:name|id)="([^"]+)"', s))
                require(url.fragment in anchors, f"Missing anchor in {ref}")
            count += 1
    print(f"{count} local Markdown links resolve.")


def check_paper(paper):
    for rel in ("paper.pdf", "README.md", "build/main.tex", "verification/data/expected.txt"):
        require((paper / rel).is_file(), f"Missing {paper.name}/{rel}")
    src = (paper / "build/main.tex").read_text(encoding="utf-8")
    readme = (paper / "README.md").read_text(encoding="utf-8")
    title = re.search(r"\\title\[[^\]]+\]\{(.+)\}", src)
    require(title and readme.startswith(f"# [{title[1]}](paper.pdf)"), "Title mismatch")
    require("@misc{AV:" + paper.name + "," in readme, "Citation ID mismatch")
    files = sorted((paper / "verification/code").glob("*.py"))
    expected = {"window", "geometry", "occupancy"} if "sharp-transition" in paper.name else {"threshold"}
    require({f.stem for f in files} == expected, f"Incorrect checker set for {paper.name}")
    for program in files:
        run = subprocess.run([sys.executable, "-I", "-B", "-S", str(program)],
                             cwd=paper, capture_output=True, encoding="utf-8", timeout=180)
        if run.returncode:
            raise SystemExit(run.stdout + run.stderr)
        key = program.stem if program.stem in {"geometry","occupancy"} else "expected"
        baseline = (paper / "verification/data" / (key + ".txt")).read_text(encoding="utf-8")
        require(run.stdout.splitlines() == baseline.splitlines(),
                "\n".join(difflib.unified_diff(baseline.splitlines(), run.stdout.splitlines(),
                                              fromfile="recorded", tofile="observed", lineterm="")))
        print(f"{program.name} matched all {len(baseline.splitlines())} lines.")


def main():
    require(sys.version_info >= (3, 10), "Python 3.10+ is required.")
    local_links()
    for pdf in sorted(ROOT.rglob("*.pdf")):
        if ".lake" in pdf.parts:
            continue
        data = pdf.read_bytes()
        require(data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF"),
                f"Missing PDF header or trailer in {pdf}")
    for rel in ("overview.pdf", "reasoning_traces/random-tverberg-partitions.pdf"):
        require((ROOT / rel).is_file(), f"Missing {rel}")
    papers = sorted(p for p in (ROOT / "preprints").iterdir() if p.is_dir())
    require(len(papers) == 2, "The December 31 edition lists exactly two papers.")
    for paper in papers:
        check_paper(paper)
    print("All four finite checks passed. General theorems are outside the scope of this run.")


if __name__ == "__main__":
    main()
