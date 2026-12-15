"""Check the reviewed paper, Lean source links and named proof checks without building Lean."""

from collections import Counter
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "tex version/Li_Yau_formalized"
TEX_SHA256 = "3dfef30d04eb814ebbe71d77185ac7f0e63ca1f4abf522aca50740a87a132afe"
PDF_SHA256 = "488b53ce00ff927acc7691ce21340b9bda522f749192209694fb13e9e5d834ba"


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def paper_labels(tex):
    """Follow this manuscript's section, shared theorem and separate A–E counters."""
    shared = set(re.findall(r"\\newtheorem\{(\w+)\}\[theorem\]", tex))
    section = counter = letters = 0
    for line in tex.splitlines():
        if line.startswith(r"\section{"):
            section += 1
            counter = 0
        env = re.match(r"\\begin\{(\w+)\}", line)
        if not env:
            continue
        kind = env[1]
        if kind == "mainthm":
            number = chr(ord("A") + letters)
            letters += 1
        elif kind == "theorem" or kind in shared:
            counter += 1
            number = f"{section}.{counter}"
        else:
            continue
        if kind in {"mainthm", "theorem", "proposition", "corollary"}:
            match = re.search(r"\\label\{([^}]+)\}", line)
            if not match:
                raise SystemExit(f"Unlabelled statement: {line}")
            yield number, match[1]


def main_theorems(source):
    block = re.search(r"^namespace Main\n(.*?)^end Main$", source, re.M | re.S)
    if not block:
        raise SystemExit("Missing namespace Main in the release sources")
    return {"Main." + name for name in re.findall(r"^theorem (\S+)", block[1], re.M)}


def check(tex, index, audit, main, family, routes):
    labels = list(paper_labels(tex))
    rows = re.findall(
        r"^\| (\S+) \| `([^`]+)` \| \[`([\w.]+)`\]\(\.\./(LiYau/\w+\.lean)#L(\d+)\) \|",
        index, re.M,
    )
    if not labels or len({label for _, label in labels}) != len(labels):
        raise SystemExit("Missing or duplicate manuscript labels")
    if labels != [(number, label) for number, label, *_ in rows]:
        raise SystemExit("Check manuscript numbering, labels, order and Lean links in MANUSCRIPT.md")
    for _, label, name, source, line in rows:
        lines = read(source).splitlines()
        text = lines[int(line) - 1] if 1 <= int(line) <= len(lines) else ""
        decl = re.match(r"^(?:theorem|lemma) (\S+)", text)
        if not decl or not ("." + name).endswith("." + decl[1]):
            raise SystemExit(f"Stale link for {label}: expected {name} at {source}:{line}")

    # Lean also checks the links against the locations in the built library.
    pending = routes.partition("let primary : Array Name := #[")[2].partition("]")[0]
    primary = re.findall(r"^\s*`LiYau\.([\w.]+), -- (\S+)$", pending, re.M)
    if Counter(primary) != Counter((name, label) for _, label, name, *_ in rows):
        raise SystemExit("Manuscript label/declaration pairs differ from CheckRoutes.lean")
    statements = main_theorems(main) | main_theorems(family)
    required = routes.partition("let required : Array Name := #[")[2].partition("]")[0]
    if not statements or statements != set(re.findall(r"`LiYau\.([\w.]+)", required)):
        raise SystemExit("Check required main theorems in CheckRoutes.lean")
    names = re.findall(r"^#print axioms LiYau\.(\S+)", audit, re.M)
    if len(set(names)) != len(names):
        raise SystemExit("Duplicate #print axioms entries")
    missing = (statements | {name for name, _ in primary}) - set(names)
    if missing:
        raise SystemExit(f"Missing named axiom checks: {sorted(missing)}")
    if hashlib.sha256(tex.encode()).hexdigest() != TEX_SHA256:
        raise SystemExit("The manuscript changed. Review the comparison before updating its hash.")
    print(f"Checked {len(rows)} indexed results and {len(statements)} main statements.")


if __name__ == "__main__":
    if hashlib.sha256(PAPER.with_suffix(".pdf").read_bytes()).hexdigest() != PDF_SHA256:
        raise SystemExit("The bundled PDF changed. Verify it against the TeX before updating its hash.")
    check(PAPER.with_suffix(".tex").read_text(encoding="utf-8"), read("docs/MANUSCRIPT.md"),
          read("LiYau/Axioms.lean"), read("LiYau/MainTheorems.lean"),
          read("LiYau/AcrossSpaces.lean"), read("tools/CheckRoutes.lean"))
