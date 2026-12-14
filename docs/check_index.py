"""Check the inventory against the audited TeX revision and the Lean axiom list."""

from collections import Counter
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REVISION = "243e21456a1076525fab786e2dc4526dd2b1b53220659e6ecdc62b4ebad283b1"


def check(tex, index, audit, main, family, routes):
    # The manuscript consistently labels its theorem environments on the opening line.
    environments = re.findall(
        r"^\\begin\{(?:mainthm|theorem|proposition|corollary)\}(.*)$", tex, re.M
    )
    labels = []
    for line in environments:
        match = re.search(r"\\label\{([^}]+)\}", line)
        if not match:
            raise SystemExit(f"Unlabelled statement: {line}")
        labels.append(match[1])
    rows = re.findall(r"^\| `([^ ]+)` \| `([^ ]+)` \|", index, re.M)
    if not labels or Counter(labels) != Counter(label for label, _ in rows):
        raise SystemExit("Manuscript labels and index rows differ")
    if len(set(labels)) != len(labels):
        raise SystemExit("Duplicate manuscript labels")
    names = set(re.findall(r"^#print axioms LiYau\.(\S+)", audit, re.M))
    statements = set(re.findall(r"^theorem (\S+)", main, re.M))
    statements.update(re.findall(r"^theorem (\S+)", family.split("namespace Main\n", 1)[1], re.M))
    targets = {name for _, name in rows} | {"Main." + name for name in statements}
    if not statements or targets - names:
        raise SystemExit(f"Check named axiom coverage: {sorted(targets - names)}")
    protected = set(re.findall(r"`LiYau\.([\w.]+)", routes))
    if targets - protected:
        raise SystemExit(f"Missing proof route checks: {sorted(targets - protected)}")
    if hashlib.sha256(tex.encode()).hexdigest() != REVISION:
        raise SystemExit("The manuscript changed. Review the comparison before updating REVISION.")
    print(f"Checked {len(rows)} indexed results and {len(statements)} main statements.")


if __name__ == "__main__":
    check(*[(ROOT / name).read_text(encoding="utf-8") for name in (
        "tex version/Li_Yau_formalized.tex", "docs/MANUSCRIPT.md",
        "LiYau/Axioms.lean", "LiYau/MainTheorems.lean",
        "LiYau/AcrossSpaces.lean", "tools/CheckRoutes.lean"
    )])
