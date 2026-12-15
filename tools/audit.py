"""Check the manuscript index, build LiYau, audit its proofs and run the examples."""

import argparse
import filecmp
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
TARGETS = {"main": "LiYau.Main", "paper": "LiYau.Paper", "full": "LiYau"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXAMPLES = ("LiYau/Basic.lean", "docs/ThreePages.lean",
            "tools/BakryPoincare.lean", "tools/CDAnalytic.lean")


def capture(args, env):
    result = subprocess.run(args, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout


def sources(scope="full"):
    files = {"LiYau": Path("LiYau.lean")}
    for path in sorted(Path("LiYau").rglob("*.lean")):
        files[".".join(path.with_suffix("").parts)] = path
    deps = {}
    for name, path in files.items():
        deps[name] = set(re.findall(r"^(?:public )?import (LiYau(?:\.\w+)*)[ \t]*$",
                                    path.read_text(encoding="utf-8"), re.M))
        unknown = deps[name] - files.keys()
        if unknown:
            raise SystemExit(f"{path} imports missing modules: {sorted(unknown)}")
    # Basic is the standalone smoke test. Axioms is the other Lake target.
    missing = set(files) - deps["LiYau"] - {"LiYau", "LiYau.Basic", "LiYau.Axioms"}
    if missing:
        raise SystemExit(f"Missing library imports: {sorted(missing)}")
    order = list(TopologicalSorter(deps).static_order())
    selected = set(files) if scope == "full" else {TARGETS[scope]}
    for name in reversed(order):
        if name in selected:
            selected.update(deps[name])
    return {name: files[name] for name in order if name in selected}


def named_checks(output):
    expected = re.findall(r"^#print axioms (\S+)",
                          Path("LiYau/Axioms.lean").read_text(encoding="utf-8"), re.M)
    found = re.findall(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                       output, re.M)
    if not expected or sorted(expected) != sorted(name for name, _ in found):
        raise SystemExit(f"Named audit output mismatch ({len(found)} of {len(expected)} checks)")
    for name, axioms in found:
        unsupported = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if unsupported:
            raise SystemExit(f"Unexpected dependencies for {name}: {unsupported}")
    print(f"Verified {len(found)} named checks, {sum(not a for _, a in found)} axiom-free.")


def run_check(cmd, env, check, scope):
    # Keep the standalone checks usable with lake env lean. For a smaller build
    # only replace their first import, leaving the check itself unchanged.
    if scope == "full":
        subprocess.run([*cmd, check], env=env, check=True)
        return
    header, _, body = Path(check).read_text(encoding="utf-8").partition("\n")
    if header not in {"import LiYau", "import LiYau.Paper"}:
        raise SystemExit(f"Unexpected audit import in {check}: {header}")
    print(f"Checking {check} with {TARGETS[scope]}", flush=True)
    subprocess.run([*cmd, "--stdin"], env=env, check=True, text=True,
                   input=f"import {TARGETS[scope]}\n{body}")


def compare_statements(lake_env, rebuilt_env, target, scope="full"):
    outputs = [target / "lake.types", target / "rebuilt.types"]
    for env, path in zip((lake_env, rebuilt_env), outputs):
        run_check(["lean", "-j1", "--trust=0", "-DElab.async=false"],
                  dict(env, LIYAU_STATEMENTS=str(path)), "tools/RecordStatements.lean", scope)
    if not filecmp.cmp(*outputs, shallow=False):
        raise SystemExit("Named statements differ between Lake and trust-zero builds")
    print("All named statement encodings match across builds.")


def project_env(env, target):
    paths = env["LEAN_PATH"].split(os.pathsep)
    index = [Path(p).resolve() for p in paths].index((ROOT / ".lake/build/lib/lean").resolve())
    paths[index] = str(target)
    return dict(env, LEAN_PATH=os.pathsep.join(paths))


def rebuild(files, lake_env, target, scope="full"):
    env = project_env(lake_env, target)
    cmd = ["lean", "-j1", "--trust=0", "-DElab.async=false",
           "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    for i, (name, path) in enumerate(files.items(), 1):
        output = target / path.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        print(f"[{i}/{len(files)}] {name}", flush=True)
        log = capture([*cmd, "-o", output, path], env)
        if name == "LiYau.Axioms":
            named_checks(log)
    check_library(cmd, env, scope)
    compare_statements(lake_env, env, target, scope)


def check_library(cmd, env, scope="full"):
    for check in ("tools/CheckAxioms.lean", "tools/CheckRoutes.lean"):
        run_check(cmd, env, check, scope)
    print("Checking tools/CheckDomains.lean", flush=True)
    subprocess.run([*cmd, "-DwarningAsError=true", "tools/CheckDomains.lean"], env=env, check=True)


def replay(files, env, scope="full"):
    if scope != "full":
        # leanchecker selects every module with the given prefix. Expose just
        # this scope, even if the checkout already has products of a full build.
        with TemporaryDirectory(prefix="liyau-replay-", dir=ROOT / ".lake/build") as tmp:
            root = Path(tmp).resolve()
            for source in files.values():
                (root / source).parent.mkdir(exist_ok=True, parents=True)
                for suffix in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
                    path = source.with_suffix(suffix)
                    product = ROOT / ".lake/build/lib/lean" / path
                    if product.is_file():
                        os.link(product, root / path)
            replay(files, project_env(env, root))
        return
    prefix = Path(capture(["lean", "--print-prefix"], env).strip())
    checker = prefix / "bin/leanchecker-paranoid"
    log = capture([checker, "-v", "LiYau"], env)
    print(log, end="", flush=True)
    checked = set(re.findall(r"^replaying (\S+)", log, re.M))
    missing = set(files) - checked - {"LiYau.Basic"}
    if missing:
        raise SystemExit(f"Missing from kernel replay: {sorted(missing)}")
    print(f"Kernel replay succeeded for {len(checked)} modules.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=TARGETS, default="full",
                        help="verify the main statements, the indexed paper, or the full library")
    parser.add_argument("--list-modules", action="store_true",
                        help="print the selected project modules in build order and exit")
    parser.add_argument("--trust-zero", action="store_true",
                        help="also compile the selected files into a temporary directory with --trust=0")
    parser.add_argument("--replay", action="store_true",
                        help="also replay the Lake-built project modules against their imports")
    args = parser.parse_args()
    os.chdir(ROOT)
    files = sources(args.scope)
    if args.list_modules:
        print(*files, sep="\n")
        return
    subprocess.run([sys.executable, "docs/check_index.py"], check=True)
    targets = [TARGETS[args.scope]]
    if args.scope == "full":
        targets.append("LiYau.Axioms")
    print(f"Checked imports for {len(files)} source files. Building {' and '.join(targets)}.",
          flush=True)
    # Stream Lake's progress during a cold build. Use a single thread for the checks.
    subprocess.run(["lake", "build", *targets], check=True)
    lean_path = capture(["lake", "env", "printenv", "LEAN_PATH"], os.environ).strip()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=lean_path)
    if args.scope == "full":
        named_checks(capture(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                              "LiYau/Axioms.lean"], env))
    check_library(["lean"], env, args.scope)
    examples = {"full": EXAMPLES, "paper": ("docs/ThreePages.lean",), "main": ()}
    for path in examples[args.scope]:
        print(f"Checking {path}", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", path], env=env, check=True)
    if args.trust_zero:
        with TemporaryDirectory(prefix="liyau-audit-") as tmp:
            rebuild(files, env, Path(tmp).resolve(), args.scope)
    if args.replay:
        print("Replaying project modules", flush=True)
        replay(files, env, args.scope)


if __name__ == "__main__":
    main()
