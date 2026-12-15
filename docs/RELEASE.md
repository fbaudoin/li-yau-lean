# Verifying a Li–Yau checkout

Use the [paper comparison](MANUSCRIPT.md) to review the mathematical
statements. The [proof guide](BLUEPRINT.md) traces the constants and
[PROGRESS.md](../PROGRESS.md) distinguishes checks on different revisions.
The tag `v1.0.0-rc.1` predates the two uniform theorems and the current
manuscript. To reproduce a particular release, check out its exact commit
before running any of the following commands.

## Fresh checkout

From the repository root, use Git, [Elan](https://github.com/leanprover/elan),
Python 3.9 or later and Zstandard. The verification environment is Linux x86-64.
The Python scripts use the standard library. The manuscript check does not
require a TeX installation.

```bash
git rev-parse HEAD
python3 docs/check_index.py
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake exe cache get
git diff --exit-code -- lake-manifest.json
```

[Lean](../lean-toolchain) is pinned to 4.37.0-rc2. The two direct dependencies
in [lakefile.toml](../lakefile.toml) are pinned to commits of
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/2496be756e832a232c402216f47759001af550f5)
and [DirichletForms](https://github.com/Yukaeru/dirichlet_form_lean_trial/tree/1af15f2b531d92aedd656300658bf097bbc2c473).
The [manifest](../lake-manifest.json) fixes the transitive dependencies.
Keep these files together. `lake update` is unnecessary for verification.

Allow several hours for a first build. Lake stores its inputs and build
products under `.lake/`. On a memory-constrained machine, set
`LEAN_NUM_THREADS=2` as in [GitHub Actions](../.github/workflows/lean.yml).
The workflow saves the verification log and reclaims temporary Lean setup
files after the corresponding modules finish.

## Choose a verification scope

For a review of the entire manuscript, run `python3 -u tools/audit.py --scope paper`.
For a build without the additional audits, pass the corresponding module to
`lake build`. The two shorter imports share the original proofs and namespaces.

| Command | Project sources in v1.0.1 | Coverage |
|---|---:|---|
| `python3 -u tools/audit.py --scope main` | 801 | [LiYau.Main](../LiYau/Main.lean) contains all 25 main statements. Its imports reach 15 of the 28 indexed results. |
| `python3 -u tools/audit.py --scope paper` | 1,565 | [LiYau.Paper](../LiYau/Paper.lean) covers all 28 entries and the supporting declarations checked by the proof audit, including the tree and book applications. It runs the three-page book example. |
| `python3 -u tools/audit.py` | 2,016 | [LiYau](../LiYau.lean), the named axiom audit and the standalone smoke test. All examples run. |

These are transitive source counts including the entry modules. They exclude
external dependencies. To list exact imports in build order without compiling,
run `python3 tools/audit.py --scope paper --list-modules`. Omit `--scope paper`
for the complete list. Files in an import closure can contain additional
declarations that no indexed proof uses.

Every scope checks the bundled manuscript hashes and index, the axioms of
every imported project declaration, the required main statements, and
[examples of the domain and δ conclusions](../tools/CheckDomains.lean).
The main audit checks Lean source locations and proof dependencies for the
entries it imports. The paper and full audits require every indexed result
and all supporting declarations, using only the paper import for this step.

## What the default audit checks

1. [check_index.py](check_index.py) checks the reviewed TeX and PDF hashes,
   statement numbering and labels, links to Lean source lines and the
   correspondence between the index and proof checks. It cannot determine
   mathematical equivalence or whether two proofs follow the same argument.
2. [audit.py](../tools/audit.py) checks that the library root imports every
   project module except the two standalone checks. It runs
   `lake build LiYau LiYau.Axioms` and verifies the output of every
   [named axiom check](../LiYau/Axioms.lean).
3. [CheckAxioms](../tools/CheckAxioms.lean) checks every constant in the
   imported project modules, including generated declarations. The allowed
   logical dependencies are `propext`, `Classical.choice` and `Quot.sound`.
   Analytic assumptions in theorem statements still require mathematical review.
4. [CheckRoutes](../tools/CheckRoutes.lean) compares each primary link with
   the module and line number recorded by Lean. It checks the presence of the
   main theorems and follows project declarations through their types and proofs.
   Its starting points include every primary result in the manuscript index.
   It rejects dependencies on the listed legacy interfaces, and rejects
   `FormData.AcceptsRegular` as a statement assumption.
5. [CheckDomains](../tools/CheckDomains.lean) verifies that the logarithm
   belongs to the domain on 2B, the kernel and semigroup terms belong locally
   on X, and δ < 1 forces a subsingleton. It imports only `LiYau.Main`.
   The smoke test and examples run with warnings treated as errors.
   To repeat them individually after a build, use

```bash
lake env lean -DwarningAsError=true tools/CheckDomains.lean
lake env lean -DwarningAsError=true LiYau/Basic.lean
lake env lean -DwarningAsError=true docs/ThreePages.lean
lake env lean -DwarningAsError=true tools/BakryPoincare.lean
lake env lean -DwarningAsError=true tools/CDAnalytic.lean
```

## Optional checks

```bash
python3 -u tools/audit.py --trust-zero --replay
```

Either flag works independently with any scope. For instance,
`python3 -u tools/audit.py --scope paper --replay` replays the paper modules
even in a checkout with the full library already built. Both checks can take
hours and reuse compiled external dependencies, including the Mathlib cache.

* `--trust-zero` recompiles each selected project source into a temporary directory
  with `--trust=0` and asynchronous elaboration disabled. It repeats the
  axiom and dependency checks and [compares the types](../tools/RecordStatements.lean)
  and universe parameters of the named declarations in scope with the Lake build.
  Generated helpers can vary between elaboration modes.
* `--replay` runs the pinned toolchain's `leanchecker-paranoid` against the
  Lake outputs. For a smaller scope the script temporarily hard-links only
  those outputs into a separate directory under `.lake/build`. The full
  scope includes the library root and the named audit. The standalone Basic
  smoke test runs separately.

## Updating the reference paper

Build a separate PDF with `latexmk` and pdfLaTeX so the checked copy stays
intact during review.

```bash
mkdir -p .lake/paper
latexmk -pdf -no-shell-escape -halt-on-error -outdir=.lake/paper 'tex version/Li_Yau_formalized.tex'
```

Compare the statements, proofs and numbering with the
[index](MANUSCRIPT.md#statement-index). Review the generated PDF and the log
for typesetting errors. When replacing the paper, keep the TeX and PDF together
and update the hashes in [check_index.py](check_index.py) after review.
The PDF hash identifies the specific reviewed file. Build timestamps and
different TeX distributions can change its bytes.

## Compatibility

In v1.0.1, an application of `HasCY` or `HasGGB` returns a pair. Use `.1`
for local membership and `.2` for the previous estimate. `HasCY.bound` gives
the entire former condition, now called `HasCYBound`. With doubling and
Poincaré, [hasCY_iff_bound](../LiYau/FormEllipticWBE.lean#L89) recovers the
strengthened condition with the same constant. The original `Main.B_kernel`
and `Main.B_domain` retain their types. The statements `Main.B_kernel_with_domain`
and `Main.B_semigroup_with_domain` include the domain conclusions.

The historical `IIKernel` and `IICKernel` default to `.borel`. Supply
measurability of a replacement and openness for local form membership.
[PoissonCompatibility](../LiYau/PoissonCompatibility.lean) proves two
obstructions for the original interfaces. For named calls to
[exterior_heat](../LiYau/FormExteriorHeat.lean), use `_K` for the kernel
argument. The older spelling `K` has a deprecation annotation.
