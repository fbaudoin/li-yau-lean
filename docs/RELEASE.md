# Li–Yau release candidate

This candidate collects the Lean formalization of the December manuscript
by F. Baudoin and G. Yang. It is intended for mathematical review. Repository
access remains subject to the existing GitHub permissions.

## What to inspect

1. Read the [statement comparison](MANUSCRIPT.md) alongside
   [MainTheorems.lean](../LiYau/MainTheorems.lean).
2. Follow the [proof blueprint](BLUEPRINT.md) for the routes through the library.
3. Try [ThreePages.lean](ThreePages.lean) for concrete uses of A–D.
4. See [PROGRESS.md](../PROGRESS.md) for the verification record and research question.

Compared with the first review at `0bdbde6`, five additional audited results
make the entropy limsup, essential bounds in C and D, regularity equivalence
and weak local conclusion explicit. Existing A–E statements remain available.
The manuscript source has not been edited.

## Reproduce the checks

Use Git, Python 3.9 or later and Elan on a machine with access to the repository.
The reference run uses Linux x86-64. Allow several hours for the optional checks.
Keep the manifest and the toolchain file from the same commit.

```bash
git clone https://github.com/fbaudoin/li-yau-lean.git
cd li-yau-lean
git switch --detach v1.0.0-rc.1
git rev-parse HEAD
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake exe cache get
git diff --exit-code -- lake-manifest.json
python3 docs/check_index.py
lake build LiYau LiYau.Axioms
python3 -u tools/audit.py
lake env lean docs/ThreePages.lean
lake env lean LiYau/Basic.lean
lake env lean tools/BakryPoincare.lean
lake env lean tools/CDAnalytic.lean
```

For the two longer checks use

```bash
python3 -u tools/audit.py --trust-zero --replay
```

* `check_index.py` checks the TeX revision, coverage of the four statement
  environment types, and registration of the primary declarations for the
  axiom audit. It cannot infer mathematical equivalence from matching labels.
* The default audit builds the library and named checks, scans for unsupported
  axioms, and traverses dependencies of the release statements. The allowed
  axiom names are `propext`, `Classical.choice` and `Quot.sound`.
* Trust zero recompiles every project source into a temporary directory.
  Asynchronous elaboration is off. Generated helpers can differ, so the
  comparison uses the universe parameters and types of the named results.
* Replay runs the toolchain's `leanchecker-paranoid` against the Lake outputs.
  The root library and named audit are included. The standalone Basic smoke
  test is compiled separately. Both checks reuse compiled dependencies.
  The pinned Mathlib cache is part of the trusted input for this procedure.

## Compatibility and scope

The historical `IIKernel` and `IICKernel` now default to `.borel`. Supply
measurability of a replacement and openness for local form membership.
The old unrestricted setting fails on nontrivial geodesic Borel metric spaces.
See [PoissonCompatibility](../LiYau/PoissonCompatibility.lean). The companion
obstruction for `LinkKernel` and `AcceptsRegular` persists independently.

Two helper results retain arguments that the underlying proofs do not need.
For named calls to `exterior_heat`, use `_K` for the kernel argument. The
previous name `K` is supported through a deprecation annotation. Positional
calls are unchanged.

The release makes no claim to remove the standing analytic hypotheses for
all generalized curvature-dimension bounds. External review of the
interpretation of the manuscript remains appropriate.
