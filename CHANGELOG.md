# Changelog

Each entry states what changed and which checks were run on that version.
The [verification guide](docs/RELEASE.md) explains the commands.

## 1.1.0

A reorganization of the repository. No declaration is added and no
statement or proof is changed. Apart from `import` lines, the Lean sources
that remain are identical to v1.0.1, except for one comment line in each of
`LiYau/MainTheorems.lean`, `LiYau/Paper.lean` and `tools/CheckRoutes.lean`.
The release is archived at
[doi:10.5281/zenodo.25290577](https://doi.org/10.5281/zenodo.25290577).

**Scope.** The library keeps 1,618 modules: the import closure of
[LiYau.Paper](LiYau/Paper.lean), which holds the 28 indexed results, and 53
modules for the [further statements of the paper](docs/MANUSCRIPT.md#further-statements-of-the-paper),
namely Lemma 2.4, Examples 7.9 and 8.4 and the remark after Theorem C.
The other 395 modules (33,496 lines) are removed. They remain available
at tag `v1.0.1`. They comprise:

* the reflecting interval as a worked model (132 modules of `Interval*`);
* criteria for the standing heat assumptions of the generalized
  curvature-dimension application and the ordinary Bakry–Émery case (130
  modules of `Symbol*`, 10 of `CD*`, 11 of `Transport*`);
* further results on books, vector fields, Lie groups and trees that no
  statement of the paper uses, such as the nilpotent group theorem;
* earlier conditional formulations: the one-point model `Model*`,
  `PoissonCompatibility`, `TimeChange*`, `ThmCvF` and `ThmCvi`;
* the examples `tools/BakryPoincare.lean` and `tools/CDAnalytic.lean`,
  which depend on removed modules, and the smoke test `LiYau/Basic.lean`.

[LiYau/Axioms.lean](LiYau/Axioms.lean) keeps the 3,929 named checks whose
declarations remain, out of 5,002.

**Layout.** The 30 families with at least six modules move into folders,
and the prefix is dropped from the file name: `LiYau/FormWeak.lean` becomes
`LiYau/Form/Weak.lean`, the module `LiYau.Form.Weak`. Declaration names and
namespaces are unchanged. The [library guide](docs/LIBRARY.md#layout)
describes the folders.

**Documentation.**

* The [paper comparison](docs/MANUSCRIPT.md) lists the definitions behind
  the statements of Theorems A–E with their source lines, the conventions
  for default values, and the further statements of the paper.
  [check_index.py](docs/check_index.py) verifies these links.
* `PROGRESS.md` becomes this file. `experiments/yukaeru/README.md` becomes
  [docs/DEPENDENCIES.md](docs/DEPENDENCIES.md).
* `docs/INTERVAL.md`, `docs/INTERFACES.md`, `docs/history/` and `AGENTS.md`
  are removed. They describe removed material or the development process.
* The manuscript moves from `tex version/Li_Yau_formalized.tex` to
  [paper/li-yau.tex](paper/li-yau.tex). The TeX and the PDF are unchanged.
  This version of the paper is archived at
  [doi:10.5281/zenodo.25274134](https://doi.org/10.5281/zenodo.25274134).

**Checks.** The [hosted audit](https://github.com/fbaudoin/li-yau-lean/actions/runs/49785978155)
of the tagged commit [e780995](https://github.com/fbaudoin/li-yau-lean/commit/e780995c60101e9290ed83f9fd6253e7fdc8e753)
passed. Later commits change only this file, the README and the citation
file, to record the archive.

| Check | Result |
|---|---|
| `lake build LiYau LiYau.Axioms` | 21,689 jobs |
| Named axiom checks | 3,929, of which 4 use no axiom |
| Library scan for axioms | 16,485 constants, including 10,059 theorems, in 1,619 modules |
| Manuscript links against Lean source locations | 28 |
| Required main statements | 25 |
| Statement dependencies | 318 project declarations |
| Statement and proof dependencies | 8,167 project declarations |
| `tools/CheckDomains.lean` and `docs/ThreePages.lean` | passed with warnings as errors |

The statement and proof dependencies cover the same number of declarations
as in v1.0.1.

## 1.0.1

The main statements include Lemma 2.11 on the intrinsic form, its
consequences for `HasLY`, and both parts of Theorem B with explicit domain
membership. The earlier B declarations remain available. The Cheng–Yau
conclusion `HasCY` contains membership of log u on 2B, and the converse
`elliptic_to_wbe` uses just the bound and proves equivalence at fixed cost.
The Gaussian estimate in C(iv) includes local membership of each kernel
column. The paper and the dependency pins are unchanged from v1.0.0.

The focused checks ran with separate project import paths. Both passed
`tools/CheckAxioms.lean`, `tools/CheckRoutes.lean` and
`tools/CheckDomains.lean`. The paper scope also passed the three-page
example.

| Import | Project modules | Main statements | Indexed results | Declarations reached through types and proofs |
|---|---:|---:|---:|---:|
| `LiYau.Main` | 801 | 25 | 15 | 4,492 |
| `LiYau.Paper` | 1,565 | 25 | 28 | 8,167 |

See the [v1.0.1 release](https://github.com/fbaudoin/li-yau-lean/releases/tag/v1.0.1)
for the checks on the tagged commit and the
[record of that version](https://github.com/fbaudoin/li-yau-lean/blob/v1.0.1/PROGRESS.md)
for the earlier local verification.

## 1.0.0

The revised TeX and PDF preserve all 28 indexed statements, 29 lemmas, four
definitions and the standing assumption. Two builds agreed on the text and
word positions of all 73 pages. `python3 docs/check_index.py` passed with the
updated hashes, 28 indexed results and 20 main declarations.

The Lean sources, hypotheses and pinned dependencies are unchanged from
[450ce00](https://github.com/fbaudoin/li-yau-lean/commit/450ce0000911cbb3533a379f514c3ed43e91bbb6),
which passed the [hosted audit](https://github.com/fbaudoin/li-yau-lean/actions/runs/49483761607).
See the [release notes](https://github.com/fbaudoin/li-yau-lean/releases/tag/v1.0.0)
for verification of the tagged revision.
