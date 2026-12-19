# Li–Yau inequalities on Dirichlet spaces

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25290576.svg)](https://doi.org/10.5281/zenodo.25290576)

This Lean 4 library formalizes results of Fabrice Baudoin and Guang Yang
on the heat kernel of a strongly local symmetric Dirichlet form. The starting
point is the differential inequality

$$
\Gamma_y(\log p_t(x,y)) \leq \delta\,\partial_t\log p_t(x,y) + \Lambda + \frac{A}{t}.
$$

For each positive time $t$ and each $x$, the inequality holds for almost
every $y$. What does it imply about the space, and when do local estimates
imply it in return?

[Paper (PDF)](paper/li-yau.pdf) ·
[TeX source](paper/li-yau.tex) ·
[Blog post](https://fabricebaudoin.blog/2026/12/08/li-yau-inequalities-on-dirichlet-spaces/) ·
[Archived paper](https://doi.org/10.5281/zenodo.25274134) ·
[Archived code](https://doi.org/10.5281/zenodo.25290577) ·
[Statement index](docs/MANUSCRIPT.md#statement-index) ·
[Proof guide](docs/BLUEPRINT.md) ·
[Verification](docs/RELEASE.md)

## Main theorems

The declarations below belong to `LiYau.Main`. Start with
[MainTheorems.lean](LiYau/MainTheorems.lean) for a fixed space and
[AcrossSpaces.lean](LiYau/AcrossSpaces.lean) for uniform constants.

| Paper | Mathematical content | Lean declarations |
|---|---|---|
| Lemma 2.11 | The short-time inequality forces δ ≥ 1 on every space with two distinct points | `one_le_delta_of_short_time`, `one_le_delta`, `subsingleton_of_delta_lt_one` |
| A | Conservation, volume growth and entropy, Gaussian bounds and same-ball Poincaré inequalities for all real $p \geq 1$ with one constant | `A_conservative`, `A_volume`, `A_entropy`, `A_limsup`, `A_gaussian`, `A_poincare` |
| B | Gaussian gradient bound for the kernel and the quasi Bakry–Émery estimate on the whole form domain | `B_kernel_with_domain`, `B_semigroup_with_domain` (also `B_kernel`, `B_domain`) |
| C | Six equivalent conditions at a given scale and the estimate on each positive time slice of a weak solution | `C`, `C_essential`, `C_strip`, `C_forever` |
| D | Local Harnack, Poisson and gradient criteria, regular solutions and the space-time almost everywhere estimate for weak solutions | `D`, `D_essential`, `D_regular`, `D_weak` |
| C and D | Common constants over a family of spaces and scales, including the local-to-kernel estimate | `CD_family`, `hub_costs` |
| E | The H.-Q. Li inequality on connected Lie groups of polynomial growth, with a dimension-only constant on Carnot groups | `E`, `E_carnot` |

The two B statements with domain conclusions certify local membership of
the kernel column, the original datum and its heat average. In C(ii),
[HasCY](LiYau/Form/ChengYau.lean#L26) gives $\log u \in \mathcal F_{\mathrm{loc}}(2B)$
and the Cheng–Yau estimate on $B$. In C(iv), [HasGGB](LiYau/Form/IntrinsicC.lean#L20)
includes membership of each kernel column on the entire space.

A and B assume the kernel inequality. C and D characterize it under the
standing form, metric and kernel assumptions. The family theorem chooses
constants **before** the space and radius. E starts from a generating
family of left-invariant vector fields and the growth hypothesis.

The [manuscript comparison](docs/MANUSCRIPT.md) explains the hypotheses and
indexes 28 labeled theorems, propositions and corollaries. Some entries
combine several Lean results. The library uses special cases of some
intermediate lemmas, including the interpolation identity in Lemma 4.1.
The generalized curvature-dimension application retains the standing
analytic hypotheses of Baudoin and Garofalo.

## Build and try an example

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer
and Zstandard. Use the versions in [lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json). A first build can take hours.

```bash
git clone https://github.com/fbaudoin/li-yau-lean.git
cd li-yau-lean
lake exe cache get
lake build LiYau.Main LiYau.Book.Family
lake env lean docs/ThreePages.lean
```

[ThreePages.lean](docs/ThreePages.lean) glues three Euclidean half-planes
along their boundary. It uses $A=10$, $\Lambda=0$ and $\delta=4$ to deduce
conservation, an entropy bound and a gradient estimate. Its last example
uses `CD_family` to obtain a common Gaussian gradient bound on
[four books](LiYau/Book/Family.lean) at all positive scales. No smaller common
$\delta$ works for that family.

## Choose what to verify

After obtaining the dependency cache, choose one command. Each audit checks
the axioms and proof dependencies within its scope.

| Scope | Lean import | Verification command |
|---|---|---|
| The whole library | [LiYau](LiYau.lean) | `python3 -u tools/audit.py` |
| All 28 indexed results and supporting proofs | [LiYau.Paper](LiYau/Paper.lean) | `python3 -u tools/audit.py --scope paper` |
| A–E and uniformity across spaces | [LiYau.Main](LiYau/Main.lean) | `python3 -u tools/audit.py --scope main` |

For a referee checking the entire manuscript, **use the first command**.
Beyond the paper scope it covers Lemma 2.4, Examples 7.9 and 8.4, the
remark after Theorem C and the named axiom checks. The main scope reaches
15 of the 28 indexed declarations. Add `--list-modules` to print the exact
source list without building.

The [verification guide](docs/RELEASE.md) explains the optional kernel
replay and trust-zero rebuild. The [changelog](CHANGELOG.md) records the
checks run on each release.

## Explore the library

* [Paper comparison](docs/MANUSCRIPT.md) lists the
  [definitions behind Theorems A–E](docs/MANUSCRIPT.md#definitions-used-in-the-main-statements)
  with their source lines, the conventions for default values, the
  index of the 28 results and the further statements that are formalized.
* [Library guide](docs/LIBRARY.md) describes the [folders](docs/LIBRARY.md#layout)
  and the supporting modules by topic.
* [Proof guide](docs/BLUEPRINT.md) traces the constants through the proofs.
* [DirichletForms integration](docs/DEPENDENCIES.md) explains how the
  project uses the upstream resolvent and normal-contraction results.

## Scope and versions

The library consists of the 1,565 modules in the import closure of the 28
indexed results and 53 modules for the
[further statements of the paper](docs/MANUSCRIPT.md#further-statements-of-the-paper),
together with the library root and the named axiom checks. The version of
the paper that it formalizes is archived at
[doi:10.5281/zenodo.25274134](https://doi.org/10.5281/zenodo.25274134).
Release [v1.1.0](https://github.com/fbaudoin/li-yau-lean/releases/tag/v1.1.0)
of the library is archived at [doi:10.5281/zenodo.25290577](https://doi.org/10.5281/zenodo.25290577).
Release [v1.0.1](https://github.com/fbaudoin/li-yau-lean/releases/tag/v1.0.1)
also contains material beyond the paper: the reflecting interval, criteria for
the standing assumptions of the generalized curvature-dimension application
and earlier conditional interfaces. The [changelog](CHANGELOG.md) lists the
differences.

## Citation

The bundled manuscript is *Li–Yau inequalities on Dirichlet spaces*, the
version that was formalized. It is archived at
[doi:10.5281/zenodo.25274134](https://doi.org/10.5281/zenodo.25274134).
The preprint by Fabrice Baudoin and Guang Yang is listed as
[*Li–Yau inequalities on Dirichlet spaces*](https://arxiv.org/abs/2612.09973).
For the formalization, use the [software citation](CITATION.cff) and include
the tag or commit you used. Version 1.1.0 is archived at
[doi:10.5281/zenodo.25290577](https://doi.org/10.5281/zenodo.25290577), and
[doi:10.5281/zenodo.25290576](https://doi.org/10.5281/zenodo.25290576)
always resolves to the latest archived version.

## AI disclosure

The AI models Fable 5.2 and Astra 6.3 carried out the Lean formalization
under the supervision of Fabrice Baudoin. The [paper](paper/li-yau.pdf)
has a separate disclosure about the preparation of the manuscript.

## Funding

![Funded by the European Union — European Research Council](docs/assets/eu-erc.svg)

This work is supported by the European Research Council (ERC) through the
[RanGe project](https://cordis.europa.eu/project/id/101199772)
(*Random dynamics and Geometric analysis*, grant agreement No. 101199772)
under the European Union’s Horizon Europe programme.

Funded by the European Union. Views and opinions expressed are however those
of the author(s) only and do not necessarily reflect those of the European
Union or the European Research Council Executive Agency. Neither the European
Union nor the granting authority can be held responsible for them.

## License

The Lean formalization and supporting scripts are licensed under the
[Apache License, Version 2.0](LICENSE). The [paper](paper/li-yau.pdf)
and its [TeX source](paper/li-yau.tex) are excluded from
this software license.
