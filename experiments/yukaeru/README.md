# Testing DirichletForms against LiYau

The [upstream library](https://github.com/Yukaeru/dirichlet_form_lean_trial/tree/1af15f2b531d92aedd656300658bf097bbc2c473)
can supply closed-form and resolvent results for the abstract LiYau
development. This experiment leaves the main Lake configuration and
the default audit unchanged.

## Reproduce

From the repository root with its pinned toolchain and Mathlib cache installed,
run the following command on Linux.

```sh
bash experiments/yukaeru/check.sh
```

The script uses Git to fetch the pinned commit on the first run. It builds
the upstream library under `.lake/` using the project's locked dependencies
and runs Lean on [Bridge.lean](Bridge.lean). It checks the three adapter
declarations and three upstream theorems with `#print axioms`. The output is
saved in `.lake/yukaeru-*/audit.log`. The main build does not run this test.

Both repositories use Lean 4.37.0-rc2. The upstream Mathlib commit is
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. The test uses LiYau's
`2496be756e832a232c402216f47759001af550f5` instead. Only the staged Lake
dependency specification and manifest change. The upstream Lean sources
compile without edits, with linter warnings. The upstream license is Apache 2.0.

## What transfers

Given `h : D.IsDirichlet` and completeness of the form domain F, the adapter
takes the range of the injective map j into real L² and transports the
bilinear form to that subspace. The graph-norm identity makes the map to
the new energy space a linear isometric equivalence. This transfers
closedness and both core density statements. The ambient L² norm alone
would give the wrong topology for the energy core.

* `h.variational_resolvent` proves existence and uniqueness in F for all
  positive α and all L² data f. It gives
  ℰ(u,v) + α⟨ju,jv⟩ = ⟨f,jv⟩ for every v in F.
* `h.asRegular` constructs a regular symmetric Dirichlet form.
  The original strong locality proof stays on the LiYau side.
* `h.normal_contraction` upgrades truncation to every scalar
  1-Lipschitz map fixing zero, preserving membership and decreasing energy.

The last two results use local compactness, second countability, a Borel
measurable space and a regular measure. These hypotheses enter through
the upstream normal-contraction theorem. The variational result avoids them.

## Recommendation

Keep the existing weak-solution API. Use the adapter for positive resolvents
and the sub-Markov property. Next, identify the scaled resolvent approximation
with the semigroup used by LiYau. The upstream convergence theorem concerns
resolvent energies. It does not by itself construct the heat kernel.

The tested library does not discharge [FormData.Compatible](../../LiYau/FormProduct.lean).
Identifying the local domain, recovering energy by integration of Γ,
and lifting compactly supported local functions require separate arguments.
Energy dominance with respect to the reference measure requires justification.
Strong locality and regularity alone do not ensure it.
