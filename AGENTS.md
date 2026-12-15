# Working on the Li–Yau formalization

## Starting a session

Read [PROGRESS.md](PROGRESS.md) first, then consult the [theorem table](README.md#main-theorems),
[statement comparison](docs/MANUSCRIPT.md) and [field audit](docs/INTERFACES.md#field-audit).
Check `git status --short --branch`, `git remote -v` and the latest commit.
Preserve uncommitted changes. When working across checkouts, verify that the
branches share a common ancestor before synchronizing.

Use `tex version/Li_Yau_formalized.tex` for the mathematical statements. Identify results
by LaTeX label and Lean declaration. Compare quantifiers, ranges of scales, dependence
of constants, function spaces and exceptional sets before claiming agreement.

## Proofs

- Follow the existing namespaces and import only the modules needed. Use
  `LiYau.MathlibAll` for the shared Mathlib import. Keep implicit variables disabled.
- Preserve theorem statements and hypotheses when repairing proofs. Report any
  mathematical gap explicitly. Never move a missing proof into a structure field.
- Distinguish quoted analytic inputs from results derived in Lean. Give a source and
  precise hypotheses for any new external input. Avoid `sorry`, `admit` and new axioms.
- Import new library modules in `LiYau.lean`. Add `#print axioms` checks for new main
  declarations to `LiYau/Axioms.lean`, importing their modules there as needed.
  Keep the main theorem list and manuscript labels in `tools/CheckRoutes.lean`
  aligned with the [index](docs/MANUSCRIPT.md#statement-index).

## Verification and handoff

Use the pinned toolchain and manifest. On a fresh checkout with Elan installed, run
`lake exe cache get`. For a focused build use, for example, `lake build LiYau.PositiveWeak`.
Before reporting completion, run `python3 -u tools/audit.py`. It runs
`lake build LiYau LiYau.Axioms` and checks for dependencies beyond
`propext`, `Classical.choice` and `Quot.sound`. See [verification](docs/RELEASE.md)
for the example checks and optional replay.

Update PROGRESS.md after substantive work. Record the results proved, remaining hypotheses,
last verification command and outcome, and the next concrete step. If work is incomplete,
name the file, declaration and unresolved goal. Keep build products, logs and local
archives out of Git. When synchronizing, verify the remote branch after pushing.
