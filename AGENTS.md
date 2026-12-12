# Working on the Li–Yau formalization

## Starting a session

Read [PROGRESS.md](PROGRESS.md) first, then consult the theorem table and field audit in
[README.md](README.md). Check `git status --short --branch`, `git remote -v` and the latest
commit. Preserve uncommitted changes. The original university checkout and GitHub
have separate histories. Do not assume their branches named `main` share a common ancestor.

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

## Verification and handoff

Use the pinned toolchain and manifest. On a fresh checkout with Elan installed, run
`lake exe cache get`. For a focused build use, for example, `lake build LiYau.PositiveWeak`.
Before reporting completion, run `lake build LiYau LiYau.Axioms` and inspect the audit
output for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.
The scripts in `tools/` assume a particular local setup. Use Lake directly on a new machine.

Update PROGRESS.md after substantive work. Record the results proved, remaining hypotheses,
last verification command and outcome, and the next concrete step. If work is incomplete,
name the file, declaration and unresolved goal. Keep build products, logs and local
archives out of Git. When synchronizing, verify the remote branch after pushing.
