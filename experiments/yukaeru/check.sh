#!/usr/bin/env bash
# Build the pinned upstream sources against LiYau's existing Mathlib installation.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
rev=1af15f2b531d92aedd656300658bf097bbc2c473
url=https://github.com/Yukaeru/dirichlet_form_lean_trial.git
lake build LiYau.FormDirichlet
work="$root/.lake/yukaeru-$rev"
mkdir -p "$work/project/.lake"
if [[ ! -d "$work/source/.git" ]]; then
  git init --quiet "$work/source"
fi
if ! git -C "$work/source" cat-file -e "$rev^{commit}" 2>/dev/null; then
  git -C "$work/source" fetch --depth=1 "$url" "$rev"
fi
git -C "$work/source" archive "$rev" DirichletForms DirichletForms.lean lakefile.toml lean-toolchain |
  tar -x -C "$work/project"
cd "$work/project"
cmp lean-toolchain "$root/lean-toolchain"
# Match the root dependency specification. Its manifest locks the exact commit.
sed -i 's/^rev = "v4.37.0-rc2"$/rev = "master"/' lakefile.toml
cp "$root/lake-manifest.json" .
if [[ ! -L .lake/packages ]]; then
  ln -s "$root/.lake/packages" .lake/packages
fi
lake build DirichletForms
cd "$root"
export LEAN_PATH="$work/project/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false experiments/yukaeru/Bridge.lean | tee "$work/audit.log"
# Lean wraps long declaration names. Join continuation lines before matching.
awk '/depends on axioms: / {printing=1}
     printing {printf "%s", $0}
     printing && /\]$/ {print ""; printing=0}' "$work/audit.log" > "$work/entries"
for name in LiYau.FormData.IsDirichlet.{asRegular,variational_resolvent,normal_contraction} \
            DirichletForms.SymmetricForm.{scaledResolventMap_isSubMarkov,approxEnergy_bounded_iff_mem_domain,tendsto_approxEnergy}; do
  if ! grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/entries"; then
    echo "Missing or unexpected axiom report for $name" >&2
    exit 1
  fi
done
