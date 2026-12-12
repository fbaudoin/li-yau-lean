#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build LiYau.FormRecovery LiYau.Axioms
