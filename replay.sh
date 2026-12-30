#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

lean --version
lake --version

if grep -rnE '\b(sorry|admit|native_decide|axiom)\b' GRHDownstream Audit.lean; then
  echo "ERROR: forbidden token found!"
  exit 1
fi
echo "OK: zero sorry / admit / native_decide / axiom."

lake exe cache get || true
lake build GRHDownstream Audit
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean
echo "=== REPLAY_SUCCESS ==="
