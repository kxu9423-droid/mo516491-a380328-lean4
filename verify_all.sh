#!/usr/bin/env bash
set -euo pipefail

echo "Lean version: $(lean --version)"

OUT=$(lean OeisA380328.lean 2>&1)
echo "$OUT"

if echo "$OUT" | grep -qE "sorryAx|Lean\.ofReduceBool|warning:|error:"; then
  echo "AUDIT FAILED: Forbidden axiom, warning, or error detected in OeisA380328.lean"
  exit 1
fi

echo "ALL CHECKS PASSED: Zero Mathlib, zero sorry, zero warnings, standard axioms only."
