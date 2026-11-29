#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
curl -fsSL https://raw.githubusercontent.com/max-otc/open-math-agents/9136c499f03d4fea21aed4e284804ea3e5a4af87/statements/oeis-a306589.lean -o Stmt.lean
printf '%s  %s\n' e2eeb92971b656e69edc2815c6eb3b0b041977d43b96626f6bc9d0eb684908ec Stmt.lean | sha256sum -c -
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 -o Stmt.olean Stmt.lean
lean -j1 Full.lean
