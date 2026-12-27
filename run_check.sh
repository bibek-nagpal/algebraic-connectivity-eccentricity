#!/usr/bin/env bash
# Runs check.cpp on all connected graphs with 3 to 9 vertices.
# Needs a C++ compiler and nauty's geng. Set GENG if geng is not on the PATH.
set -euo pipefail
cd "$(dirname "$0")"
GENG=${GENG:-geng}
bin=$(mktemp)
trap 'rm -f "$bin"' EXIT
g++ -O2 -std=c++17 -o "$bin" check.cpp
for n in 3 4 5 6 7 8 9; do
  printf 'n=%d: ' "$n"
  "$GENG" -cq "$n" | "$bin"
done
