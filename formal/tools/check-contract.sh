#!/usr/bin/env bash
set -euo pipefail
# Run against a built, extracted local package or a built checkout.
if (( $# > 1 )); then
  echo 'Usage: tools/check-contract.sh [BUILT_PROJECT_DIRECTORY]' >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:-$src/..}"
[[ -f .lake/build/lib/lean/I41/Local.olean ]] || {
  echo 'Build the selected project with Lake first.' >&2
  exit 2
}
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
out=$(mktemp -d "$PWD/.lake/contract-XXXXXXXX")
echo "Verification directory: $out"
python3 -B - "$src" <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
from audit import check_lean
check_lean([Path(sys.argv[1])/name for name in ('Contract.lean', 'ProofPaths.lean')])
PY
lake env lean -R "$src" -o "$out/Contract.olean" "$src/Contract.lean" | tee "$out/axioms.log"
mapfile -t entries < <(awk '$1 == "#print" && $2 == "axioms" {print $3}' "$src/Contract.lean")
[[ ${#entries[@]} -eq 4 ]]
for entry in "${entries[@]}"; do
  grep -Fxq "'$entry' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/axioms.log"
done
# The new module has its own output directory. Its only direct import is I41.Local.
export LEAN_PATH="$out"
lake env lean --run "$src/ProofPaths.lean" Contract "${entries[@]}" > "$out/routes.log"
grep -E '^(Theorem |Modules |Checked )' "$out/routes.log"
lake env leanchecker --fresh --verbose Contract
echo 'Fresh kernel replay of Contract with all imported constants passed.'
