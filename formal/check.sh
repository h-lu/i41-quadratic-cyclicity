#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
python3 tools/audit.py --local
lake env lean --version
lake build
python3 tools/audit.py --checkouts | tee .lake/checkouts.log
lake env lean Verify.lean | tee .lake/axioms.log
python3 tools/audit.py .lake/axioms.log
lake env lean --run tools/Inventory.lean I41.Local | tee .lake/inventory-local.log
lake env lean --run tools/Inventory.lean I41 | tee .lake/inventory.log
lake env leanchecker --fresh --verbose I41
echo 'Fresh kernel replay of I41 with all imported constants passed.'
