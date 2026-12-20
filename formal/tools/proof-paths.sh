#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Run after lake build. The leading + requires a dependency on FourCycles.
# Every other named theorem must be independent of the optional library.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
module=I41
entries=(
  I41.local_result
  I41.theorem_1_1_direct
  I41.upper_with_multiplicity
  I41.sharp
  I41.Reduction.common_first_return
  I41.Capture.lemma_2_4
  I41.Circuit.closed_inputs
  I41.Count.proposition_3_1
  I41.Count.proposition_3_1_orders
  I41.actual_order_sum
  I41.signed_three_on_one_section
  I41.Compatible.metric_result
  I41.Compatible.common_section
  I41.Marked.marked_contact
  I41.Reduction.paper_determinant
  I41.simultaneous_sequence
  I41.meeting_iff_limit
  I41.meeting_version
)
if [[ $# = 1 && ${1:-} = --local ]] || [[ $# = 0 && ! -d vendor ]]; then
  module=I41.Local
elif [[ $# = 0 ]]; then
  entries+=(+I41.uniform_geometric +I41.theorem_1_1)
else
  echo 'Usage: tools/proof-paths.sh [--local]' >&2
  exit 2
fi
lake env lean --run tools/ProofPaths.lean "$module" "${entries[@]}"
