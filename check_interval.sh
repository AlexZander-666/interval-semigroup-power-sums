#!/usr/bin/env bash
# Run in the extracted interval classification directory.
set -euo pipefail
sha256sum -c SHA256SUMS
for flags in -IB -IOB; do
    python3 "$flags" check_interval.py | diff -u evidence/high-width.txt -
    python3 "$flags" interval_classification_check.py | diff -u evidence/boundaries.json -
done
if [[ ${1:-} == --pdf ]]; then
    python3 -IB rebuild_paper.py
elif [[ $# != 0 ]]; then
    echo "usage: bash check_interval.sh [--pdf]" >&2
    exit 2
fi
