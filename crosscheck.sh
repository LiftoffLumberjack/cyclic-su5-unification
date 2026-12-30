#!/bin/sh
# Fast numerical checks by default. FULL=1 includes the extended search.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
python3 check_tables.py
sh numeric.sh
if [ "${FULL:-0}" = 1 ]; then
  python3 review/check.py --through 21 --compare numeric --write "$temp" >"$temp/review.log"
  cmp review/totals.csv "$temp/totals.csv"
  cmp review/exceptions.csv "$temp/exceptions.csv"
  cat "$temp/review.log"
else
  python3 review/check.py --compare numeric --write "$temp"
  cmp review/exceptions.csv "$temp/exceptions.csv"
fi
python3 review/sharp_check.py
echo "Mathematical checks passed."
