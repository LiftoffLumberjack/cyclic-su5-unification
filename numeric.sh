#!/bin/sh
set -eu
cd "$(dirname "$0")/numeric"
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp charge_audit.py compare.py benchmarks.py exhaustive.cpp physlib_small.csv "$out/"
(
  cd "$out"
  python3 charge_audit.py
  "${CXX:-c++}" -O3 -std=c++17 exhaustive.cpp -o exhaustive
  ./exhaustive > direct.csv
  python3 compare.py
  python3 benchmarks.py
)
for f in counts.csv survivors.csv direct.csv w3.csv r_models.csv; do
  cmp "$out/$f" "$f"
done
echo "All five output files reproduced byte for byte."
