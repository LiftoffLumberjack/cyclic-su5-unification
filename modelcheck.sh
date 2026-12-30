#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 orbifold/verify_orbifold.py
python3 orbifold/degree13.py
python3 orbifold/flavors.py
python3 phenomenology/constraints.py
echo "Physical benchmark calculations passed."
