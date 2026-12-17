#!/bin/sh
# The last module combines the finite bounds. It states the two
# external inputs explicitly. See docs/Shifted.md for their proofs.
set -eu
dir=build/shifted
mkdir -p "$dir"
cp formal/large/LargeGrid.v formal/doubling/*.v formal/shifted/*.v "$dir/"
cd "$dir"
for name in LargeGrid Finite Charges Totals Packing Fill ThreeSizes \
            Lift Modular Collisions Average Checker Transfer FarRows Band Primes Interval Bounds
do
    echo "Checking $name"
    coqc -q "$name.v"
done
coqchk -silent -bytecode-compiler yes -o Bounds
