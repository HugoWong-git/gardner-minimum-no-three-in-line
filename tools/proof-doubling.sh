#!/bin/sh
# A proof with n as a variable. No case files or search programs are used.
set -eu
dir=build/doubling
mkdir -p "$dir"
cp formal/large/LargeGrid.v formal/doubling/*.v "$dir/"
cd "$dir"
for name in LargeGrid Finite Charges Totals Packing Fill ThreeSizes
do
    echo "Checking $name"
    coqc -q "$name.v"
done
coqchk -silent -bytecode-compiler yes -o ThreeSizes
