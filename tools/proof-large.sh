#!/bin/sh
# This target only reads positive constructions. The generator provides
# proof terms to check, with no assumptions about the external search.
set -eu
dir=build/large
"${PYTHON:-python3}" tools/large_proof.py
cp formal/large/*.v "$dir/"
cd "$dir"
coqc -q LargeGrid.v
coqc -q Hints.v
while read -r batch
do
    echo "Checking $batch"
    coqc -q "$batch.v"
done < batches
coqc -q Verified.v
coqc -q Range.v
coqchk -silent -bytecode-compiler yes -o Range
