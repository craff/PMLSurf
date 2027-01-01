#!/bin/sh
# The processor and the graphics card draw the same surfaces. To run from the root of PMLSurf; PML_PATH is the directory of pml, and PML
# its compiler. It needs node, and a card for Vulkan or the one that Mesa simulates.
set -e
dir=$(mktemp -d)
"${PML:-pml}" --quiet -c tests/draw.pml -o "$dir/draw"
cp "$PML_PATH/tests/webgpu/run.mjs" "$dir"; cd "$dir"
npm install --silent webgpu
./draw
for s in sheet cone torus cubic near whitney barth; do node run.mjs $s 320 320 $s; done
