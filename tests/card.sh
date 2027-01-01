#!/bin/sh
# The processor and the graphics card draw the same surfaces. To run from the root of PMLSurf; PML_PATH is the directory of pml, and PML
# its compiler. It needs a card with OpenGL, or the one that Mesa simulates.
set -e
dir=$(mktemp -d)
"${PML:-pml}" --quiet -c tests/draw.pml -o "$dir/draw"
out=$("$dir/draw")
echo "$out"
test "$(echo "$out" | grep -c '^ok ')" = 8
