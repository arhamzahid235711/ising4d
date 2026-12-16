export LEANROOT=/workspace/scratch/tools
export MATHLIB="$LEANROOT/mathlib4-4.19.0"
export PATH="$LEANROOT/lean-4.19.0-linux/bin:$PATH"
export MATHLIB_CACHE_DIR="$LEANROOT/cache419"
export LEAN_SRC_PATH="$MATHLIB"
export LEAN_PATH="$MATHLIB/.lake/build/lib/lean"
for folder in "$MATHLIB"/.lake/packages/*; do LEAN_SRC_PATH="$LEAN_SRC_PATH:$folder"; LEAN_PATH="$LEAN_PATH:$folder/.lake/build/lib/lean"; done
export LEAN_PATH LEAN_SRC_PATH
