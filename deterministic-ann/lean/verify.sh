#!/usr/bin/env bash
# Replay the project and check the dependency closure of all local declarations.
set -euo pipefail
cd "$(dirname "$0")"

if (( $# > 1 )) || [[ $# == 1 && $1 != --with-brw ]]; then
    echo 'Usage: ./verify.sh [--with-brw]' >&2
    exit 2
fi

lake build DetANN
lake env lean Audit.lean
lake env lean Storage.lean
lake env lean Example.lean
lake env leanchecker --verbose DetANN

# The normal project has no dependency on another checkout.
# Compile the sibling modules in a temporary directory, using the same Mathlib.
if [[ ${1:-} == --with-brw ]]; then
    brw=../../gaussian-brw-paper/lean
    scratch=$(mktemp -d)
    trap 'rm -rf -- "$scratch"' EXIT
    mkdir -p "$scratch/BRW"
    export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
    for mod in Algebra ResourceAlgebra; do
        lake env lean -R "$brw" -o "$scratch/BRW/$mod.olean" "$brw/BRW/$mod.lean"
    done
    lake env lean CompareBRW.lean
fi
