#!/bin/sh
# Replay one module per process to limit peak memory on Mathlib imports.
set -eu
cd "$(dirname "$0")"
lake build Seven.LayerBound Seven.MatchingExamples Seven.SharedDraw
lake env sh -ec '
  for mod in RoleMatching PoolLaw GlobalMatching MatchedSchedule LayerBound MatchingExamples SharedDraw; do
    echo "Checking Seven.$mod"
    LEAN_NUM_THREADS=1 leanchecker -v "Seven.$mod"
  done
'
