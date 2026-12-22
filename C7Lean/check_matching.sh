#!/bin/sh
# Replay one module per process to limit peak memory on Mathlib imports.
set -eu
cd "$(dirname "$0")"
lake build Seven.LayerBound Seven.MatchingExamples Seven.FrontLayer Seven.Adaptive Seven.RoleTrace Seven.ModeLaw Seven.TernarySoundness Seven.StirlingBridge Seven.AdaptiveCapacity Seven.EndToEnd
lake env sh -ec '
  for mod in RoleMatching PoolLaw GlobalMatching MatchedSchedule LayerBound SharedDraw FrontData Front FrontLayer Reservations StepLaw Adaptive CoupledData Coupled ModeLaw Compile RoleTrace TernarySoundness StirlingBridge AdaptiveCapacity EndToEnd MatchingExamples; do
    echo "Checking Seven.$mod"
    LEAN_NUM_THREADS=1 leanchecker -v "Seven.$mod"
  done
'
