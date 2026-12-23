#!/bin/bash
set -euo pipefail
source "$(dirname "$0")/env.sh" final
for mod in Seven.Capacity Seven.Conversion Iter52 Geometry52 Proof52 Families52 Terminal52 Placement52 Rules52 Seed52 Bridge Soundness52 Check52 Words; do
  leanchecker -v "$mod"
done
