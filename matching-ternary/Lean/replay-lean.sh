#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
python3 generate.py ..
lean Certificate.lean
