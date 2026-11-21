#!/bin/sh
set -eu
module="$1"
cp "source/$module.lean" "dev/probe/$module.lean"
python3 dev/probe/run.py "dev/probe/$module.lean" > "dev/probe/$module.log" 2>&1
python3 environment/build.py "$module" > "dev/probe/$module.official.log" 2>&1
