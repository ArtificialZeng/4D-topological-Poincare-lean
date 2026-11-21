#!/bin/sh
set -eu
module=$1
cp "source/$module.lean" "dev/probe/$module.lean"
if ! python3 dev/probe/run.py "dev/probe/$module.lean" > "dev/probe/$module.probe.txt" 2>&1; then
  tail -24 "dev/probe/$module.probe.txt"
  exit 1
fi
status=0
python3 environment/build.py "$module" > "dev/probe/$module.build.txt" 2>&1 || status=$?
tail -10 "dev/probe/$module.build.txt"
date -u "+%T UTC $module official | exit $status" >> PROGRESS.md
exit "$status"
