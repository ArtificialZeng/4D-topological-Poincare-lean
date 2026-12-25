#!/usr/bin/env bash
# Compile one file for the scan: FILE MODULE OLEAN. Lenient.lean first; if it crashes (stack), the ordinary `lean`.
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs)"
if [ "$MODE" = lake ]; then
  LEAN_NUM_THREADS=2 lake build "+$2" > "/tmp/p.$$" 2>&1; rc=$?
  [ $rc = 0 ] || grep -v "^trace: \.>" "/tmp/p.$$" | sed -E 's/^(error: [^ ]+\.lean:[0-9]+:[0-9]+:)/@@ERR\n\1/' | tail -c 20000
  rm -f "/tmp/p.$$"; exit $rc
fi
lean --run ci/Lenient.lean "$1" "$2" "$3"; rc=$?
[ $rc -lt 128 ] && exit $rc
echo "Lenient.lean ended with $rc; ordinary run:"
lean -DautoImplicit=false $([ "$KERNEL" = 1 ] || echo -Ddebug.skipKernelTC=true) -o "$3" "$1" > "/tmp/p.$$" 2>&1; rc=$?
sed -E 's/^([^ ]+\.lean:[0-9]+:[0-9]+: error)/@@ERR\n\1/' "/tmp/p.$$" | tail -c 20000; rm -f "/tmp/p.$$"; exit $rc
