#!/usr/bin/env bash
# Steps of .github/workflows/leaneval-build.yml
set -euo pipefail
WS=$PWD
export PATH="$HOME/.elan/bin:$PATH"
case "$1" in
prepare)
  sudo rm -rf /usr/local/lib/android /usr/share/dotnet /opt/ghc /opt/hostedtoolcache/CodeQL
  sudo fallocate -l 16G /swap2 && sudo chmod 600 /swap2 && sudo mkswap /swap2 && sudo swapon /swap2
  curl -sSfL https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz | tar xz -C /tmp
  /tmp/elan-init -y --default-toolchain "$(cat lean-toolchain)"
  lake exe cache get
  df -h / ; free -g ;;
restore)
  tar --zstd -xf /tmp/in/oleans.tar.zst -C "$WS" && rm -rf /tmp/in ;;
build)
  # About 4 GiB per Lean process: 3 at a time on a 16 GiB runner.
  cd "$WS"; set +e
  LEAN_NUM_THREADS=3 timeout -s INT -k 120 290m lake build Challenge Solution > /tmp/build.log 2>&1
  rc=$?; set -e
  echo "built $(find .lake/build -name '*.olean' | wc -l) modules, exit $rc"
  grep -E '^error|error:' /tmp/build.log | head -40 || true
  case $rc in
    0) echo "state=done" >> "$GITHUB_OUTPUT" ;;
    124|130|137) echo "state=partial" >> "$GITHUB_OUTPUT" ;;
    *) echo "state=failed" >> "$GITHUB_OUTPUT"; tail -40 /tmp/build.log ;;
  esac ;;
save)
  tar --zstd -cf /tmp/oleans.tar.zst -C "$WS" .lake/build && ls -lh /tmp/oleans.tar.zst ;;
unpack)
  mkdir -p /tmp/x && tar --zstd -xf /tmp/in/disc.tar.zst -C /tmp/x && rm -rf /tmp/in
  if [ "$2" = lake ]; then mkdir -p .lake; rm -rf .lake/build; mv /tmp/x/oleans .lake/build; fi
  df -h /; du -sh /tmp/x .lake/build 2>/dev/null || true ;;
export)
  # The same names as `lake comparator` exports.
  names="Quot Quot.mk Quot.lift Quot.ind poincare_4d_topological propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
  if [ "$2" = lake ]; then
    GITHUB_OUTPUT=/tmp/o bash "$0" build; grep -q state=done /tmp/o; echo "modules built again: $(grep -c Built /tmp/build.log || true)"
    P=$(lake env printenv LEAN_PATH)
  else
    P="/tmp/x/oleans:$(lake env printenv LEAN_PATH)"; export LEAN_PATH=$P
    for m in Submission Solution; do lean -DautoImplicit=false $m.lean -o /tmp/x/oleans/$m.olean; done
  fi
  export LEAN_PATH=$P
  time "$(lean --print-prefix)/bin/leanexport" Solution -- $names | tee >(wc > /tmp/wc.txt) >(grep -c sorryAx > /tmp/sorry.txt || true) | zstd -T0 -3 -q -c > /tmp/solution.ndjson.zst
  sleep 5; echo "export: $(cat /tmp/wc.txt) lines/words/bytes, sorryAx mentioned $(cat /tmp/sorry.txt) times"; ls -lh /tmp/solution.ndjson.zst ;;
checker)
  # Exactly the commands that `lake comparator --paranoid` starts, one per machine.
  f=/tmp/solution.ndjson; zstd -dc < /tmp/in/solution.ndjson.zst > $f && rm -rf /tmp/in; ls -lh $f; free -g; df -h /
  b="$(dirname "$(lean --print-prefix)/bin/x")"
  case "$2" in
    leanchecker*) a="--silent --from-export $f" ;;
    lean4lean) a="--import $f" ;;
    nanoda_bin) a=/tmp/n.json
      echo "{\"export_file_path\":\"$f\",\"nat_extension\":true,\"num_threads\":4,\"permitted_axioms\":[\"propext\",\"Quot.sound\",\"Classical.choice\"],\"string_extension\":true,\"unpermitted_axiom_hard_error\":false,\"use_stdin\":false}" > $a ;;
    *) a="--progress=20000 $f" ;;
  esac
  ulimit -s unlimited || true
  (while sleep 60; do free -m | awk 'NR==2{printf "used %d MB\n",$3}'; done) & M=$!; trap "kill $M" EXIT
  set +e; time "$b/$2" $a; rc=$?; echo "$2: exit code $rc"; exit $rc ;;
discover)
  rm -rf /tmp/logs; git clone -q --depth 1 --branch leaneval-logs "https://x-access-token:$GH_TOKEN@github.com/$GITHUB_REPOSITORY" /tmp/logs 2>/dev/null \
    || { git init -q -b leaneval-logs /tmp/logs; git -C /tmp/logs remote add origin "https://x-access-token:$GH_TOKEN@github.com/$GITHUB_REPOSITORY"; }
  git -C /tmp/logs config user.name "github-actions[bot]"; git -C /tmp/logs config user.email "41898282+github-actions[bot]@users.noreply.github.com"
  LEAN_PATH=$(lake env printenv LEAN_PATH) python3 ci/discover.py 300 4 ;;
judge)
  sudo apt-get update -q && sudo apt-get install -y -q bubblewrap
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
  cd "$WS"
  sha256sum Challenge.lean Solution.lean comparator.json | tee /tmp/comparator.log
  LEAN_NUM_THREADS=3 lake comparator --config comparator.json --paranoid 2>&1 | tee -a /tmp/comparator.log
  grep -q 'Your solution is okay!' /tmp/comparator.log ;;
esac
