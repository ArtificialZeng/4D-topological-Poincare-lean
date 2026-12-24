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
judge)
  sudo apt-get update -q && sudo apt-get install -y -q bubblewrap
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
  cd "$WS"
  sha256sum Challenge.lean Solution.lean comparator.json | tee /tmp/comparator.log
  LEAN_NUM_THREADS=3 lake comparator --config comparator.json --paranoid 2>&1 | tee -a /tmp/comparator.log
  grep -q 'Your solution is okay!' /tmp/comparator.log ;;
esac
