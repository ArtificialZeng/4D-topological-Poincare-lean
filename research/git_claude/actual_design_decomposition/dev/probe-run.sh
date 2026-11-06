#!/bin/zsh
# usage: run.sh File.lean [out.olean]  (scratch probe, no receipt; every run archived with source+log)
ROOT=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_design_decomposition
P=/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad/probe12
L=$(python3 -c "import json;print(json.load(open('$ROOT/environment/environment.json'))['lean'])")
LP=$(python3 -c "import json;print(json.load(open('$ROOT/environment/environment.json'))['LEAN_PATH'])")
cd $P
n=$(ls runs | wc -l | tr -d ' '); tag=$(printf "%03d" $((n+1)))-${1:r}
mkdir -p runs/$tag; cp "$1" runs/$tag/
if [ -n "$2" ]; then
  LEAN_PATH="$P/objs:$LP" /usr/bin/time -l "$L" -DmaxHeartbeats=8000000 -o "$P/objs/$2" "$1" > runs/$tag/log.txt 2>&1
else
  LEAN_PATH="$P/objs:$LP" "$L" -DmaxHeartbeats=8000000 "$1" > runs/$tag/log.txt 2>&1
fi
echo "exit=$? run=$tag" >> runs/$tag/log.txt
grep -v "^ *[0-9]* *\(page\|block\|signals\|messages\|voluntary\|involuntary\|instructions\|cycles\|average\|integral\|swaps\|peak\)" runs/$tag/log.txt
