#!/usr/bin/env python3
"""Map flat-namespace research modules to source files using environment.json LEAN_PATH."""
import json, os

env = json.load(open("/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/universe_actual_puncture_smoothing/environment.json"))
lp = env['LEAN_PATH'].split(':')

# Each objects dir -> source dir = strip trailing '/objects' (or '/build').
src_dirs = []
for p in lp:
    p = p.rstrip('/')
    if p.endswith('/objects'):
        src_dirs.append(p[:-len('/objects')])
    elif p.endswith('/build'):
        src_dirs.append(p[:-len('/build')])
    # also compatibility, evidence subdirs
    for suffix in ['/compatibility', '/overlay']:
        if p.endswith(suffix):
            src_dirs.append(p[: -len(suffix)])
print(f"{len(src_dirs)} candidate source dirs")

# module -> file map (first hit in priority order)
module_map = {}
def index_dir(d, seen_dirs):
    real = os.path.realpath(d) if os.path.exists(d) else None
    if not real or real in seen_dirs:
        return
    seen_dirs.add(real)
    if not os.path.isdir(d):
        return
    for fn in os.listdir(d):
        if fn.endswith('.lean'):
            mod = fn[:-5]
            full = os.path.join(d, fn)
            if mod not in module_map:
                module_map[mod] = full

seen = set()
for d in src_dirs:
    if os.path.isdir(d):
        index_dir(d, seen)

print(f"{len(module_map)} modules indexed")
# print the 20 modules we care about
targets = ['UniverseActualPunctureSmoothing','ActualPunctureSmoothing','TopologicalUniverseReduction',
           'SmoothAtlasTransport','UniverseReductionContract','SmoothAtlasTransportContract',
           'ActualHistoryGrouping','EnumerationCompletion','FiniteRunPrefixCompletion',
           'ActualPunctureConstructedStages','GroupedStagesSmoothingConsumer']
for t in targets:
    print(t, '->', module_map.get(t, 'MISSING'))
