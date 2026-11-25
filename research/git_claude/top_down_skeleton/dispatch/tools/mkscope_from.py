#!/usr/bin/env python3
"""Lead tool: create a worker scope whose environment is a given base environment with the scope's own objects first.

usage: mkscope_from.py <new scope> <purpose> <base environment.json> [extra LEAN_PATH dir ...]

The official build script and the probe runner are the ones of mkscope.py. LEAN_PATH = scope/objects, then the
extra directories, then the base path unchanged (so the base scope's own modules stay importable). The lead must
still run an import probe in the new scope before a worker is launched there."""
import json, pathlib, subprocess, sys
scope = pathlib.Path(sys.argv[1]); purpose = sys.argv[2]; base = pathlib.Path(sys.argv[3]); extra = sys.argv[4:]
here = pathlib.Path(__file__).resolve().parent
subprocess.run(['python3', str(here / 'mkscope.py'), str(scope), purpose], check=True, capture_output=True)
b = json.loads(base.read_text()); e = json.loads((scope / 'environment/environment.json').read_text())
path = [str(scope / 'objects')]
for p in extra + b['LEAN_PATH'].split(':'):
    if p and p not in path: path.append(p)
e['lean'] = b['lean']; e['LEAN_PATH'] = ':'.join(path); e['base_environment'] = str(base)
if 'max_seconds' in b: e['max_seconds'] = b['max_seconds']   # a nested scope keeps the time cap of its base (round 18: 900 s)
(scope / 'environment/environment.json').write_text(json.dumps(e, indent=1) + '\n')
print('scope ready:', scope, 'LEAN_PATH entries:', len(path))
