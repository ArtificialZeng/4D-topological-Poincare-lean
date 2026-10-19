from pathlib import Path
import json, os, subprocess
p = Path(__file__).resolve().parent
e = json.loads((p / 'environment.json').read_text())
r = subprocess.run([e['lean'], '--root=' + str(p), str(p / 'ScopeCalibration.lean'),
                    '-o', str(p / 'objects/ScopeCalibration.olean')],
                   cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']))
raise SystemExit(r.returncode)
