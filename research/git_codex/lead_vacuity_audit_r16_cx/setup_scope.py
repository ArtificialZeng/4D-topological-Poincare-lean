from pathlib import Path
import json
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[3]
tool = root / 'claude/research/git_claude/top_down_skeleton/dispatch/tools/mkscope_from.py'
def env(branch, project, suffix=''):
    return root / branch / 'research/git_codex' / project / suffix / 'environment/environment.json'
def paths(record):
    return [Path(x) for x in json.loads(record.read_text())['LEAN_PATH'].split(':')]

base = env('codex', 'lead_row4_b4b_r16_cx', 'native')
peers = [
    env('codex-4', 'lead_b7a_pinned_counterexample'),
    env('codex-2', 'lead_row4_refreeze_r16_cx'),
    env('codex-3', 'lead_h2_b2_chain_r16'),
    env('codex-4', 'lead_retained_geometry_r4_cx'),
]
original = set(paths(base))
extras = []
for peer in peers:
    for path in paths(peer):
        if path in original or path in extras or (path / 'Poincare4D').exists():
            continue
        if path.is_dir() and any(path.glob('*.olean')):
            extras.append(path)
subprocess.run(['python3', str(tool), str(here), 'R16 frozen input vacuity audit', str(base), *map(str, extras)], check=True)
