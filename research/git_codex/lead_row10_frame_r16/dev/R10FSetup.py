"""Recreate the lead-tool environment from the pinned predecessor scopes."""
import json
import pathlib
import subprocess

root = pathlib.Path('/Users/zeng/Lean4D-worktrees')
scope = pathlib.Path(__file__).resolve().parents[1]
canonical = root / 'codex-desk/research/git_codex/lead_retained_geometry_r4_canonical'
anchored = root / 'codex-desk/research/git_codex/lead_h1_frontier_anchored_realization'
h45 = root / 'integration/research/git_claude/lead_h45_design'
base = canonical / 'environment/environment.json'

def paths(env):
    return json.loads(env.read_text())['LEAN_PATH'].split(':')

extras = [str(root / 'integration/research' / p / 'objects') for p in (
    'git_codex/lead_collar_endpoint', 'git_codex/lead_actual_alpha_proofs',
    'git_claude/ideal_step_three', 'git_claude/lead_beta_capped_layers',
    'git_claude/lead_h45_design', 'git_claude/lead_h3_design', 'git_claude/lead_h2_export_r5')]
for supplier in (anchored, h45):
    extras.extend(p for p in paths(supplier / 'environment/environment.json')
                  if p not in paths(base) and 'lead_unified_environment' not in p
                  and pathlib.Path(p).is_dir() and not p.startswith(str(root / 'claude-q/research/git_claude/lead_h45_design')))
tool = root / 'claude/research/git_claude/top_down_skeleton/dispatch/tools/mkscope_from.py'
subprocess.run(['python3', str(tool), str(scope), 'Row 10 named-leaf frame on canonical R4', str(base), *extras], check=True)
