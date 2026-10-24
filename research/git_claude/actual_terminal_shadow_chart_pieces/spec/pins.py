"""Write SUPPLIER_PINS.json for CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES.

Under the contract's efficiency clause, only the DIRECT suppliers are pinned: the module imported by an owned module,
and the modules whose names the gate requires. Each pin records:
- the path resolved through the scope's LEAN_PATH (first match wins) and its olean sha256;
- the supplier receipt whose recorded `olean_sha256` equals it;
- whether that receipt's source equals the blob at the supplier's committed SHA and the live file.

There is no transitive census. Owned modules record source and olean sha256."""
import glob, hashlib, json, os, subprocess
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
env_bytes = open(os.path.join(root, 'environment/environment.json'), 'rb').read()
path = json.loads(env_bytes)['LEAN_PATH'].split(':')
OWNED = ['TerminalShadowChartPiecesTarget', 'TerminalShadowChartPiecesRaw', 'TerminalShadowChartPieces',
         'GateTerminalShadowChartPieces']
DIRECT = {  # module: (git worktree, commit)
    'TerminalCompactChartMain': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'b8153fb6f'),
    'TerminalCompactChartCore': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'b8153fb6f'),
    'TerminalCompactChartTarget': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'b8153fb6f'),
    'InteriorPhysicalReadout': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'b8153fb6f'),
    'TerminalShadowSmoothLocal': ('/Users/zeng/Lean4D-worktrees/codex-desk', '7f21f0039'),
    'TerminalShadowSmoothGeometry': ('/Users/zeng/Lean4D-worktrees/codex-desk', '7f21f0039'),
    'TerminalShadowSmoothMain': ('/Users/zeng/Lean4D-worktrees/codex-desk', '7f21f0039'),
    'TerminalRayBlockInterior': ('/Users/zeng/Lean4D-worktrees/claude-q', 'af868319e'),
}
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
objects = {}
for m, (repo, commit) in DIRECT.items():
    hit = next(os.path.join(d, m + '.olean') for d in path if os.path.exists(os.path.join(d, m + '.olean')))
    scope = os.path.dirname(os.path.dirname(hit))
    digest = sha(hit)
    rec = None
    for r in sorted(glob.glob(os.path.join(scope, 'build', m + '-*.json'))):
        d = json.load(open(r))
        if d.get('olean_sha256') == digest:
            rec = (os.path.relpath(r, scope), d)
    assert rec, m
    rel = os.path.relpath(os.path.join(scope, 'source', m + '.lean'), repo)
    blob = subprocess.run(['git', '-C', repo, 'show', commit + ':' + rel], capture_output=True).stdout
    objects[m] = {'path': hit, 'olean_sha256': digest, 'matching_receipt': rec[0], 'commit': commit,
                  'receipt_source_sha256': rec[1]['source_sha256'],
                  'source_equals_commit_blob': hashlib.sha256(blob).hexdigest() == rec[1]['source_sha256'],
                  'source_equals_live': sha(os.path.join(scope, 'source', m + '.lean')) == rec[1]['source_sha256']}
own = {m: {'source_sha256': sha(os.path.join(root, 'source', m + '.lean')),
           'olean_sha256': sha(os.path.join(root, 'objects', m + '.olean'))} for m in OWNED}
out = {'environment_sha256': hashlib.sha256(env_bytes).hexdigest(), 'policy': 'direct suppliers only (efficiency clause)',
       'objects': objects, 'own': own}
open(os.path.join(root, 'SUPPLIER_PINS.json'), 'w').write(json.dumps(out, indent=2) + '\n')
for m, d in objects.items():
    print(m, d['commit'], d['matching_receipt'], d['source_equals_commit_blob'], d['source_equals_live'])
