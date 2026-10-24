"""Write SUPPLIER_PINS.json for CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1.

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
OWNED = ['LowSpinePi1Target', 'LowSpinePi1Raw', 'LowSpineCollar', 'PathPushoff', 'BlockFlatPieces', 'CollarSurjectivity', 'LowSpinePi1', 'GateLowSpinePi1']
DIRECT = {  # module: (git worktree, commit)
    'ThreeStageMeridianTarget': ('/Users/zeng/Lean4D-worktrees/claude', 'fc2b4231c'),
    'ThreeStageMeridian': ('/Users/zeng/Lean4D-worktrees/claude', 'c36e60cbb'),
    'SpineFaithful': ('/Users/zeng/Lean4D-worktrees/claude', '79a46b775'),
    'ChildTorus': ('/Users/zeng/Lean4D-worktrees/claude', 'e1a492a58'),
    'MeridianFilling': ('/Users/zeng/Lean4D-worktrees/claude', '4e0b93ed5'),
    'StageRetainedBoundaryLocal': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'd6dc3bf60'),
    'PositiveRayOpen': ('/Users/zeng/Lean4D-worktrees/claude-q', 'f83202f09'),
    'KinkyBlockCylinderMain': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'dbd9f7237'),
    'KinkyBlockCylinderMap': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'dbd9f7237'),
    'KinkyBlockCylinderPositive': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'dbd9f7237'),
    'KinkyBlockCylinderDescent': ('/Users/zeng/Lean4D-worktrees/codex-desk', 'dbd9f7237'),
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
out = {'environment_sha256': hashlib.sha256(env_bytes).hexdigest(), 'policy': 'direct suppliers only (efficiency clause); canonical stable435 Poincare4D (InfiniteCorrected, CoreFramedTubeBridge, FinitePeripheralHomotopy, FiniteCorrectedOuterMark, FiniteKinkRetraction), DG SquareBoundary and Mathlib used directly (stable435, not re-hashed)',
       'objects': objects, 'own': own}
open(os.path.join(root, 'SUPPLIER_PINS.json'), 'w').write(json.dumps(out, indent=2) + '\n')
for m, d in objects.items():
    print(m, d['commit'], d['matching_receipt'], d['source_equals_commit_blob'], d['source_equals_live'])
