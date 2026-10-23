"""Write SUPPLIER_PINS.json: exact sha256 of every supplier source/object this scope imports or replays, resolved
through THIS scope's LEAN_PATH (first hit), plus the replayed T1 proof text and the SEALED root collar (bae141802)."""
import hashlib, json, os, subprocess
S = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
ROOTREPO = '/Users/zeng/Lean4D-worktrees/codex-desk'
sha = lambda b: hashlib.sha256(b).hexdigest()
fsha = lambda p: sha(open(p, 'rb').read())
env = json.load(open(os.path.join(S, 'environment/environment.json')))
path = env['LEAN_PATH'].split(':')

def first(rel):
    for d in path:
        f = os.path.join(d, rel)
        if os.path.exists(f):
            return f
    raise SystemExit('unresolved ' + rel)

out = {'environment_sha256': fsha(os.path.join(S, 'environment/environment.json')), 'objects': {}, 'sources': {}}
for mod in ['TopologicalPairRebaseTarget', 'CompositionTarget', 'StrongComposition', 'OriginalTwoHandleClosedGluing',
            'ClosedGluing', 'TwoHandleIncidence', 'TwoHandleLower', 'FaceUnion', 'CollarPackage', 'Collar',
            'RebaseOverlap', 'RebasePackage', 'ActualFlowCollarTarget', 'ActualFlowCollarCore',
            'TopologicalCollarTarget', 'TopologicalCollarCore', 'HandleReparam', 'ReferencePairModel',
            'DifferentialGeometry/Topology/Attachment/Union', 'DifferentialGeometry/Topology/Manifold/Attachment/AdjunctionInjectivity']:
    f = first(mod + '.olean')
    out['objects'][mod] = {'path': f, 'sha256': fsha(f)}
T1SPEC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_topological_pair_rebase_spec/source/TopologicalPairRebaseTarget.lean'
out['sources']['T1 frozen target'] = {'path': T1SPEC, 'commit': '64d7909b5', 'sha256': fsha(T1SPEC)}
for rev, p in [('15af2953e', 'research/git_claude/actual_topological_pair_rebase/source/PairRebaseProof.lean')]:
    blob = subprocess.check_output(['git', '-C', REPO, 'show', rev + ':' + p])
    out['sources']['replayed ' + p] = {'commit': rev, 'sha256': sha(blob)}
ROOT = 'research/git_codex/actual_topological_collar_extension/source/'
root = {'commit': 'bae141802', 'review': '7b3bcbb3 PASS (root)', 'sources': {}}
for name in ['TopologicalCollarTarget', 'TopologicalCollarCore', 'ActualFlowCollarTarget', 'ActualFlowCollarCore']:
    blob = subprocess.check_output(['git', '-C', ROOTREPO, 'show', 'bae141802:' + ROOT + name + '.lean'])
    disk = fsha(os.path.join(ROOTREPO, ROOT + name + '.lean'))
    assert sha(blob) == disk, ('root source differs from sealed commit', name)
    root['sources'][name] = disk
out['root_topological_collar_sealed'] = root
own = {}
for name in sorted(os.listdir(os.path.join(S, 'source'))):
    if name.endswith('.lean'):
        mod = name[:-5]
        o = os.path.join(S, 'objects', mod + '.olean')
        own[mod] = {'source_sha256': fsha(os.path.join(S, 'source', name)),
                    'olean_sha256': fsha(o) if os.path.exists(o) else None}
out['own'] = own
open(os.path.join(S, 'SUPPLIER_PINS.json'), 'w').write(json.dumps(out, indent=2, ensure_ascii=False) + '\n')
print('ok', len(out['objects']), len(own))
