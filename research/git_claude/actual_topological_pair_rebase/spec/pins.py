"""Write SUPPLIER_PINS.json: exact sha256 of every supplier source/object this scope imports or replays, resolved
through THIS scope's LEAN_PATH (first hit), plus the uncommitted root collar candidate with its own receipts."""
import hashlib, json, os, subprocess
S = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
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
for mod in ['TopologicalPairRebaseTarget', 'TopologicalPairRebaseRaw', 'OriginalTwoHandleClosedGluing', 'ClosedGluing',
            'OriginalTwoHandleOverlap', 'StrongComposition', 'TwoHandleIncidence', 'TwoHandleLower', 'FaceUnion',
            'CollarPackage', 'CollarCore', 'ReferenceCaps', 'Correction', 'IsolationCore', 'Collar',
            'OpenSubsetIdentityExtension', 'TopologicalCollarTarget', 'TopologicalCollarCore',
            'ActualFlowCollarTarget', 'ActualFlowCollarCore']:
    f = first(mod + '.olean')
    out['objects'][mod] = {'path': f, 'sha256': fsha(f)}
SPEC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_topological_pair_rebase_spec/source/'
for name in ['TopologicalPairRebaseTarget.lean', 'TopologicalPairRebaseRaw.lean']:
    out['sources']['spec/' + name] = {'commit': '64d7909b5', 'sha256': fsha(SPEC + name)}
REPLAY = 'research/git_claude/actual_original_two_handle_incidence/source/OriginalTwoHandleOverlap.lean'
blob = subprocess.check_output(['git', '-C', REPO, 'show', '5ae5ce1db:' + REPLAY])
out['sources']['replayed ' + REPLAY] = {'commit': '5ae5ce1db', 'sha256': sha(blob)}
ROOT = '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_topological_collar_extension/'
root = {'status': 'root candidate, UNCOMMITTED at pin time (handoff integration d5ea1e72f); exact bytes pinned',
        'sources': {}, 'receipts': {}}
for name in ['TopologicalCollarTarget', 'TopologicalCollarCore', 'ActualFlowCollarTarget', 'ActualFlowCollarCore']:
    root['sources'][name] = fsha(ROOT + 'source/' + name + '.lean')
for rec in ['TopologicalCollarTarget-003', 'TopologicalCollarCore-002', 'ActualFlowCollarTarget-001',
            'ActualFlowCollarCore-002']:
    r = json.load(open(ROOT + 'build/' + rec + '.json'))
    mod = rec.rsplit('-', 1)[0]
    assert r['exit_code'] == 0 and r['watchdog_reason'] is None, rec
    assert r['source_sha256'] == root['sources'][mod], ('source drift', rec)
    root['receipts'][rec] = {'exit_code': r['exit_code'], 'source_sha256': r['source_sha256'],
                             'receipt_sha256': fsha(ROOT + 'build/' + rec + '.json')}
out['root_topological_collar_candidate'] = root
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
