#!/usr/bin/env python3
"""Lock the actual import closure before/after the scoped author Lean gate.

Old mathematical acceptance is inherited from the exact historical root receipt.
Additional modules imported by the native audit's `import Lean` are pinned
official-toolchain infrastructure, not newly accepted mathematical producers.
Large reproducible lock inventories stay local; the compact receipt binds them.
"""
import argparse
import datetime
import hashlib
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

TASK = 'CX102-TARGET-FACTORIZATION'
R = Path(__file__).resolve().parent
W = R.parents[2]
CFG = json.loads((W / 'coord/LOCAL_ENVIRONMENT.json').read_text())
ROOT = Path(CFG['legacy_root'])
OLD = ROOT / 'research/parallel_codex/local_regular_ambient_factorization_review'
EV = R / 'evidence'
NAMES = ['GenericLocalRegularFactorization', 'GenericFiniteFactorizationCover',
         'CX102GenericFactorizationAudit']


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def read(p):
    return json.loads(Path(p).read_text())


def save(p, d):
    Path(p).write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')


def uncomment(s):
    out = []
    depth = i = 0
    string = False
    while i < len(s):
        if depth:
            if s.startswith('/-', i):
                depth += 1
                i += 2
            elif s.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                if s[i] == '\n':
                    out.append('\n')
                i += 1
        elif string:
            out.append(s[i])
            if s[i] == '\\' and i + 1 < len(s):
                i += 1
                out.append(s[i])
            elif s[i] == '"':
                string = False
            i += 1
        elif s.startswith('/-', i):
            depth = 1
            i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i)
            i = len(s) if j < 0 else j
        else:
            string = s[i] == '"'
            out.append(s[i])
            i += 1
    assert depth == 0
    return ''.join(out)


def imports(p):
    ds = []
    prelude = False
    for line in uncomment(p.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module':
            continue
        if line == 'prelude':
            prelude = True
            continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m:
            break
        ds.extend(m[1].split())
    if not prelude and 'Init' not in ds:
        ds.insert(0, 'Init')
    return ds


def inventories():
    controls = {}

    def lock(p, expected=None):
        p = Path(p).resolve()
        h = sha(p)
        if expected is not None:
            assert h == expected, ('receipt/artifact drift', str(p), h, expected)
        controls[str(p)] = h

    rec = read(OLD / 'root-acceptance.json')
    assert rec['status'] == 'ROOT_ACCEPTED'
    lock(OLD / 'root-acceptance.json')
    lock(OLD / 'verification.json', rec['verification_sha256'])
    lock(OLD / 'REPORT.md', rec['report_sha256'])
    lock(OLD / 'FINAL_REVIEW_FREEZE.json', rec['final_freeze_sha256'])
    frozen = read(OLD / 'FINAL_REVIEW_FREEZE.json')
    for n, h in frozen['files'].items():
        lock(OLD / n, h)
    # Check the exact direct prerequisite receipt chains recorded by this root.
    receipts = read(OLD / 'evidence/prerequisite-receipts.json')
    for d in receipts.values():
        for key in ['root_receipt', 'verification', 'final_freeze']:
            lock(ROOT / d[key], d[key + '_sha256'])
        subrec = read(ROOT / d['root_receipt'])
        assert subrec['status'] == 'ROOT_ACCEPTED'
    pairs = read(OLD / 'evidence/accepted-prerequisite-pairs.json')
    historical = read(OLD / 'evidence/hashes-before.json')
    assert historical == read(OLD / 'evidence/hashes-after.json')
    sf = read(OLD / 'SOURCE_FREEZE.json')
    fiber = sf['sources']['RegularFamilyFibers']
    lock(ROOT / fiber['source'], fiber['sha256'])
    tool = Path(CFG['lean'])
    lock(tool, historical[str(tool.relative_to(ROOT))])
    for p in [Path(__file__), R / 'environment.json', W / 'tools/lean_check.py',
              W / 'coord/tasks' / (TASK + '.md'), W / 'coord/LOCAL_ENVIRONMENT.json']:
        lock(p)
    ecfg = read(R / 'environment.json')
    lock(ecfg['source_of_baseline_environment'], ecfg['source_of_baseline_environment_sha256'])
    paths = [tool.parent.parent / 'lib/lean', *map(Path, ecfg['LEAN_PATH'].split(':'))]
    assert not any('finite_fixed_factorization_cover/evidence/objects' in str(p) or
                   'local_regular_ambient_factorization_review/evidence/objects' in str(p)
                   for p in paths)
    sources, headers, objects, kinds, manifests = {}, {}, {}, {}, {}
    lib = tool.parent.parent / 'lib/lean'
    src = tool.parent.parent / 'src/lean'

    def visit(n):
        if n in sources:
            return
        if n in NAMES:
            p, kind = R / (n + '.lean'), 'fresh_owned'
        elif n == 'RegularFamilyFibers':
            p, kind = ROOT / fiber['source'], 'root_accepted_fiber'
        elif n in pairs:
            p, kind = ROOT / pairs[n]['source'], 'root_accepted_dependency'
            lock(p, pairs[n]['source_sha256'])
        else:
            assert n.split('.')[0] in ['Init', 'Lean', 'Std'], ('unaccepted mathematical module', n)
            p, kind = src / (n.replace('.', '/') + '.lean'), 'official435_audit_infrastructure'
        assert p.is_file(), (n, p)
        sources[n], kinds[n] = str(p.resolve()), kind
        lock(p)
        headers[n] = imports(p)
        if n not in NAMES:
            rel = n.replace('.', '/') + '.olean'
            obj = next((x / rel for x in paths if (x / rel).is_file()), None)
            assert obj is not None, ('missing object', n)
            if n in pairs:
                assert obj.resolve() == Path(pairs[n]['accepted_loader']['resolved_path']).resolve()
                lock(obj, pairs[n]['accepted_loader']['sha256'])
                for q, h in pairs[n]['artifacts'].items():
                    lock(ROOT / q, h)
            elif n == 'RegularFamilyFibers':
                lock(obj, frozen['files']['evidence/objects/RegularFamilyFibers.olean'])
            else:
                assert obj.resolve().is_relative_to(lib.resolve())
            objects[n] = str(obj.resolve())
            family = {obj, *obj.parent.glob(obj.name + '.*'),
                      *obj.parent.glob(obj.stem + '.ir*'), *obj.parent.glob(obj.stem + '.ilean')}
            for q in family:
                if q.is_file():
                    lock(q)
            manifests[n] = dict(source=sources[n], source_sha256=sha(p),
                                object=objects[n], object_sha256=sha(obj), inherited=kind)
        for d in headers[n]:
            visit(d)

    for n in NAMES:
        visit(n)
    assert 'LocalRegularAmbientFactorization' not in sources
    assert 'FiniteFixedFactorizationCover' not in sources
    assert all(n in sources for n in ['NearbyRegularImmersion', 'LocalAmbientExtensionInOpen',
                                     'ParameterFibers', 'LashofHandleContract', 'RegularFamilyFibers'])
    return dict(controls=controls, sources=sources, headers=headers, objects=objects,
                kinds=kinds, manifests=manifests, direct_root_receipts=receipts)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('phase', choices=['before', 'after'])
    ap.add_argument('--gate')
    a = ap.parse_args()
    EV.mkdir(exist_ok=True)
    data = inventories()
    if a.phase == 'before':
        save(EV / 'locks-before.json', data)
        print(json.dumps(dict(status='LOCKED_BEFORE', files=len(data['controls']),
                              modules=len(data['sources']), kinds=dict(Counter(data['kinds'].values())))))
        return
    before = read(EV / 'locks-before.json')
    assert data == before, 'Source/dependency/control drift across fresh gate'
    gate = Path(a.gate).resolve()
    assert gate.is_relative_to(W / 'coord/milestones' / TASK)
    v = read(gate / 'verification.json')
    assert v['status'] == 'AUTHOR_KERNEL_PASS_PENDING_PEER'
    assert [s['module'] for s in v['sources']] == NAMES
    actual = dict(read(gate / 'actual-loader.json'))
    assert set(actual) == set(data['sources']), ('actual/header closure mismatch',
        sorted(set(actual) - set(data['sources'])), sorted(set(data['sources']) - set(actual)))
    for n, obj in data['objects'].items():
        assert Path(actual[n]).resolve() == Path(obj).resolve(), ('loader mismatch', n)
    for s in v['sources']:
        assert sha(W / s['path']) == s['sha256']
    for p, h in v['target_object_hashes'].items():
        assert sha(W / p) == h
    assert all(r['exit_code'] == 0 for r in v['runs'])
    assert all(not r['diagnostics'] for r in v['runs'][:2]), 'Mathematical source diagnostics'
    decls = [l.split('\t') for l in (gate / 'axioms.txt').read_text().splitlines()
             if l.startswith('DECL\t')]
    assert len(decls) == v['all_owned_count']
    save(EV / 'locks-after.json', data)
    save(EV / 'source-object-pairs.json', data['manifests'])
    summary = dict(status='AUTHOR_PROVENANCE_LOCK_PASS_PENDING_OPPOSITE_REVIEW',
        recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), task=TASK,
        gate=str(gate.relative_to(W)), gate_sha256=sha(gate / 'verification.json'),
        source_object_pair_count=len(data['manifests']), module_count=len(actual),
        module_kinds=dict(Counter(data['kinds'].values())), locked_files=len(data['controls']),
        all_owned=len(decls), private=sum(d[4] == 'true' for d in decls),
        internal_including_private=sum(d[3] == 'true' for d in decls),
        public=sum(d[4] != 'true' for d in decls), generated_and_private_enumerated=True,
        axioms=['propext', 'Classical.choice', 'Quot.sound'],
        own_axiom_unsafe_partial_implemented_by_rejected=True,
        root_receipt=str(OLD / 'root-acceptance.json'), root_receipt_sha256=sha(OLD / 'root-acceptance.json'),
        inherited_acceptance='Exact historical mathematical source/object pairs and accepted fiber; no old proof rebuild or recensus. Extra Lean/Std modules are official435 audit infrastructure, not additional root-accepted mathematics.',
        old_target_imported=False, old_target_prefixes_removed=True,
        actual_loader_equals_recursive_source_headers=True,
        files_unchanged_before_after=True, sources=v['sources'],
        target_objects=v['target_object_hashes'], tool_version=v['tool_version'], tool_sha256=v['tool_sha256'],
        raw_inventories={str(p.relative_to(W)): dict(sha256=sha(p), bytes=p.stat().st_size)
                         for p in [EV / 'locks-before.json', EV / 'locks-after.json', EV / 'source-object-pairs.json']},
        author_only=True, independent_semantic_review=False, second_mathematical_acceptance=False,
        canonical_integration=False, original_poincare_complete=False)
    save(R / 'provenance-summary.json', summary)
    print(json.dumps({k:summary[k] for k in ['status', 'module_count', 'locked_files', 'all_owned', 'module_kinds']}))


if __name__ == '__main__':
    main()
