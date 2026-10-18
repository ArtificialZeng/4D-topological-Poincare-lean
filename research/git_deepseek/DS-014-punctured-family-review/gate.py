#!/usr/bin/env python3
"""Independent frozen-source kernel/provenance gate for DS-014.

Compiles the two frozen Codex modules, in order, into an EMPTY scope-owned
prefix with only the published read-only peer prefixes behind it.  Audits every
stored/indexed declaration of the two new modules (private/generated included)
for safety flags and standard-three transitive axioms.  Records the actual
loader, source/object/native-family closure and read-only-prefix immutability.

This is a review gate, not an author claim and not root acceptance.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback

ROOT = Path('/Users/zeng/Lean4D-worktrees/deepseek-5')
SCOPE = ROOT / 'research/git_deepseek/DS-014-punctured-family-review'
PEER = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/pure_end_corridor_peer')
PEER_FRESH = PEER / 'formal_02/objects'          # accepted PureEndCorridor fresh objects
PEER_OLD = PEER / 'formal_01/old_objects'        # accepted old alias bank (incl. DS003 alias)
FRESH = SCOPE / 'fresh/objects'
LOGS = SCOPE / 'fresh/logs'
EVID = SCOPE / 'evidence'
SOURCES = SCOPE / 'sources'
TOOL = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182'
            '/toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
TOOL_SHA = 'd1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
EXPECT_SOURCES = {
    'PuncturedRadialStemFamily': ('a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9', 172),
    'PuncturedRegularRayFamily': ('07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f', 87),
}
EXPECT_OBJECTS = {
    'PuncturedRadialStemFamily': '220f4ecf315b215669c74f7943498aea79cb1148c09711dd948645bcf224a7a5',
    'PuncturedRegularRayFamily': '1cbc3d25bd542fcfa2e552dd089458a9d33be314793d00fe619e45aaae5db965',
}
PEER_PURE_END_SHA = 'b6bd84f670bc55a20d95c6f40f1a538177b73fa02c3106d6391e6c02b2dc15c6'
PEER_PURE_END_OBJ = '46db24116d4964f7f7697938a41665b77ed6438165f8b19541e814b9a1259c6d'
TARGETS = ['PuncturedRadialStemFamily', 'PuncturedRegularRayFamily']
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def save(name, obj):
    (EVID / name).write_text(json.dumps(obj, indent=2) + '\n')


def digest(rows):
    return hashlib.sha256(json.dumps(rows, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def prefix_manifest(root):
    """Cheap immutable-tree control: raw link target + followed size/mtime."""
    rows = []
    for dp, dn, fn in os.walk(root, followlinks=False):
        dn.sort()
        for name in sorted(fn):
            p = Path(dp) / name
            rel = str(p.relative_to(root))
            if p.is_symlink():
                tgt = os.readlink(p)
                st = p.stat()
                rows.append([rel, 'L', tgt, st.st_size, st.st_mtime_ns])
            else:
                st = p.stat()
                rows.append([rel, 'F', None, st.st_size, st.st_mtime_ns])
    return rows


def run(label, cmd, cwd, env, stdin_text=None):
    st = time.monotonic()
    r = subprocess.run(cmd, cwd=cwd, env=env, input=stdin_text,
                       text=True, capture_output=True, timeout=900)
    txt = r.stdout + r.stderr
    (LOGS / (label + '.log')).write_text(txt)
    rec = {'label': label, 'argv': cmd, 'cwd': str(cwd), 'exit_code': r.returncode,
           'seconds': time.monotonic() - st, 'output_bytes': len(txt.encode()),
           'warnings': len(re.findall(r'\bwarning:', txt)),
           'log': str(LOGS / (label + '.log')), 'log_sha256': sha(LOGS / (label + '.log'))}
    return rec, txt


def main():
    started = time.time()
    EVID.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(parents=True, exist_ok=True)
    state = {'phase': 'init', 'status': 'IN_PROGRESS', 'at': datetime.now(timezone.utc).isoformat(),
             'worktree': str(ROOT), 'branch': subprocess.check_output(
                 ['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip(),
             'head_at_start': subprocess.check_output(
                 ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()}
    save('gate-status.json', state)
    try:
        # ---------- tool and source identity ----------
        state['phase'] = 'identity'
        assert TOOL.is_file() and sha(TOOL) == TOOL_SHA, 'official tool hash mismatch'
        base = {k: v for k, v in os.environ.items()
                if k in {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP',
                         'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
        base['PYTHONDONTWRITEBYTECODE'] = '1'
        version = subprocess.check_output([str(TOOL), '--version'], env=base, text=True).strip()
        assert 'version 4.35.0,' in version, version
        sources = {}
        for m, (expect, lines) in EXPECT_SOURCES.items():
            p = SOURCES / (m + '.lean')
            assert p.is_file(), p
            got = sha(p)
            assert got == expect, (m, got)
            assert len(p.read_text().splitlines()) == lines
            sources[m] = {'path': str(p), 'sha256': got, 'lines': lines,
                          'physical_frozen_original': str({
                              'PuncturedRadialStemFamily': Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_radial_stem_family/sources/PuncturedRadialStemFamily.lean'),
                              'PuncturedRegularRayFamily': Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_regular_ray_family/sources/PuncturedRegularRayFamily.lean')}[m]),
                          'copied_bytes_unchanged': True}
        assert len(list(FRESH.iterdir())) == 0, 'fresh target prefix must be EMPTY'
        read_only = {'peer_formal_02_objects': PEER_FRESH, 'peer_formal_01_old_objects': PEER_OLD}
        before = {k: prefix_manifest(v) for k, v in read_only.items()}
        before_digest = {k: digest(v) for k, v in before.items()}
        save('readonly-before-manifest.json',
             {'digests': before_digest, 'counts': {k: len(v) for k, v in before.items()}})

        lean_path = os.pathsep.join([str(FRESH), str(PEER_FRESH), str(PEER_OLD)])
        assert all(str(bad) not in lean_path for bad in [
            '/punctured_radial_stem_family/', '/punctured_regular_ray_family/'])
        env = dict(base, LEAN_PATH=lean_path)

        # ---------- fresh compile, stem first then family ----------
        state['phase'] = 'compile'
        runs = []
        for m in TARGETS:
            src = SOURCES / (m + '.lean')
            out = FRESH / (m + '.olean')
            cmd = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=4000000',
                   '--root=' + str(SOURCES), str(src),
                   '-o', str(out), '-i', str(out.with_suffix('.ilean'))]
            rec, txt = run('compile-' + m, cmd, SCOPE, env)
            rec['source_sha256'] = sha(src)
            rec['object_sha256'] = sha(out) if out.exists() else None
            rec['ilean_sha256'] = sha(out.with_suffix('.ilean')) if out.with_suffix('.ilean').exists() else None
            rec['expected_author_object_sha256'] = EXPECT_OBJECTS[m]
            rec['object_matches_author'] = rec['object_sha256'] == EXPECT_OBJECTS[m]
            rec['source_zero_diagnostics'] = (rec['exit_code'] == 0 and rec['warnings'] == 0
                                              and 'error:' not in txt and 'sorryAx' not in txt)
            runs.append(rec)
            save('compile-runs.json', runs)
            assert rec['exit_code'] == 0 and rec['warnings'] == 0 and 'error:' not in txt, txt[-8000:]
            assert 'sorryAx' not in txt and "declaration uses 'sorry'" not in txt
        assert sorted(p.name for p in FRESH.iterdir()) == sorted(
            [m + s for m in TARGETS for s in ('.olean', '.ilean')])
        assert sha(SOURCES / (TARGETS[0] + '.lean')) == EXPECT_SOURCES[TARGETS[0]][0]
        assert sha(SOURCES / (TARGETS[1] + '.lean')) == EXPECT_SOURCES[TARGETS[1]][0]

        # ---------- loader + all-owned audit ----------
        state['phase'] = 'audit'
        audit = '''import PuncturedRadialStemFamily
import PuncturedRegularRayFamily
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`PuncturedRadialStemFamily, `PuncturedRegularRayFamily]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for target in targets do
  let mut stored : Array Name := #[]
  let mut indexed : Array Name := #[]
  for idx in [:env.header.moduleNames.size] do
   if env.header.moduleNames[idx]! == target then
    for ci in env.header.moduleData[idx]!.constants do
     let n := ci.name
     stored := stored.push n
     if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Rejected safety {n}"
     let axs ← collectAxioms n
     unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
     liftIO <| IO.println s!"DECL\\t{target}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ci.isAxiom}\\t{ci.isUnsafe}\\t{ci.isPartial}\\t{axs.toList}"
  for (n, _) in env.constants.toList do
   if let some i := env.getModuleIdxFor? n then
    if env.header.moduleNames[i.toNat]! == target then
     indexed := indexed.push n
  unless stored.size == indexed.size && stored.all indexed.contains do
   throwError "Native declaration coverage mismatch {target}"
  liftIO <| IO.println s!"COVERAGE\\t{target}\\t{stored.size}\\t{indexed.size}"
#check PuncturedRadialStemFamily.stem
#check PuncturedRadialStemFamily.isClosed_stem
#check PuncturedRadialStemFamily.disjoint_stems
#check PuncturedRadialStemFamily.locallyFinite_stems
#check PuncturedRadialStemFamily.exists_controlled_corridors
#check PuncturedRadialStemFamily.infinite_calibration
#check PuncturedRegularRayFamily.exists_regular_ray_family
#check PuncturedRegularRayFamily.exists_anchored_family
#check PuncturedRegularRayFamily.infinite_calibration
#print axioms PuncturedRadialStemFamily.exists_controlled_corridors
#print axioms PuncturedRadialStemFamily.infinite_calibration
#print axioms PuncturedRegularRayFamily.exists_regular_ray_family
#print axioms PuncturedRegularRayFamily.exists_anchored_family
#print axioms PuncturedRegularRayFamily.infinite_calibration
'''
        (EVID / 'AllOwned.lean').write_text(audit)
        rec, txt = run('all-owned-audit', [str(TOOL), '--stdin'], SCOPE, env, audit)
        save('all-owned-run.json', rec)
        assert rec['exit_code'] == 0, txt[-12000:]
        assert 'sorryAx' not in txt and 'error:' not in txt
        loaded = {}
        for line in txt.splitlines():
            if line.startswith('LOAD\t'):
                _, n, p = line.split('\t', 2)
                assert n not in loaded
                loaded[n] = p
        decls = {}
        coverage = {}
        for line in txt.splitlines():
            if line.startswith('DECL\t'):
                f = line.split('\t')
                assert len(f) == 9, f
                target, n, internal, private, isax, unsafe, partial, axs = f[1:]
                assert isax == 'false' and unsafe == 'false' and partial == 'false', f
                decls.setdefault(target, []).append({
                    'name': n, 'internal': internal == 'true', 'private': private == 'true',
                    'isAxiom': isax == 'true', 'isUnsafe': unsafe == 'true',
                    'isPartial': partial == 'true', 'axioms': axs})
            elif line.startswith('COVERAGE\t'):
                _, target, s, i = line.split('\t')
                coverage[target] = {'stored': int(s), 'indexed': int(i)}
        assert set(decls) == set(TARGETS), decls.keys()
        assert coverage == {m: {'stored': len(decls[m]), 'indexed': len(decls[m])} for m in TARGETS}
        for m in TARGETS:
            names = [d['name'] for d in decls[m]]
            assert len(names) == len(set(names))
            assert not any(d['isAxiom'] or d['isUnsafe'] or d['isPartial'] for d in decls[m])
            for d in decls[m]:
                axset = {x.strip() for x in d['axioms'].strip('[]').split(',') if x.strip()}
                assert axset <= set(ALLOWED), d
                d['axioms'] = sorted(axset)
        actual = {m: {'stored': len(decls[m]), 'indexed': coverage[m]['indexed'],
                      'private': sum(d['private'] for d in decls[m]),
                      'internal': sum(d['internal'] for d in decls[m]),
                      'public': sum((not d['private']) and (not d['internal']) for d in decls[m])} for m in TARGETS}
        save('all-owned-summary.json', {'declarations': decls, 'counts': actual,
                                        'expected_by_author': {'PuncturedRadialStemFamily': 21,
                                                               'PuncturedRegularRayFamily': 6},
                                        'counts_match_author_claim': {
                                            m: actual[m]['stored'] == v for m, v in
                                            {'PuncturedRadialStemFamily': 21,
                                             'PuncturedRegularRayFamily': 6}.items()}})
        assert actual['PuncturedRadialStemFamily']['stored'] == 21
        assert actual['PuncturedRegularRayFamily']['stored'] == 6

        # actual loader controls
        for m in TARGETS:
            assert m in loaded, ('target missing from loader', m)
            assert Path(loaded[m]).resolve() == (FRESH / (m + '.olean')).resolve(), (m, loaded[m])
        assert all(str(bad) not in p for p in loaded.values() for bad in
                   ['/punctured_radial_stem_family/', '/punctured_regular_ray_family/'])
        assert len(loaded) == 5598, len(loaded)
        save('actual-loader.json', {'count': len(loaded), 'modules': loaded})
        # stem-only loader count for the intermediate gate
        disc = 'import PuncturedRadialStemFamily\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n for m in (← getEnv).header.moduleNames do\n  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"\n'
        rec2, txt2 = run('stem-loader', [str(TOOL), '--stdin'], SCOPE, env, disc)
        stem_loaded = [l for l in txt2.splitlines() if l.startswith('LOAD\t')]
        assert rec2['exit_code'] == 0 and len(stem_loaded) == 4861, (rec2['exit_code'], len(stem_loaded))
        assert 'PuncturedRegularRayFamily' not in txt2
        save('stem-loader.json', {'count': len(stem_loaded),
                                  'note': 'stem-only import closure with fresh stem prefix first'})

        # ---------- provenance / native closure ----------
        state['phase'] = 'provenance'
        peer_pairs = json.loads((PEER / 'formal_02/inherited-source-object-pairs.json').read_text())
        CX = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex')
        stem_pairs = json.loads((CX / 'punctured_radial_stem_family/formal_01/'
                                 'actual-source-object-pairs.json').read_text())
        for m in TARGETS:
            stem_pairs.pop(m, None)
        stem_pairs.pop('PuncturedRadialStemFamily', None)
        prov = dict(stem_pairs)
        prov.update(peer_pairs)
        family_expected = {}
        for f in ['punctured_radial_stem_family/formal_01/native-family-bindings.json',
                  'pure_end_corridor_peer/formal_02/native-family-bindings.json']:
            family_expected.update(json.loads((CX / f).read_text()))
        records = []
        family_count = 0
        family_hashed = 0
        family_unbound = []
        family_digest_rows = []
        for n, p in loaded.items():
            if n in TARGETS:
                continue
            got = Path(p).resolve(strict=True)
            if n == 'PureEndCorridor':
                assert got == (PEER_FRESH / 'PureEndCorridor.olean').resolve(strict=True)
                assert sha(got) == PEER_PURE_END_OBJ, sha(got)
                src = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/'
                           'pure_end_corridor_consumer/sources/PureEndCorridor.lean').resolve(strict=True)
                assert sha(src) == PEER_PURE_END_SHA
                records.append({'module': n, 'object': str(got), 'object_sha256': sha(got),
                                'source': str(src), 'source_sha256': sha(src),
                                'role': 'accepted peer fresh single-corridor object'})
                continue
            rec = prov.get(n)
            assert rec is not None, ('no frozen provenance record', n, str(got))
            exp_obj = Path(rec['physical_object']).resolve(strict=True)
            assert got == exp_obj, (n, str(got), str(exp_obj))
            assert sha(exp_obj) == rec['object_sha256'], ('object hash drift', n)
            src = Path(rec['source'])
            assert src.is_file(), ('missing source', n, str(src))
            assert sha(src) == rec['source_sha256'], ('source hash drift', n)
            records.append({'module': n, 'object': str(exp_obj), 'object_sha256': sha(exp_obj),
                            'source': str(src), 'source_sha256': sha(src),
                            'role': rec.get('inherited_role', rec.get('role', 'frozen_inherited'))})
            fam = rec.get('family', [])
            if isinstance(fam, dict):
                fam = [{'physical': k, 'sha256': v} for k, v in fam.items()]
            for f in fam:
                fp = Path(f['physical'])
                if not fp.is_file():
                    continue
                family_count += 1
                h = sha(fp)
                exp = f.get('sha256') or family_expected.get(str(fp))
                if exp is None:
                    family_unbound.append(str(fp))
                else:
                    assert h == exp, ('family hash drift', n, str(fp))
                    family_hashed += 1
                family_digest_rows.append([str(fp), h])
        # deduplicate physical family files (records overlap across modules)
        fam_unique = {r[0]: r[1] for r in family_digest_rows}
        family_records = [{'path': k, 'sha256': v} for k, v in sorted(fam_unique.items())]
        (EVID / 'native-family-manifest.json').write_text(
            json.dumps({'verified_against_frozen_bindings': family_hashed,
                        'unique_files': len(family_records),
                        'unbound': family_unbound,
                        'digest': digest(family_records),
                        'files': family_records}, indent=2) + '\n')
        # freshly compiled target companion objects are owned by this gate
        target_objects = []
        for m in TARGETS:
            for suf in ('.olean', '.ilean'):
                q = FRESH / (m + suf)
                target_objects.append({'path': str(q), 'sha256': sha(q)})
        save('provenance-closure.json',
             {'loaded_modules': len(loaded), 'old_modules': len(loaded) - len(TARGETS),
              'source_object_records': records, 'records_count': len(records),
              'native_family_unique_files': len(family_records),
              'native_family_verified_against_frozen_bindings': family_hashed,
              'native_family_unbound': family_unbound,
              'native_family_manifest_digest': digest(family_records),
              'fresh_target_objects': target_objects,
              'pure_end_corridor': {'source_sha256': PEER_PURE_END_SHA,
                                    'object_sha256': PEER_PURE_END_OBJ},
              'ds003_alias': {'module': 'DS003CorridorsReview',
                              'object_sha256': '144b27729359f3198838284b8191cc46bfed433f5ba41295406d65c79cac8e13',
                              'source_sha256': '2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda'},
              'old_prefixes_used': [str(PEER_FRESH), str(PEER_OLD)],
              'author_target_prefixes_on_lean_path': False,
              'new_reference_builds': 0})

        # 277 rebuilt-reference safety-exception overlap, verified not relabelled
        new277 = json.loads((Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/'
                                  'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json')).read_text())
        if isinstance(new277, dict) and 'modules' in new277:
            ref = set(new277['modules'])
        else:
            ref = set(new277)
        overlap = sorted(ref & set(loaded))
        save('fresh277-overlap.json', {'reference_set_size': len(ref),
                                       'actual_loader_size': len(loaded),
                                       'actual_overlap': overlap, 'count': len(overlap)})
        assert overlap == [], overlap

        # ---------- read-only immutability after ----------
        state['phase'] = 'immutability'
        after = {k: prefix_manifest(v) for k, v in read_only.items()}
        after_digest = {k: digest(v) for k, v in after.items()}
        assert after_digest == before_digest, ('read-only prefix drift', before_digest, after_digest)
        for m in TARGETS:
            assert sha(SOURCES / (m + '.lean')) == EXPECT_SOURCES[m][0]
        save('readonly-after-manifest.json',
             {'digests': after_digest, 'counts': {k: len(v) for k, v in after.items()},
              'matches_before': after_digest == before_digest})
        state.update({
            'phase': 'done', 'status': 'INDEPENDENT_KERNEL_PROVENANCE_GATE_PASS',
            'finished_at': datetime.now(timezone.utc).isoformat(),
            'seconds': time.time() - started,
            'source_zero_diagnostics': True,
            'all_owned_counts': actual,
            'all_private_generated_included': True,
            'strict_safety': True,
            'standard_three_only': True,
            'stored_indexed_equal': True,
            'actual_loader': len(loaded),
            'stem_only_loader': len(stem_loaded),
            'native_family_unique_files': len(family_records),
            'native_family_verified': family_hashed,
            'fresh277_overlap': overlap,
            'old_prefixes_before_after_fixed': True,
            'author_object_hashes_matched': {r['label']: r['object_matches_author'] for r in runs},
            'review_commit_claimed': False,
            'root_integration_claimed': False,
            'global_center_family_or_S2_claimed': False,
            'lean_check_py_used': False,
            'lean_check_py_limitation': ('repo tools/lean_check.py writes evidence under '
                                         'coord/milestones and .lake, outside this task write scope; '
                                         'its audit logic is replicated here and its PASS label is not claimed'),
        })
        save('gate-status.json', state)
        save('compile-runs.json', runs)
        print(json.dumps({'status': state['status'], 'all_owned': actual,
                          'loader': len(loaded), 'native_family': len(family_records),
                          'seconds': state['seconds']}, indent=2))
        return 0
    except Exception as e:
        state.update({'status': 'GATE_FAILED', 'phase': state.get('phase'),
                      'error': repr(e), 'traceback': traceback.format_exc(),
                      'finished_at': datetime.now(timezone.utc).isoformat(),
                      'seconds': time.time() - started})
        save('gate-status.json', state)
        print(state['traceback'])
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
