#!/usr/bin/env python3
"""DS-017 independent nonauthor gate for RegularRayHomeomorphTransport.

Whole-source fresh1 compile into an EMPTY scope-owned prefix; the ONLY old
objects on LEAN_PATH are private symlink aliases to the exact old selection
already accepted by the frozen PureEnd peer ledger (no author target, no
DS015 author object, no author evidence/objects prefix).  Audits all 26
stored/indexed declarations (4 generated) for strict safety/std3, binds the
actual loader / source / main object / native family hashes prospectively,
and records semantic consumers in consumer.lean.

This is an independent review receipt, not root acceptance.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback

ROOT = Path('/Users/zeng/Lean4D-worktrees/deepseek-5')
SCOPE = ROOT / 'research/git_deepseek/DS-017-ray-transport-review'
AUTHOR = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_ray_homeomorph_transport')
PEER = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/pure_end_corridor_peer')
PEER_FRESH = PEER / 'formal_02/objects'
PEER_OLD = PEER / 'formal_01/old_objects'
SOURCES = SCOPE / 'sources'
EVID = SCOPE / 'evidence'
FRESH = SCOPE / 'fresh/objects'          # must be EMPTY before the one compile
OLD = SCOPE / 'fresh/old_objects'        # private overlay, symlinks only
LOGS = SCOPE / 'fresh/logs'
TOOL = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182'
            '/toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
TOOL_SHA = 'd1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
MOD = 'RegularRayHomeomorphTransport'
SRC = SOURCES / (MOD + '.lean')
EXPECT = {
    'source_sha': '282b2fabb5dc278f6e1ebc8e88f0d5b6609f87596fe68dbd229703713229be63',
    'source_lines': 140,
    'author_verification_sha': 'c6e6ddeb0ec8a04de4a8b62f72808b080b5382341f223ca85053f18749195083',
    'object_sha': 'e483cdd6cd1ebd150858241d8788688f44e2453424ece004721320f05460cb8b',
    'ilean_sha': '580cb3629bc97a24dc526d60d4bb93acd0e90994829d0b3fd2da5cb1e28cc1d2',
    'old_modules': 5582,
    'loader': 5583,
    'family_files': 33470,
    'decls': 26,
    'generated': 4,
    'public': 22,
    'private': 0,
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SUFFIXES = ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def save(name, obj):
    (EVID / name).write_text(json.dumps(obj, indent=2, sort_keys=False) + '\n')


def digest(rows):
    return hashlib.sha256(json.dumps(rows, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def prefix_manifest(root):
    rows = []
    for dp, dn, fn in os.walk(root, followlinks=False):
        dn.sort()
        for name in sorted(fn):
            p = Path(dp) / name
            rel = str(p.relative_to(root))
            try:
                st = p.stat()
                kind = 'L' if p.is_symlink() else 'F'
                tgt = os.readlink(p) if p.is_symlink() else None
                rows.append([rel, kind, tgt, st.st_size, st.st_mtime_ns])
            except FileNotFoundError:
                rows.append([rel, 'BROKEN', None, -1, -1])
    return rows


def run(label, cmd, env, stdin_text=None):
    st = time.monotonic()
    r = subprocess.run(cmd, cwd=SCOPE, env=env, input=stdin_text,
                       text=True, capture_output=True, timeout=900)
    txt = r.stdout + r.stderr
    log = LOGS / (label + '.log')
    log.write_text(txt)
    rec = {'label': label, 'argv': cmd, 'cwd': str(SCOPE), 'exit_code': r.returncode,
           'seconds': time.monotonic() - st, 'output_bytes': len(txt.encode()),
           'warnings': len(re.findall(r'\bwarning:', txt)),
           'log': str(log), 'log_sha256': sha(log),
           'source_sha256': sha(SRC) if '--stdin' not in cmd else None}
    return rec, txt


def main():
    started = time.time()
    assert not (EVID / 'gate-status.json').exists(), 'preserve the previous attempt'
    EVID.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(parents=True, exist_ok=True)
    state = {'task': 'DS-017-RAY-TRANSPORT-REVIEW',
             'phase': 'init', 'status': 'IN_PROGRESS',
             'at': datetime.now(timezone.utc).isoformat(),
             'worktree': str(ROOT), 'branch': subprocess.check_output(
                 ['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip(),
             'head_at_start': subprocess.check_output(
                 ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()}
    save('gate-status.json', state)
    try:
        # ---------------- raw input identity, copied bytes unchanged ----------------
        state['phase'] = 'identity'
        assert TOOL.is_file() and sha(TOOL) == TOOL_SHA, 'official tool hash mismatch'
        base = {k: v for k, v in os.environ.items()
                if k in {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP',
                         'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
        base['PYTHONDONTWRITEBYTECODE'] = '1'
        version = subprocess.check_output([str(TOOL), '--version'], env=base,
                                          text=True).strip()
        assert 'version 4.35.0,' in version, version
        assert SRC.is_file() and sha(SRC) == EXPECT['source_sha'], 'own source copy drift'
        assert len(SRC.read_text().splitlines()) == EXPECT['source_lines']
        author_src = AUTHOR / (MOD + '.lean')
        assert sha(author_src) == EXPECT['source_sha'], 'author source drift'
        author_final = json.loads((AUTHOR / 'FINAL_FREEZE.json').read_text())
        assert author_final['kind'] == 'AUTHOR_REGULAR_RAY_HOMEOMORPH_TRANSPORT_FINAL'
        assert author_final['files'][MOD + '.lean']['sha256'] == EXPECT['source_sha']
        assert (author_final['files']['evidence/verification.json']['sha256']
                == EXPECT['author_verification_sha'])
        raw = json.loads((AUTHOR / 'evidence/verification.json').read_text())
        assert raw['status'] == 'AUTHOR_REGULAR_RAY_HOMEOMORPH_TRANSPORT_FRESH1_STRICT_STD3_PASS'
        assert raw['all_owned'] == EXPECT['decls'] and raw['actual_loader'] == EXPECT['loader']
        assert raw['fresh_reference'] == 0
        author_ledger = json.loads((AUTHOR / 'evidence/inherited-source-object-pairs.json').read_text())
        author_aliases = json.loads((AUTHOR / 'evidence/namespace-aliases.json').read_text())
        author_all = json.loads((AUTHOR / 'evidence/all-owned.json').read_text())
        author_actual = json.loads((AUTHOR / 'evidence/actual-loader.json').read_text())
        peer_ledger = json.loads((PEER / 'formal_01/inherited-source-object-pairs.json').read_text())
        peer_aliases = json.loads((PEER / 'formal_01/namespace-aliases.json').read_text())
        assert len(author_ledger) == EXPECT['old_modules']
        assert len(author_aliases) == EXPECT['family_files']
        assert not any(MOD in k for k in author_aliases)
        assert len(peer_aliases) == 33527
        assert len(peer_ledger) == 5594
        inputs = {
            'tool': {'path': str(TOOL), 'sha256': TOOL_SHA, 'version': version},
            'reviewed_source': {'author_path': str(author_src),
                                'own_preserved_copy': str(SRC),
                                'sha256': EXPECT['source_sha'], 'lines': EXPECT['source_lines'],
                                'copied_bytes_unchanged': sha(SRC) == sha(author_src)},
            'author_final': {'path': str(AUTHOR / 'FINAL_FREEZE.json'),
                             'sha256': sha(AUTHOR / 'FINAL_FREEZE.json')},
            'author_raw_verification': {'path': str(AUTHOR / 'evidence/verification.json'),
                                        'sha256': sha(AUTHOR / 'evidence/verification.json'),
                                        'status': raw['status']},
            'author_verify_script': {'path': str(AUTHOR / 'verify.py'),
                                     'sha256': sha(AUTHOR / 'verify.py'),
                                     'role': 'author raw gate (no file named gate.py exists in that scope)'},
            'author_ledger': {'path': str(AUTHOR / 'evidence/inherited-source-object-pairs.json'),
                              'sha256': sha(AUTHOR / 'evidence/inherited-source-object-pairs.json'),
                              'count': len(author_ledger)},
            'author_aliases': {'path': str(AUTHOR / 'evidence/namespace-aliases.json'),
                               'sha256': sha(AUTHOR / 'evidence/namespace-aliases.json'),
                               'count': len(author_aliases)},
            'peer_gate_script': {'path': str(PEER / 'verify.py'), 'sha256': sha(PEER / 'verify.py'),
                                 'role': 'accepted PureEnd peer raw gate'},
            'peer_old_aliases': {'path': str(PEER / 'formal_01/namespace-aliases.json'),
                                 'sha256': sha(PEER / 'formal_01/namespace-aliases.json'),
                                 'count': len(peer_aliases)},
            'peer_ledger': {'path': str(PEER / 'formal_01/inherited-source-object-pairs.json'),
                            'sha256': sha(PEER / 'formal_01/inherited-source-object-pairs.json'),
                            'count': len(peer_ledger)},
            'peer_prefixes': {'formal_02_objects': str(PEER_FRESH),
                              'formal_01_old_objects': str(PEER_OLD)},
            'author_target_prefix_on_lean_path': False,
            'author_evidence_objects_prefix_on_lean_path': False,
        }
        # the author calls no file gate.py; record the exact scripts actually read
        for label, p, h in [
            ('author_source', author_src, EXPECT['source_sha']),
            ('author_final', AUTHOR / 'FINAL_FREEZE.json', None),
            ('author_verification', AUTHOR / 'evidence/verification.json', EXPECT['author_verification_sha']),
            ('author_all_owned', AUTHOR / 'evidence/all-owned.json', None),
            ('author_actual_loader', AUTHOR / 'evidence/actual-loader.json', None),
            ('peer_gate_script', PEER / 'verify.py', None),
            ('peer_ledger', PEER / 'formal_01/inherited-source-object-pairs.json', None),
        ]:
            assert p.is_file(), (label, str(p))
            if h is not None:
                assert sha(p) == h, ('frozen input drift', label, sha(p), h)
        save('identity.json', inputs)

        # prospective expectations, frozen BEFORE the compile/audit
        save('prospective-expectations.json', {
            'recorded_before_compile': True, 'tool_sha256': TOOL_SHA,
            'source_sha256': EXPECT['source_sha'],
            'expected_object_sha256': EXPECT['object_sha'],
            'expected_ilean_sha256': EXPECT['ilean_sha'],
            'expected_old_modules': EXPECT['old_modules'],
            'expected_loader': EXPECT['loader'],
            'expected_old_family_files': EXPECT['family_files'],
            'expected_declarations': EXPECT['decls'],
            'expected_generated': EXPECT['generated'],
            'expected_public': EXPECT['public'],
            'expected_private': EXPECT['private'],
            'expected_axioms_subset': sorted(ALLOWED),
        })

        # ---------------- independent reproduction of the old closure ----------------
        state['phase'] = 'old-selection'
        prior = EVID / 'PriorLoader.input'
        prior.write_text('import AnchoredTubeGeometry\nimport Lean\n'
                         'open Lean Elab Command in\nrun_cmd do\n'
                         ' for m in (← getEnv).header.moduleNames do\n'
                         '  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"\n')
        peer_env = dict(base, LEAN_PATH=os.pathsep.join([str(PEER_FRESH), str(PEER_OLD)]))
        rec, txt = run('old-closure-discovery', [str(TOOL), '--stdin'], peer_env,
                       prior.read_text())
        assert rec['exit_code'] == 0 and not re.search(r'error:|sorryAx', txt), txt[-4000:]
        discovered = {}
        for line in txt.splitlines():
            assert line.startswith('LOAD\t'), line[:200]
            _, m, p = line.split('\t')
            assert m not in discovered
            discovered[m] = p
        assert len(discovered) == EXPECT['old_modules'], len(discovered)
        assert MOD not in discovered
        assert set(discovered) == set(author_ledger), 'selected module set differs from author ledger'
        selection = {}
        family = {}
        for m, p in discovered.items():
            rec_a = author_ledger[m]
            rec_p = peer_ledger[m]
            obj = Path(p).resolve(strict=True)
            assert str(obj) == rec_a['physical_object'], ('WRONG_PHYSICAL', m, str(obj))
            assert obj == Path(rec_p['physical_object']).resolve(strict=True)
            assert rec_a['source_sha256'] == rec_p['source_sha256']
            assert rec_a['object_sha256'] == rec_p['object_sha256']
            src = Path(rec_a['source']).resolve(strict=True)
            assert src.is_file() and sha(src) == rec_a['source_sha256'], ('source drift', m)
            assert sha(obj) == rec_a['object_sha256'], ('object drift', m)
            fam_rows = rec_a['family']
            if isinstance(fam_rows, dict):
                fam_rows = [{'physical': k, 'sha256': v} for k, v in fam_rows.items()]
            fam = {}
            for f in fam_rows:
                fp = Path(f['physical']).resolve(strict=True)
                assert fp.is_file(), ('missing family', m, str(fp))
                assert sha(fp) == f['sha256'], ('family drift', m, str(fp))
                fam[str(fp)] = f['sha256']
            assert str(obj) in fam, ('object missing from family ledger', m)
            assert fam[str(obj)] == rec_a['object_sha256']
            selection[m] = {'source': str(src), 'source_sha256': rec_a['source_sha256'],
                            'physical_object': str(obj), 'object_sha256': rec_a['object_sha256'],
                            'family_count': len(fam),
                            'role': 'EXACT_ACCEPTED_PURE_END_OLD_SELECTION_READONLY_NOT_REBUILT'}
            family.update(fam)
        assert len(family) == EXPECT['family_files'], len(family)
        save('old-selection-summary.json', {
            'modules': len(selection), 'family_files': len(family),
            'discovered_by': 'import AnchoredTubeGeometry with peer formal_02/formal_01 prefixes',
            'author_ledger_sha256': inputs['author_ledger']['sha256'],
            'peer_ledger_sha256': inputs['peer_ledger']['sha256'],
            'equals_author_choice': True, 'author_target_excluded': True,
            'family_digest': digest([[k, v] for k, v in sorted(family.items())]),
        })
        (EVID / 'old-selection.json').write_text(json.dumps(selection, indent=2) + '\n')

        # author alias manifest must select exactly the same physical family files
        author_family = {}
        for alias, physical in author_aliases.items():
            assert str(Path(alias)).startswith(str(AUTHOR / 'evidence/objects')), alias
            rp = Path(physical).resolve(strict=True)
            author_family[str(rp)] = sha(rp)
            assert str(alias).endswith(tuple(SUFFIXES))
        assert set(author_family) == set(family), 'author alias family set differs'
        assert all(author_family[k] == family[k] for k in family)
        assert not any(str(rp).startswith(str(AUTHOR)) for rp in family)

        # ---------------- private OLD aliases; freshly compiled slot stays empty ----------------
        state['phase'] = 'aliases'
        assert list(FRESH.iterdir()) == [], 'fresh prefix must be EMPTY before compile'
        assert list(OLD.iterdir()) == [], 'private old overlay must start empty'
        aliases = {}
        for m, r in selection.items():
            obj = Path(r['physical_object'])
            q = OLD / Path(*m.split('.')).with_suffix('.olean')
            q.parent.mkdir(parents=True, exist_ok=True)
            for suf in SUFFIXES:
                physical = obj.with_suffix(suf)
                if not physical.is_file():
                    continue
                expect = (r['object_sha256'] if suf == '.olean' else family[str(physical)])
                assert sha(physical) == expect
                link = q.with_suffix(suf)
                assert not link.exists() and not link.is_symlink(), link
                link.symlink_to(physical)
                aliases[str(link)] = str(physical)
        assert len(aliases) == EXPECT['family_files'], len(aliases)
        assert len({Path(a).resolve(strict=True) for a in aliases}) == EXPECT['family_files']
        assert not (OLD / (MOD + '.olean')).exists()
        save('alias-summary.json', {
            'alias_count': len(aliases), 'modules': len(selection),
            'resolved_unique': EXPECT['family_files'],
            'manifest_sha256': hashlib.sha256(json.dumps(
                sorted(aliases.items()), separators=(',', ':')).encode()).hexdigest(),
            'every_alias_under_own_old_objects': all(
                str(Path(a)).startswith(str(OLD)) for a in aliases),
        })
        (EVID / 'namespace-aliases.json').write_text(json.dumps(aliases, indent=2) + '\n')

        # ---------------- read-only before-controls ----------------
        state['phase'] = 'readonly-before'
        read_only = {'peer_formal_02_objects': PEER_FRESH,
                     'peer_formal_01_old_objects': PEER_OLD,
                     'author_scope': AUTHOR}
        before = {k: prefix_manifest(v) for k, v in read_only.items()}
        before_digest = {k: digest(v) for k, v in before.items()}
        save('readonly-before.json', {'digests': before_digest,
                                      'counts': {k: len(v) for k, v in before.items()}})

        # ---------------- one whole-source fresh compile into EMPTY prefix ----------------
        state['phase'] = 'compile'
        env = dict(base, LEAN_PATH=os.pathsep.join([str(OLD), str(FRESH)]))
        assert str(AUTHOR) not in env['LEAN_PATH']
        assert str(AUTHOR / 'evidence/objects') not in env['LEAN_PATH']
        cmd = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=4000000',
               '--root=' + str(SOURCES), str(SRC),
               '-o', str(FRESH / (MOD + '.olean')),
               '-i', str(FRESH / (MOD + '.ilean'))]
        rec, txt = run('fresh-' + MOD, cmd, env)
        rec['object_sha256'] = sha(FRESH / (MOD + '.olean')) if (FRESH / (MOD + '.olean')).exists() else None
        rec['ilean_sha256'] = sha(FRESH / (MOD + '.ilean')) if (FRESH / (MOD + '.ilean')).exists() else None
        rec['object_matches_author'] = rec['object_sha256'] == EXPECT['object_sha']
        rec['ilean_matches_author'] = rec['ilean_sha256'] == EXPECT['ilean_sha']
        rec['source_zero_diagnostics'] = (rec['exit_code'] == 0 and rec['warnings'] == 0
                                          and 'error:' not in txt and 'sorryAx' not in txt)
        save('compile-runs.json', [rec])
        assert txt == '', ('FRESH_SOURCE_DIAGNOSTIC', txt[-12000:])
        assert rec['exit_code'] == 0 and rec['warnings'] == 0
        assert rec['object_sha256'] == EXPECT['object_sha'], rec
        assert rec['ilean_sha256'] == EXPECT['ilean_sha'], rec
        assert sorted(p.name for p in FRESH.iterdir()) == sorted(
            [MOD + '.olean', MOD + '.ilean'])
        fresh_native_before = {str(p): sha(p) for p in FRESH.iterdir() if p.is_file()}
        save('fresh-native-hashes-before-audit.json', fresh_native_before)

        # ---------------- all-owned audit + semantic consumers ----------------
        state['phase'] = 'audit'
        reader = '''
import RegularRayHomeomorphTransport
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`RegularRayHomeomorphTransport]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 liftIO <| IO.println s!"MAIN\\t{env.header.mainModule}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  let m := env.header.moduleNames[idx]!
  if targets.contains m then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ci.isAxiom}\\t{ci.isUnsafe}\\t{ci.isPartial}\\t{axs.toList}"
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `RegularRayHomeomorphTransport then
   for ci in env.header.moduleData[idx]!.constants do stored := stored.push ci.name
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `RegularRayHomeomorphTransport then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
open Set Topology LashofTubeAssembly.AnchoredFlatChartFamily
open RegularRayChart
-- exact literal images, including the WHOLE chart domain and tube
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
 (r.mapHomeomorph H).F x = H (r.F x) := rfl
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) (t : Set.Ici (0 : ℝ)) :
 (r.mapHomeomorph H).ray t = H (r.ray t) := rfl
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 (r.mapHomeomorph H).center = H r.center := rfl
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 (r.mapHomeomorph H).chartDomain = H '' r.chartDomain :=
 mapHomeomorph_chartDomain r H
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 (r.mapHomeomorph H).tube = H '' r.tube := mapHomeomorph_tube r H
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 Set.range (r.mapHomeomorph H).F = H '' Set.range r.F := mapHomeomorph_range r H
-- generic arbitrary-index inverse-center + full-domain LF/disjointness consumer
example {M : Type*} [TopologicalSpace M] {ι : Type*}
 (H : M ≃ₜ M) (q : ι → M) (r : ι → RegularRayChart M 3)
 (hr : ∀ i, (r i).center = H (q i))
 (hLF : LocallyFinite fun i => (r i).chartDomain)
 (hd : ∀ i j, i ≠ j → Disjoint (r i).chartDomain (r j).chartDomain) :
 (∀ i, ((r i).mapHomeomorph H.symm).center = q i) ∧
 LocallyFinite (fun i => ((r i).mapHomeomorph H.symm).chartDomain) ∧
 (∀ i j, i ≠ j → Disjoint ((r i).mapHomeomorph H.symm).chartDomain
   ((r j).mapHomeomorph H.symm).chartDomain) :=
 ⟨fun i => mapHomeomorph_symm_center_of_eq (r i) H (q i) (hr i),
  locallyFinite_mapHomeomorph_chartDomain r H.symm hLF,
  disjoint_mapHomeomorph_chartDomain r H.symm hd⟩
-- full-domain (not tube-only) LF also transfers to tubes
example {M : Type*} [TopologicalSpace M] {ι : Type*}
 (H : M ≃ₜ M) (r : ι → RegularRayChart M 3)
 (h : LocallyFinite fun i => (r i).tube) :
 LocallyFinite fun i => ((r i).mapHomeomorph H).tube :=
 locallyFinite_mapHomeomorph_tube r H h
-- same-space construction is the pre-existing ambientExtend, not new geometry
example {M : Type*} [TopologicalSpace M] {k : ℕ} (r : RegularRayChart M k) (H : M ≃ₜ M) :
 r.mapHomeomorph H = r.ambientExtend H := mapHomeomorph_eq_ambientExtend r H
-- genuinely nonidentity translating model: center (1,0) -> (3,0) and back
example (k : ℕ) :
 ((modelRegularRayChart k).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).center =
 (3, 0) := translated_model_center k
example (k : ℕ) :
 ((modelRegularRayChart k).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).center ≠
 (modelRegularRayChart k).center := translated_model_center_ne_original k
example (k : ℕ) :
 (((modelRegularRayChart k).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k)))).symm).center =
 (modelRegularRayChart k).center := by
 rw [mapHomeomorph_center, mapHomeomorph_center]
 exact Homeomorph.symm_apply_apply _ _
-- inverse bound with R = S (equality), exterior fixation only, actual P0
open RegularRayHomeomorphTransport in
example (x : P0) (hx : ‖(x : E4)‖ ≤ 1) :
 ‖((Homeomorph.refl P0).symm x : E4)‖ ≤ 1 :=
 norm_symm_le_of_fixed_exterior (Homeomorph.refl P0) (le_refl (1 : ℝ))
  (fun _ _ => rfl) x hx
-- generic full-range inverse bound and the literal 5/16 -> 1 consumer
open RegularRayHomeomorphTransport in
example {ι : Type*} {k : ℕ} (r : ι → RegularRayChart P0 k) (H : P0 ≃ₜ P0) {R S : ℝ}
 (hRS : R ≤ S) (hfix : ∀ x : P0, R ≤ ‖(x : E4)‖ → H x = x)
 (hb : ∀ i x, ‖((r i).F x : E4)‖ ≤ S) :
 ∀ i x, ‖(((r i).mapHomeomorph H.symm).F x : E4)‖ ≤ S :=
 mapHomeomorph_symm_full_bound r H hRS hfix hb
open RegularRayHomeomorphTransport in
example {ι : Type*} (r : ι → RegularRayChart P0 3) (H : P0 ≃ₜ P0)
 (hf : ∀ x : P0, 5 / 16 ≤ ‖(x : E4)‖ → H x = x)
 (hb : ∀ i x, ‖((r i).F x : E4)‖ ≤ 1) :
 ∀ i x, ‖(((r i).mapHomeomorph H.symm).F x : E4)‖ ≤ 1 :=
 mapHomeomorph_symm_unit_margin r H hf hb
#check RegularRayChart.mapHomeomorph
#check RegularRayChart.mapHomeomorph_symm_center_of_eq
#check RegularRayChart.locallyFinite_mapHomeomorph_chartDomain
#check RegularRayChart.disjoint_mapHomeomorph_chartDomain
#check RegularRayHomeomorphTransport.norm_symm_le_of_fixed_exterior
#print axioms RegularRayHomeomorphTransport.mapHomeomorph_symm_unit_margin
#print axioms RegularRayChart.disjoint_mapHomeomorph_chartDomain
#print axioms RegularRayChart.mapHomeomorph_symm_center_of_eq
'''
        (EVID / 'consumer.lean').write_text(reader)
        rec, txt = run('all-owned-and-consumers', [str(TOOL), '--stdin'], env, reader)
        save('all-owned-run.json', rec)
        assert rec['exit_code'] == 0, txt[-14000:]
        assert rec['warnings'] == 0 and 'error:' not in txt and 'sorryAx' not in txt, txt[-14000:]
        main_module = None
        loaded = {}
        decls = {}
        coverage = None
        for line in txt.splitlines():
            if line.startswith('MAIN\t'):
                main_module = line.split('\t')[1]
            elif line.startswith('LOAD\t'):
                _, m, p = line.split('\t')
                assert m not in loaded
                loaded[m] = p
            elif line.startswith('DECL\t'):
                f = line.split('\t')
                assert len(f) == 9, f
                _, m, n, internal, private, isax, unsafe, partial, axs = f
                assert isax == 'false' and unsafe == 'false' and partial == 'false', f
                decls[n] = {'module': m, 'internal': internal == 'true',
                            'private': private == 'true',
                            'axioms': sorted({x.strip() for x in axs.strip('[]').split(',')
                                              if x.strip()})}
            elif line.startswith('COVERAGE\t'):
                _, a, b = line.split('\t')
                coverage = {'stored': int(a), 'indexed': int(b)}
        assert main_module is not None, 'missing audit main module'
        assert coverage == {'stored': EXPECT['decls'], 'indexed': EXPECT['decls']}, coverage
        assert len(decls) == EXPECT['decls'] and len(loaded) == EXPECT['loader'], (len(decls), len(loaded))
        assert set(loaded) == set(selection) | {MOD}
        # exact loader: all old modules from the private overlay, own fresh target from own prefix
        for m, p in loaded.items():
            if m == MOD:
                assert Path(p).resolve(strict=True) == (FRESH / (MOD + '.olean')).resolve(strict=True)
            else:
                assert Path(p) == OLD / Path(*m.split('.')).with_suffix('.olean'), (m, p)
                assert Path(p).resolve(strict=True) == Path(selection[m]['physical_object'])
        assert loaded[MOD] == str(FRESH / (MOD + '.olean'))
        # author actual loader is exactly the same module set; same physical old objects
        assert set(author_actual) == set(loaded), 'author loader module set differs'
        for m, p in author_actual.items():
            if m == MOD:
                assert Path(p).resolve(strict=True) == (AUTHOR / 'evidence/objects' / (MOD + '.olean')).resolve(strict=True)
            else:
                assert Path(p).resolve(strict=True) == Path(selection[m]['physical_object'])
        assert not any(str(Path(p).resolve(strict=True)).startswith(str(AUTHOR / 'evidence/objects'))
                       for m, p in loaded.items() if m != MOD)
        # declaration flags/axioms must agree with the author's own all-owned ledger
        author_decls = {d['name']: d for d in author_all}
        assert set(author_decls) == set(decls), 'declaration set differs from author ledger'
        assert all(decls[n]['internal'] == author_decls[n]['internal'] for n in decls)
        assert all(decls[n]['private'] == author_decls[n]['private'] for n in decls)
        for n, d in decls.items():
            assert d['axioms'] and set(d['axioms']) <= ALLOWED, (n, d['axioms'])
            author_ax = {x.strip() for x in author_decls[n]['axioms'].strip('[]').split(',')
                         if x.strip()}
            assert set(d['axioms']) == author_ax, (n, d['axioms'], author_ax)
        generated = sum(d['internal'] for d in decls.values())
        public = sum((not d['internal']) and (not d['private']) for d in decls.values())
        private = sum(d['private'] for d in decls.values())
        assert generated == EXPECT['generated'], generated
        assert public == EXPECT['public'] and private == EXPECT['private']
        assert not any(d['module'] != MOD for d in decls.values())
        save('all-owned-summary.json', {
            'module': MOD, 'stored': len(decls), 'indexed': coverage['indexed'],
            'public': public, 'private': private, 'generated': generated,
            'all_private_generated_included': True,
            'strict_safety': True, 'standard_three_only': True,
            'axioms_observed': sorted({x for d in decls.values() for x in d['axioms']}),
            'declarations': [dict(name=n, **decls[n]) for n in sorted(decls)],
            'matches_author_ledger': True})
        save('loader-summary.json', {
            'actual_loader': len(loaded), 'own_modules': 1, 'old_modules': len(loaded) - 1,
            'own_object': loaded[MOD], 'old_prefix': str(OLD),
            'all_old_resolve_to_author_selection': True,
            'author_actual_loader_matches': True,
            'author_target_or_evidence_prefix_used': False})
        (EVID / 'actual-loader.json').write_text(json.dumps(loaded, indent=2) + '\n')

        # ---------------- source / main / native family closure ----------------
        state['phase'] = 'family'
        own_native = {str(p): sha(p) for p in FRESH.iterdir() if p.is_file()}
        assert own_native == fresh_native_before, 'own native companion drift after audit'
        assert set(own_native) == {str(FRESH / (MOD + '.olean')), str(FRESH / (MOD + '.ilean'))}
        family_rows = dict(family)
        family_rows.update(own_native)
        assert len(family_rows) == EXPECT['family_files'] + 2
        fam_list = [[k, v] for k, v in sorted(family_rows.items())]
        (EVID / 'native-family-manifest.json').write_text(json.dumps(
            {'files': fam_list, 'count': len(fam_list), 'digest': digest(fam_list)}, indent=2) + '\n')
        # every alias must resolve to a manifest entry, and no physical file is unbound
        for a, physical in aliases.items():
            assert family_rows[str(Path(physical))] == sha(physical)
        save('source-main-native.json', {
            'source': {'path': str(SRC), 'sha256': EXPECT['source_sha'], 'lines': EXPECT['source_lines']},
            'main_module': MOD,
            'audit_process_main_module': main_module,
            'main_object': {'path': str(FRESH / (MOD + '.olean')),
                            'sha256': own_native[str(FRESH / (MOD + '.olean'))],
                            'matches_author': own_native[str(FRESH / (MOD + '.olean'))] == EXPECT['object_sha']},
            'main_ilean': {'path': str(FRESH / (MOD + '.ilean')),
                           'sha256': own_native[str(FRESH / (MOD + '.ilean'))],
                           'matches_author': own_native[str(FRESH / (MOD + '.ilean'))] == EXPECT['ilean_sha']},
            'old_selected_modules': len(selection),
            'old_native_family_files': len(family),
            'own_native_family_files': len(own_native),
            'native_family_unique_files': len(fam_list),
            'native_family_digest_compact_json': digest(fam_list),
            'every_old_alias_resolves_into_manifest': True,
            'unbound_family_files': [],
        })

        # ---------------- prospective binding ----------------
        state['phase'] = 'binding'
        binding = {
            'recorded_before_compile': True,
            'source': EXPECT['source_sha'] == sha(SRC) == inputs['reviewed_source']['sha256'],
            'object': own_native[str(FRESH / (MOD + '.olean'))] == EXPECT['object_sha'],
            'ilean': own_native[str(FRESH / (MOD + '.ilean'))] == EXPECT['ilean_sha'],
            'loader': len(loaded) == EXPECT['loader'],
            'old_modules': len(selection) == EXPECT['old_modules'],
            'family': len(family_rows) == EXPECT['family_files'] + 2,
            'declarations': len(decls) == EXPECT['decls'],
            'generated': generated == EXPECT['generated'],
            'public': public == EXPECT['public'],
            'private': private == EXPECT['private'],
            'tool': sha(TOOL) == TOOL_SHA,
        }
        assert all(binding.values()), binding
        save('prospective-hash-binding.json', {
            'expectations': 'prospective-expectations.json',
            'matches': binding,
            'actual': {'source_sha256': sha(SRC),
                       'object_sha256': own_native[str(FRESH / (MOD + '.olean'))],
                       'ilean_sha256': own_native[str(FRESH / (MOD + '.ilean'))],
                       'loader': len(loaded), 'old_modules': len(selection),
                       'family_files': len(family_rows), 'declarations': len(decls),
                       'generated': generated, 'public': public, 'private': private},
            'post_hoc_rewrite': False})

        # ---------------- source text has no hidden escape hatch ----------------
        src_text = SRC.read_text()
        assert src_text.splitlines()[0] == 'import AnchoredTubeGeometry'
        assert len(re.findall(r'^\s*(sorry|admit)\b', src_text, re.M)) == 0
        assert re.search(r'\baxiom\s+\w', src_text) is None
        assert re.search(r'\bunsafe\s+(def|theorem|instance)', src_text) is None
        assert re.search(r'\bpartial\s+(def|theorem)', src_text) is None
        assert '@[implemented_by' not in src_text
        assert ('import ' + MOD) not in src_text  # no self-import / author fallback
        # no target declaration smuggles the literal structure as a new definition
        assert not any(n.split('.')[-1] == 'RegularRayChart' for n in decls)

        # ---------------- read-only after-controls ----------------
        state['phase'] = 'readonly-after'
        after = {k: prefix_manifest(v) for k, v in read_only.items()}
        after_digest = {k: digest(v) for k, v in after.items()}
        assert after_digest == before_digest, ('read-only drift', before_digest, after_digest)
        assert sha(author_src) == EXPECT['source_sha']
        assert sha(AUTHOR / 'evidence/verification.json') == EXPECT['author_verification_sha']
        save('readonly-after.json', {'digests': after_digest,
                                     'counts': {k: len(v) for k, v in after.items()},
                                     'matches_before': after_digest == before_digest})

        # ---------------- committed concise index of local large evidence ----------------
        large = []
        for rel in ['actual-loader.json', 'namespace-aliases.json', 'old-selection.json',
                    'native-family-manifest.json', 'all-owned-run.json']:
            p = EVID / rel
            large.append({'path': str(p), 'bytes': p.stat().st_size, 'sha256': sha(p)})
        for p in sorted(LOGS.iterdir()):
            large.append({'path': str(p), 'bytes': p.stat().st_size, 'sha256': sha(p)})
        for p in sorted(FRESH.iterdir()):
            large.append({'path': str(p), 'bytes': p.stat().st_size, 'sha256': sha(p)})
        (SCOPE / 'LOCAL_EVIDENCE_INDEX.json').write_text(json.dumps({
            'note': 'Large ledgers, logs and the fresh object/ilean stay local in this '
                    'worktree and are bound by SHA-256 here; concise receipts and the '
                    'reviewed source are committed.',
            'worktree': str(ROOT), 'task': 'DS-017-RAY-TRANSPORT-REVIEW',
            'local_large': large}, indent=2) + '\n')

        verdict = {
            'task': 'DS-017-RAY-TRANSPORT-REVIEW',
            'status': 'INDEPENDENT_KERNEL_PROVENANCE_GATE_PASS',
            'at': datetime.now(timezone.utc).isoformat(),
            'reviewer': 'DeepSeek proof engineer <deepseek@local.invalid>',
            'author_of_reviewed_source': 'Codex',
            'reviewed_source_sha256': EXPECT['source_sha'],
            'reviewed_source_lines': EXPECT['source_lines'],
            'source_copied_verbatim': True,
            'author_raw_verification_sha256': EXPECT['author_verification_sha'],
            'tool_sha256': TOOL_SHA, 'tool_version': version,
            'fresh_reference_builds': 0, 'fresh_new_sources': 1,
            'fresh_compile_exit_code': rec['exit_code'],
            'fresh_whole_source_zero_diagnostics': True,
            'fresh_object_sha256': own_native[str(FRESH / (MOD + '.olean'))],
            'fresh_object_matches_author': True,
            'fresh_ilean_matches_author': True,
            'all_owned': len(decls), 'public': public, 'private': private,
            'generated_including_private': generated,
            'all_private_generated_included': True,
            'stored_indexed_equal': coverage['stored'] == coverage['indexed'] == len(decls),
            'strict_safety': True, 'standard_three_only': True,
            'axioms_observed': sorted({x for d in decls.values() for x in d['axioms']}),
            'actual_loader': len(loaded), 'own_modules_in_loader': 1,
            'old_modules_in_loader': len(loaded) - 1,
            'old_selection_equals_author_exact_pure_end_choice': True,
            'author_target_or_author_evidence_prefix_used': False,
            'author_actual_loader_module_set_matches': True,
            'old_alias_family_files': len(aliases),
            'native_family_unique_files': len(fam_list),
            'native_family_digest': digest(fam_list),
            'prospective_hash_binding': True,
            'read_only_peer_and_author_prefixes_fixed': True,
            'semantic_consumers_compiled': True,
            'arbitrary_ambient_homeomorphism_M_to_N': True,
            'exact_F_ray_center_whole_domain_tube_images': True,
            'symm_restores_original_q': True,
            'full_domain_LF_and_disjointness': True,
            'inverse_bound_only_R_le_S_and_exterior_fix_including_equality': True,
            'ambientExtend_credited_reuse_not_new_geometry': True,
            'actual_translation_nonidentity_calibration': True,
            'generic_inverse_center_and_full_LF_consumers': True,
            'root_integration_claimed': False,
            'global_family_or_S2_claimed': False,
        }
        save('verification.json', verdict)
        state.update({'phase': 'done', 'status': verdict['status'],
                      'finished_at': datetime.now(timezone.utc).isoformat(),
                      'seconds': time.time() - started,
                      'fresh_object_sha256': verdict['fresh_object_sha256'],
                      'all_owned': len(decls), 'generated': generated,
                      'actual_loader': len(loaded),
                      'native_family': len(fam_list)})
        save('gate-status.json', state)
        print(json.dumps({k: state[k] for k in ['status', 'seconds', 'all_owned',
                                                'generated', 'actual_loader',
                                                'native_family']}, indent=2))
        return 0
    except BaseException:
        (EVID / 'FAILURE.txt').write_text(traceback.format_exc())
        state.update({'status': 'GATE_FAILED', 'phase': state.get('phase'),
                      'error': traceback.format_exc()[-4000:],
                      'finished_at': datetime.now(timezone.utc).isoformat(),
                      'seconds': time.time() - started})
        save('gate-status.json', state)
        print(traceback.format_exc())
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
