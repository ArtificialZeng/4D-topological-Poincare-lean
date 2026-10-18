"""Independent bounded native gate for the frozen resume-005 batch.

Mechanics adapted from accepted parametric_compactification/resume-007/verify.py
and the author's verify005.py. Mathematical review is separate, in REPORT.md.
No imported source, object, receipt, or tool/configuration is modified.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time

R = Path(__file__).resolve().parent
W = R.parent
ROOT = W.parents[1]
A = W / 'proper_joint_handles' / 'resume-005'
PEERS = [W / 'parametric_compactification' / x for x in ('resume-007', 'resume-006')]
EV = R / 'evidence'
OBJ = R / 'objects'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

def save(p, d):
    p.write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')

def clean(s):
    # The same nested-comment header-parser algorithm used by the accepted gate.
    out = []; i = 0; depth = 0; in_string = False
    while i < len(s):
        if depth:
            if s.startswith('/-', i): depth += 1; i += 2
            elif s.startswith('-/', i): depth -= 1; i += 2
            else:
                if s[i] == '\n': out.append('\n')
                i += 1
            continue
        if in_string:
            out.append(s[i])
            if s[i] == '\\' and i + 1 < len(s):
                out.append(s[i+1]); i += 2; continue
            if s[i] == '"': in_string = False
            i += 1; continue
        if s.startswith('/-', i): depth = 1; i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; out.append('\n')
        else:
            if s[i] == '"': in_string = True
            out.append(s[i]); i += 1
    return ''.join(out)

def imports(p):
    out = []; prelude = False
    for raw in clean(p.read_text()).splitlines():
        line = raw.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        out += m[1].split()
    if not prelude and 'Init' not in out: out.insert(0, 'Init')
    return out

def family(p):
    return sorted(set([p] + list(p.parent.glob(p.name + '.*')) +
                      list(p.parent.glob(p.stem + '.ir*')) +
                      list(p.parent.glob(p.stem + '.ilean'))))

def main():
    EV.mkdir(exist_ok=False)
    OBJ.mkdir(exist_ok=False)
    av = json.loads((A / 'verification.json').read_text())
    af = json.loads((A / 'final-freeze.json').read_text())
    ah = json.loads((A / 'source-sha256.json').read_text())
    cfg = json.loads((A / 'environment.json').read_text())
    acfg = json.loads((A / 'evidence/environment.json').read_text())
    assert av['status'] == 'author_verified_pending_independent_review'
    for n, h in af['files'].items(): assert sha(A/n) == h, ('author freeze mismatch', n)
    for n, h in ah.items(): assert sha(A/n) == h == av['sources'][n]
    for n, h in av['reference_sources'].items(): assert sha(n) == h
    for n, h in json.loads((A/'evidence/compiled-artifacts-sha256.json').read_text()).items():
        assert sha(A/n) == h, ('author compiled artifact mismatch', n)
    math = json.loads((A / 'source-order.json').read_text())
    refs = {n: Path(p) for n, p in json.loads((A/'reference-order.json').read_text()).items()}
    audits = ['NativeBoundaryFlowAxiomAudit', 'NativeBoundaryFlowAuditCheck']
    own = {n: A/(n+'.lean') for n in math+audits}
    fresh = dict(refs); fresh.update(own)
    assert len(math) == 15 and len(refs) == 5 and len(fresh) == 22
    assert set(A.glob('*.lean')) == set(own.values())
    math_lines = sum(len(own[n].read_text().splitlines()) for n in math)
    audit_lines = sum(len(own[n].read_text().splitlines()) for n in audits)
    assert math_lines == 1380 and audit_lines == 43 and math_lines + audit_lines == 1423
    for n, p in {**refs, **{n: own[n] for n in math}}.items():
        assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|partial|implemented_by)\b', clean(p.read_text())), n
    tool = Path(cfg['tool']); cwd = Path(cfg['cwd'])
    refroot = ROOT/'stable435/differential-geometry'
    assert cfg['tool'] == acfg['tool'] and cfg['cwd'] == acfg['cwd']
    version = subprocess.check_output([str(tool), '--version'], text=True).strip()
    assert version == av['toolchain'] and '4.35.0' in version
    peer_fresh = {}; peer_cache = {}; acceptance = {}
    expected_v = ['f928717ff241eb18bc453674263359b08c09b24d80043e3e371e2b5c047cd0c8',
                  'f72899fbfaab565bf9b818229410d1a3204e3dcf5df88f24cf003d4483c29beb']
    for peer, expected in zip(PEERS, expected_v):
        receipt = json.loads((peer/'root-acceptance.json').read_text())
        pv = json.loads((peer/'verification.json').read_text())
        assert receipt['status'] == 'ROOT_ACCEPTED_BOUNDED_SCOPE' and pv['status'] == 'PASS'
        assert sha(peer/'verification.json') == expected == receipt['verification_sha256']
        assert sha(peer/'REPORT.md') == receipt['report_sha256']
        if 'final_freeze_sha256' in receipt:
            assert sha(peer/'FINAL_FREEZE.json') == receipt['final_freeze_sha256']
        pf = json.loads((peer/'FINAL_FREEZE.json').read_text())
        entries = pf.get('frozen_files', {})
        assert entries, ('unrecognized peer freeze', peer, pf.keys())
        for n, d in entries.items():
            p = Path(n) if Path(n).is_absolute() else peer/n
            assert sha(p) == d['sha256'] and p.stat().st_size == d['bytes'], ('accepted artifact drift', str(p))
        for n, d in json.loads((peer/'evidence/fresh-object-artifacts.json').read_text()).items():
            peer_fresh[n] = (peer, d)
        for n, d in json.loads((peer/'evidence/cache-provenance.json').read_text()).items():
            peer_cache.setdefault(n, d)
        acceptance[str(peer)] = dict(verification_sha256=expected,
            root_acceptance_sha256=sha(peer/'root-acceptance.json'), report_sha256=sha(peer/'REPORT.md'),
            final_freeze_sha256=sha(peer/'FINAL_FREEZE.json'))
    blocked = [A, A.parent/'resume-004', A.parent/'resume-003']
    base = [p/'objects' for p in PEERS] + [Path(p) for p in acfg['LEAN_PATH'].split(':')
            if not any(Path(p).is_relative_to(q) for q in blocked)]
    base = list(dict.fromkeys(base))
    assert all(not any(p.is_relative_to(q) for q in blocked) for p in base)
    def prior_object(n):
        f = Path(*n.split('.')).with_suffix('.olean')
        return next((p/f for p in base if (p/f).is_file()), None)
    for n in fresh: assert prior_object(n) is None, ('fresh fallback available', n)
    search = list(map(Path, cfg['source_search_paths']))
    resolved = {}; order = []; headers = {}
    def visit(n):
        if n in resolved: return
        f = Path(*n.split('.')).with_suffix('.lean')
        p = fresh.get(n) or next((d/f for d in search if (d/f).is_file()), None)
        assert p, ('source missing', n)
        resolved[n] = p.resolve(); headers[n] = imports(p)
        for d in headers[n]: visit(d)
        order.append(n)
    for n in fresh: visit(n)
    assert len(resolved) == av['resolved_header_count']
    authorprov = json.loads((A/'evidence/actual-loader-provenance.json').read_text())
    authorimports = json.loads((A/'evidence/import-provenance.json').read_text())
    assert set(resolved) == set(authorprov) | set(audits)
    provenance = {}; reused_peers = []
    tracked = set(resolved.values()) | {tool, Path(__file__).resolve()}
    for n in af['files']: tracked.add(A/n)
    tracked.add(A/'final-freeze.json')
    for p in A.rglob('*'):
        if p.is_file() and ('objects' in p.parts or p.suffix in {'.olean', '.ilean'}): tracked.add(p.resolve())
    for peer in PEERS:
        for p in peer.rglob('*'):
            if p.is_file() and p.name not in {'events.jsonl', 'stderr.log', 'process.json', 'exit.json'}:
                tracked.add(p.resolve())
    for n, p in sorted(resolved.items()):
        if n in fresh: continue
        old = authorprov[n]; logical = prior_object(n)
        assert logical, ('accepted cache object absent', n)
        physical = logical.resolve(); sh = sha(p); oh = sha(physical)
        assert str(p) == old['source'] and sh == old['source_sha256'], ('author source mismatch', n)
        assert oh == old['object_sha256'], ('author object bytes mismatch', n)
        assert n in authorimports
        if n in peer_fresh:
            peer, receipt = peer_fresh[n]
            src = receipt['source']
            if isinstance(src, dict): sp, hh = src['source'], src['sha256']
            else: sp, hh = src, receipt['source_sha256']
            assert str(p) == sp and sh == hh
            assert str(physical) in receipt['artifacts'] and receipt['artifacts'][str(physical)] == oh
            assert physical.is_relative_to(peer/'objects')
            origin = 'ROOT_ACCEPTED independent '+peer.name+' freshly rebuilt prerequisite'
            reused_peers.append(n)
        else:
            assert physical == Path(old['physical_object']).resolve(), ('physical cache family changed', n)
            if n in peer_cache:
                q = peer_cache[n]
                assert q['source'] == str(p) and q['source_sha256'] == sh
                assert q['physical_object'] == str(physical) and q['object_sha256'] == oh
                origin = 'Exact cache family also locked by ROOT_ACCEPTED peer receipt'
            else:
                origin = 'Exact frozen author loader prerequisite; native project/toolchain cache'
        artifacts = family(physical); tracked.update(a.resolve() for a in artifacts)
        actual = logical
        if n.startswith('DifferentialGeometry.'):
            actual = OBJ/(n.replace('.', '/')+'.olean')
            actual.parent.mkdir(parents=True, exist_ok=True)
            for a in artifacts:
                link = actual.parent/a.name
                assert not link.exists() and not link.is_symlink()
                link.symlink_to(a)
        provenance[n] = dict(source=str(p), source_sha256=sh, selected_logical_object=str(actual),
            base_logical_object=str(logical), physical_object=str(physical), object_sha256=oh,
            origin=origin, artifacts={str(a): sha(a) for a in artifacts})
    assert set(reused_peers) == set(peer_fresh)
    for d in [ROOT/'stable435/formal', refroot] + [p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]:
        for n in ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'lakefile.lean']:
            if (d/n).is_file(): tracked.add((d/n).resolve())
    for p in tool.parent.iterdir():
        if p.is_file(): tracked.add(p.resolve())
    for p in tool.parent.parent.glob('lib/lean/*'):
        if p.is_file() and p.suffix in {'.dylib', '.so', '.a'}: tracked.add(p.resolve())
    env = os.environ.copy()
    for n in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(n, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJ]+base))
    save(EV/'environment.json', dict(tool=str(tool), cwd=str(cwd), LEAN_PATH=env['LEAN_PATH'],
        source_search_paths=list(map(str, search)), excluded_author_prefixes=list(map(str, blocked)),
        accepted_peer_prefixes=[str(p/'objects') for p in PEERS], target_fallbacks=[],
        namespace_overlay='Full actual DifferentialGeometry header closure: frozen artifact symlinks except five fresh regular reference objects.'))
    freeze = dict(status='frozen_inputs_for_independent_review', author=str(A),
        sources={n: dict(source=str(p), sha256=sha(p), lines=len(p.read_text().splitlines())) for n,p in fresh.items()},
        own_mathematical_lines=math_lines, own_command_audit_lines=audit_lines, total_own_source_lines=1423,
        author_final_freeze_sha256=sha(A/'final-freeze.json'),
        author_verification_sha256=sha(A/'verification.json'), accepted_prerequisites=acceptance,
        toolchain=version, infrastructure_origin=['parametric_compactification/resume-007/verify.py',
        'proper_joint_handles/resume-005/verify005.py'],
        infrastructure_reuse_is_not_independent_mathematical_review=True)
    save(R/'SOURCE_FREEZE.json', freeze)
    save(R/'source-sha256.json', {n: d['sha256'] for n,d in freeze['sources'].items()})
    (R/'source-sha256.txt').write_text(''.join(d['sha256']+'  '+str(p)+'\n' for (n,p),d in zip(fresh.items(),freeze['sources'].values())))
    save(EV/'source-resolution.json', {n: dict(source=str(p), imports=headers[n]) for n,p in resolved.items()})
    save(EV/'cache-provenance.json', provenance)
    save(EV/'accepted-prerequisite-coverage.json', dict(accepted=acceptance,
        reused_fresh_independent_modules=sorted(reused_peers), reused_module_count=len(provenance),
        all_reused_source_and_object_hashes_match_author_frozen_loader=True,
        prior_cache_also_matches_count=sum(n in peer_cache for n in provenance),
        no_author_resume003_resume004_resume005_object_prefixes=True))
    tracked.update([R/'SOURCE_FREEZE.json', R/'source-sha256.json', EV/'environment.json'])
    loader_code = '''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
    external = sorted({d for n in fresh for d in headers[n] if d not in fresh})
    prior_src = ''.join('import '+n+'\n' for n in external) + loader_code
    names = '#['+', '.join('`'+n for n in fresh)+']'
    reader_src = 'import NativeBoundaryFlowAuditCheck\n' + loader_code + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := '''+names+'''
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by declaration {n}"
        if ci matches .axiomInfo _ then throwError "New axiomatic declaration {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
'''
    (EV/'prior-loader.input').write_text(prior_src)
    (EV/'independent-auditor.input').write_text(reader_src)
    tracked.update([EV/'prior-loader.input', EV/'independent-auditor.input'])
    def hashes(): return {str(p): sha(p) for p in sorted(tracked)}
    print('Snapshot', len(tracked), 'source/object/tool/config/frozen receipt paths', flush=True)
    before = hashes(); save(EV/'hashes-before.json', before)
    runs=[]
    def run(stage, source=None, out=None, stdin=None):
        cmd=[str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
        if source:
            cmd += ['--root='+str(refroot if stage in refs else A), str(source)]
        else: cmd += ['--stdin']
        if out:
            out.parent.mkdir(parents=True, exist_ok=True)
            assert not out.exists() and not out.is_symlink(), ('fresh output present', out)
            cmd += ['-o', str(out)]
        t=time.monotonic()
        p=subprocess.run(cmd, input=stdin, cwd=cwd, env=env, capture_output=True, text=True)
        log=p.stdout+p.stderr; (EV/(stage+'.log')).write_text(log)
        row=dict(stage=stage,command=cmd,exit_code=p.returncode,seconds=round(time.monotonic()-t,3),
            warnings=log.count('warning:'), output_bytes=len(log.encode()))
        if out: row.update(source_sha256=sha(source),output=str(out),output_initially_absent=True,
                           object_sha256=sha(out) if p.returncode==0 else None)
        runs.append(row); save(EV/'runs.json',runs)
        print(stage,p.returncode,row['warnings'],row['output_bytes'],flush=True)
        if p.returncode: print(log,flush=True)
        assert p.returncode==0 and 'error:' not in log and row['warnings']==0,(stage,log)
        if out and stage not in audits: assert log=='',(stage,log)
        return log
    def loaders(log):
        d={}
        for line in log.splitlines():
            s=line.split('\t')
            if s[0]=='LOAD':
                assert len(s)==3 and s[1] not in d
                p=Path(s[2]); d[s[1]]=dict(selected_path=str(p),physical_object=str(p.resolve()),sha256=sha(p))
        return d
    old=loaders(run('prior-loader',stdin=prior_src))
    assert set(old)==set(resolved)-set(fresh),('prior header/loader difference',set(old)^(set(resolved)-set(fresh)))
    for n,d in old.items():
        q=provenance[n]
        assert d['physical_object']==q['physical_object'] and d['sha256']==q['object_sha256'],n
        assert d['selected_path']==q['selected_logical_object'],('native namespace family mismatch',n)
    save(EV/'prior-loader.json',old)
    build_order=list(refs)+list(own)
    save(EV/'fresh-build-order.json',build_order)
    for n in build_order:
        run(n,fresh[n],OBJ/(n.replace('.','/')+'.olean'))
    log=run('independent-all-owned',stdin=reader_src)
    loaded=loaders(log)
    assert set(loaded)==set(resolved),('full header/loader difference',set(loaded)^set(resolved))
    records={}
    for n,d in loaded.items():
        if n in fresh:
            p=OBJ/(n.replace('.','/')+'.olean')
            assert str(p)==d['selected_path']==d['physical_object'] and not p.is_symlink(),('fresh fallback',n)
            assert next(r['object_sha256'] for r in runs if r['stage']==n)==d['sha256']
        else: assert d==old[n],('old loader drift',n)
        records[n]=dict(**d,source=str(resolved[n]),source_sha256=sha(resolved[n]))
    rows=[]
    for line in log.splitlines():
        if line.startswith('DECL\t'):
            _,m,n,i,p,axs=line.split('\t')
            axes=[a.strip() for a in axs.strip('[]').split(',') if a.strip()]
            assert set(axes)<={'propext','Classical.choice','Quot.sound'}
            rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axes))
    assert len(rows)==len({r['name'] for r in rows})==223
    counts={n:sum(r['module']==n for r in rows) for n in fresh}
    assert {n:c for n,c in counts.items() if n not in audits}==av['compiled_counts']
    assert all(counts[n]==0 for n in audits)
    assert sum(counts[n] for n in math)==54 and sum(counts[n] for n in refs)==169
    save(EV/'all-owned-declarations.json',rows)
    save(EV/'compiled-owner-census.json',{n:[r for r in rows if r['module']==n] for n in fresh})
    save(EV/'actual-loader-provenance.json',records)
    fresh_artifacts={n:dict(source=str(p),source_sha256=sha(p),artifacts={str(a):sha(a) for a in family(OBJ/(n.replace('.','/')+'.olean'))}) for n,p in fresh.items()}
    save(EV/'fresh-object-artifacts.json',fresh_artifacts)
    after=hashes(); save(EV/'hashes-after.json',after)
    assert before==after,('read-only drift',[p for p in before if before[p]!=after[p]])
    result=dict(status='PASS',independent_nonauthor_review=True,model='gpt-6.1-sol',model_reasoning_effort='max',
        toolchain=version,scope='Frozen resume-005 bounded native full-W local flow and completeness; mathematical review reported separately.',
        full_source_compilations=22,fresh_own_mathematical_modules=math,fresh_reference_modules=list(refs),fresh_audit_modules=audits,
        own_mathematical_declarations=54,reference_declarations=169,all_compiled_declarations=223,counts=counts,
        private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),
        own_private_count=sum(r['private'] and r['module'] in math for r in rows),
        own_internal_count=sum(r['internal'] and r['module'] in math for r in rows),
        auxiliary_compiled_declarations=0,reader_emits_no_object=True,
        audit='Native collectAxioms, setExporting false, every module-owned constant without name filtering; reject axiomInfo/unsafe/partial/implemented_by, including both compiled command modules.',
        allowed_axioms=['propext','Classical.choice','Quot.sound'],observed_axioms=sorted({a for r in rows for a in r['axioms']}),
        fresh_source_diagnostics=0,warning_count=0,whole_sources_into_absent_outputs=True,
        resolved_recursive_source_headers=len(resolved),native_full_loader_modules=len(loaded),reused_modules=len(old),
        native_findOLean_exact_source_and_object_family=True,target_fallbacks=[],
        tracked_hash_count=len(before),before_after_hashes_equal=True,author_final_freeze_unchanged=True,
        accepted_prerequisites=acceptance,reused_root_accepted_fresh_modules=sorted(reused_peers),
        mathematical_sources_modified=[],write_scope='proper_flow_review only',
        mechanically_shared_infrastructure=True,independent_mathematics_in_report=True,
        global_joint_continuity_proved=False,regular_slab_homeomorphism_proved=False,original_poincare_theorem_complete=False,
        root_owns_acceptance_and_integration=True,runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
    save(EV/'native-verification.json',result)
    print('NATIVE PASS:',len(fresh),'full sources;',len(rows),'declarations;',len(loaded),'headers;',len(before),'unchanged hashes',flush=True)

if __name__ == '__main__': main()
