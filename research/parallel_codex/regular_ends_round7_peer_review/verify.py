"""Independent B7 fresh 15-source gate; shared proof/cache targets are read-only."""
from pathlib import Path
import datetime
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
PEER = Path(__file__).resolve().parent
ROOT = PEER.parents[2]
AUTHOR = PEER.parent / 'proper_recognition/round7'
B6 = PEER.parent / 'proper_recognition/round6'
B6PEER = PEER.parent / 'smooth_barriers_peer_review'
EV = PEER / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not any(OBJ.iterdir()), 'Preserve prior independent output; use an empty prefix.'
author_env = AUTHOR / 'evidence/environment.json'
conf = json.loads(author_env.read_text())
tool = Path(conf['tool'])
spec = importlib.util.spec_from_file_location('read_only_header_parser',
    ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
freeze_path = AUTHOR / 'source-freeze.json'
freeze = json.loads(freeze_path.read_text())
assert len(freeze) == 15
b6v_path = B6PEER / 'evidence/verification.json'
b6v = json.loads(b6v_path.read_text())
assert b6v['pass'] and b6v['source_count'] == 2 and b6v['public_count'] == 6
base = []
for p in conf['LEAN_PATH'].split(os.pathsep):
    if Path(p).resolve() == (AUTHOR / 'objects').resolve():
        continue
    if Path(p).resolve() == (B6 / 'objects').resolve():
        p = str(B6PEER / 'evidence/objects')
    if p and p not in base:
        base.append(p)
assert str(AUTHOR / 'objects') not in base and str(B6 / 'objects') not in base
assert base[0] == str(B6PEER / 'evidence/objects')
search = [Path(p) for p in conf['source_search_paths']]
assert not list((AUTHOR / 'ported').rglob('*.lean'))
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + base)
effective = EV / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'], 'tool': str(tool),
    'source_search_paths': list(map(str, search)),
    'round7_author_objects_removed': True,
    'round6_author_objects_replaced_by': str(B6PEER / 'evidence/objects'),
    'shared_targets_read_only': True}, indent=2) + '\n')

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def relative(path):
    return str(path.relative_to(ROOT))

def save(name, value):
    (EV / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

def status(stage, **extra):
    save('status.json', {'stage': stage, 'utc': datetime.datetime.now(
        datetime.timezone.utc).isoformat(), **extra})
    print(stage, extra, flush=True)

sources = {ROOT / p: h for p, h in freeze.items()}
assert all(sha(p) == h for p, h in sources.items())
ref = ROOT / 'stable435/differential-geometry'
mathlib = ROOT / 'stable435/formal/.lake/packages/mathlib'
fresh = {}
source_roots = {}
for p in sources:
    if p.parent == AUTHOR:
        name, sr = p.stem, AUTHOR
    elif p.is_relative_to(ref):
        name, sr = '.'.join(p.relative_to(ref).with_suffix('').parts), ref
    else:
        assert p.is_relative_to(mathlib)
        name, sr = '.'.join(p.relative_to(mathlib).with_suffix('').parts), mathlib
    fresh[name] = p
    source_roots[name] = sr
assert len(fresh) == 15

def headers(path):
    out = []
    prelude = False
    for line in clean(path.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module':
            continue
        if line == 'prelude':
            prelude = True
            continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m:
            break
        out.extend(m[1].split())
    if not prelude and 'Init' not in out:
        out.insert(0, 'Init')
    return out

def source_for(name):
    path = Path(*name.split('.')).with_suffix('.lean')
    found = next((d / path for d in search if (d / path).is_file()), None)
    assert found is not None, ('Unresolved real source', name)
    return found.resolve()

def cached_for(name):
    rel = Path(*name.split('.')).with_suffix('.olean')
    found = next((Path(d) / rel for d in base if (Path(d) / rel).is_file()), None)
    assert found is not None, ('Missing baseline object', name)
    assert not found.resolve().is_relative_to(AUTHOR / 'objects')
    assert not found.resolve().is_relative_to(B6 / 'objects')
    return found

modules = {}
order = []
visiting = set()

def visit(name):
    if name in modules:
        return
    assert name not in visiting, ('Header cycle', name)
    visiting.add(name)
    path = source_for(name)
    if name in fresh:
        assert path == fresh[name].resolve()
    for dep in headers(path):
        visit(dep)
    modules[name] = path
    visiting.remove(name)
    if name in fresh:
        order.append(name)

status('resolving-real-header-closure')
visit('RegularNeighborhoodConsumer')
assert set(fresh) <= set(modules) and set(order) == set(fresh)
assert 'Init' in modules
save('build-plan.json', [{'module': n, 'source': relative(fresh[n]),
    'source_sha256': sha(fresh[n]), 'source_root': relative(source_roots[n])} for n in order])

# Independently scan each explicit declaration, preserving namespace and section
# scope and accepting indentation. Generated semantic declarations are checked
# against the actual imported environment after compilation below.
pattern = re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?'
    r'(?:(?:noncomputable|public|protected|unsafe)\s+)*'
    r'(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+'
    r'(?P<name>[^\s({:=]+)')
inventory = {}
public = []
private = []
for name in order:
    path = fresh[name]
    stack = []
    decls = []
    body = clean(path.read_text())
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    for lineno, raw in enumerate(body.splitlines(), 1):
        line = raw.strip()
        if m := re.match(r'^namespace\s+(\S+)', line):
            stack.append(('namespace', m[1]))
            continue
        if re.match(r'^(?:(?:noncomputable|public)\s+)?section(?:\s|$)', line):
            stack.append(('section', ''))
            continue
        if re.match(r'^end(?:\s|$)', line):
            if stack:
                stack.pop()
            continue
        if not (m := pattern.match(line)):
            continue
        n = m['name']
        if n.startswith('_root_.'):
            n = n[len('_root_.'):]
        else:
            n = '.'.join([x for kind, x in stack if kind == 'namespace'] + [n])
        d = {'name': n, 'kind': m['kind'], 'private': bool(m['private']), 'line': lineno}
        decls.append(d)
        (private if d['private'] else public).append(n)
    inventory[relative(path)] = decls
assert len(public) == len(set(public)) == 73
save('declarations.json', inventory)

cache = {}
links = []
old_artifacts = {}
headers_sha = {}
status('creating-independent-read-only-overlay', header_count=len(modules), fresh_count=len(order))
for name, source in modules.items():
    headers_sha[relative(source)] = sha(source)
    if name in fresh:
        continue
    selected = cached_for(name)
    target = selected.resolve()
    artifacts = sorted(set([target] + list(target.parent.glob(target.name + '.*')) +
        list(target.parent.glob(target.stem + '.ir*'))))
    artifact_records = []
    for artifact in artifacts:
        h = sha(artifact)
        old_artifacts[relative(artifact)] = h
        artifact_records.append({'path': relative(artifact), 'sha256': h})
        if name.split('.')[0] in ['Mathlib', 'DifferentialGeometry']:
            dst = OBJ / Path(*name.split('.')).parent / artifact.name
            dst.parent.mkdir(parents=True, exist_ok=True)
            assert not dst.exists() and not dst.is_symlink(), ('Overlay collision', dst)
            dst.symlink_to(artifact)
            links.append({'module': name, 'link': relative(dst),
                          'target': relative(artifact), 'sha256': h})
    rec = {'source': relative(source), 'source_sha256': headers_sha[relative(source)],
           'selected_path': relative(selected), 'object': relative(target),
           'object_sha256': old_artifacts[relative(target)], 'artifacts': artifact_records}
    if target.is_relative_to(ROOT / 'research'):
        assert '_peer_review/evidence/objects/' in str(target), ('Unreviewed research cache', name, target)
        rec['provenance'] = 'independent peer-reviewed research cache'
    else:
        rec['provenance'] = 'unchanged package/reference/toolchain cache; reused without clean rebuild'
    cache[name] = rec
for n in ['CappedSmoothBarriers', 'ControlledSmoothBarriers']:
    assert Path(cache[n]['object']).parent == Path(relative(B6PEER / 'evidence/objects'))
    assert cache[n]['source'] in b6v['sources']
    assert cache[n]['source_sha256'] == b6v['sources'][cache[n]['source']]
save('cache-provenance.json', cache)
save('namespace-overlay-links.json', links)
save('selected-old-artifact-hashes-before.json', old_artifacts)
save('real-header-source-hashes-before.json', headers_sha)

controls = [Path(__file__), author_env, freeze_path, AUTHOR / 'build_deps.py',
    AUTHOR / 'verify.py', AUTHOR / 'evidence/verification.json',
    ROOT / 'research/build435stable/verify-current.py', tool, effective, b6v_path,
    B6 / 'source-freeze.json']
packages = [p for p in (ROOT / 'stable435/formal/.lake/packages').iterdir()
            if p.is_dir() and not p.name.startswith('.')]
for directory in [ROOT / 'stable435/formal', ref] + packages:
    for name in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (directory / name).is_file():
            controls.append(directory / name)
control_sha = {relative(p.resolve()): sha(p) for p in controls}
save('config-controls-hashes-before.json', control_sha)
save('source-freeze-snapshot.json', freeze)
status('fresh-compilation', fresh_source_count=15, all_explicit_public=73,
       tracked_old_artifacts=len(old_artifacts), overlay_links=len(links))
runs = []

def run(stage, source, root, output=None):
    cmd = [str(tool), '--root=' + str(root), str(source)]
    if output is not None:
        cmd += ['-o', str(output)]
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=PEER, env=env, capture_output=True, text=True)
    text = result.stdout + result.stderr
    log = EV / 'logs' / (stage.replace('.', '/') + '.log')
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(text)
    r = {'stage': stage, 'command': cmd, 'source': relative(source),
         'exit_code': result.returncode, 'diagnostic_bytes': len(text.encode()),
         'warnings': text.count('warning:'), 'seconds': round(time.monotonic() - start, 3),
         'log': relative(log)}
    if output is not None and result.returncode == 0:
        r.update({'object': relative(output), 'object_sha256': sha(output)})
    runs.append(r)
    save('runs.json', runs)
    print(stage, result.returncode, len(text.encode()), r['seconds'], flush=True)
    if result.returncode:
        print(text, flush=True)
        status('FAILED', stage_failed=stage)
        raise SystemExit(result.returncode)
    return text

for i, name in enumerate(order):
    output = OBJ / Path(*name.split('.')).with_suffix('.olean')
    assert not output.exists() and not output.is_symlink()
    output.parent.mkdir(parents=True, exist_ok=True)
    run(name, fresh[name], source_roots[name], output)
    status('fresh-compilation', complete=i + 1, total=15, latest=name)

# Read the actual environment's module ownership and generated declarations.
probe = EV / 'DeclarationInventory.lean'
probe.write_text('import RegularNeighborhoodConsumer\n\nopen Lean Elab Command in\nrun_cmd do\n'
    '  let env ← getEnv\n  let targets : Array Name := #[' +
    ', '.join('`' + n for n in order) + ']\n'
    '  for (n, _) in env.constants.toList do\n'
    '    if let some idx := env.getModuleIdxFor? n then\n'
    '      let m := env.header.moduleNames[idx.toNat]!\n'
    '      if targets.contains m then\n'
    '        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
inventory_text = run('declaration-inventory', probe, EV)
actual = []
allactual = []
for line in inventory_text.splitlines():
    if not line.startswith('DECL\t'):
        continue
    _, module, name, internal, private_flag = line.split('\t')
    d = {'module': module, 'name': name, 'internal_detail': internal == 'true',
         'private': private_flag == 'true'}
    allactual.append(d)
    if not d['internal_detail'] and not d['private']:
        actual.append(name)
save('compiled-module-declarations.json', allactual)
save('generated-public-census.json', {'source_scanned': public,
    'compiled_semantic_public': sorted(actual),
    'extra_generated_semantic_public': sorted(set(actual) - set(public)),
    'missing_source_public': sorted(set(public) - set(actual)),
    'excluded_implementation_detail_count': sum(d['internal_detail'] or d['private'] for d in allactual)})
assert not set(public) - set(actual), 'A scanned public declaration is absent from its compiled module.'
generated = sorted(set(actual) - set(public))
queries = public + generated
audit = EV / 'AxiomAudit.lean'
audit.write_text('import RegularNeighborhoodConsumer\n\n' +
    ''.join('#print axioms ' + n + '\n' for n in queries))
axlog = run('all-public-axioms', audit, EV)
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", axlog, re.M)
axioms = sorted({a.strip() for x in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',
    axlog) for a in x.split(',') if a.strip()})
status('rechecking-all-source-config-cache-hashes', query_count=len(queries))
after_headers = {p: sha(ROOT / p) for p in headers_sha}
after_controls = {p: sha(ROOT / p) for p in control_sha}
after_artifacts = {p: sha(ROOT / p) for p in old_artifacts}
save('real-header-source-hashes-after.json', after_headers)
save('config-controls-hashes-after.json', after_controls)
save('selected-old-artifact-hashes-after.json', after_artifacts)
new_objects = {relative(p): sha(p) for p in sorted(OBJ.rglob('*'))
               if p.is_file() and not p.is_symlink()}
save('fresh-object-hashes.json', new_objects)
save('probe-input-hashes.json', {relative(probe): sha(probe), relative(audit): sha(audit)})
unchanged = (headers_sha == after_headers and control_sha == after_controls
             and old_artifacts == after_artifacts)
passed = (len(runs) == 17 and all(r['exit_code'] == r['warnings'] == 0 for r in runs)
          and all(r['diagnostic_bytes'] == 0 for r in runs[:15])
          and reported == queries and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
          and unchanged and all(sha(p) == h for p, h in sources.items()))
research_count = sum(v['provenance'] == 'independent peer-reviewed research cache'
                     for v in cache.values())
result = {'pass': passed, 'status': 'PASS' if passed else 'FAIL',
    'sources': {relative(p): sha(p) for p in sources}, 'source_count': 15,
    'new_author_sources': 5, 'unchanged_library_sources': 10,
    'all_public_queries': queries, 'public_count': len(queries),
    'source_scanned_public_count': len(public), 'generated_semantic_public': generated,
    'private_helpers_count': len(private), 'axioms': axioms, 'runs': runs,
    'implicit_Init_included': True, 'actual_header_source_count': len(set(modules.values())),
    'module_count': len(modules), 'selected_old_artifact_count': len(old_artifacts),
    'overlay_link_count': len(links), 'reused_independent_research_objects': research_count,
    'round6_replaced_by_independent_objects': True, 'round7_author_objects_excluded': True,
    'header_hashes_unchanged': headers_sha == after_headers,
    'config_control_hashes_unchanged': control_sha == after_controls,
    'cached_artifact_hashes_unchanged': old_artifacts == after_artifacts,
    'hashes_unchanged': unchanged,
    'tracked_hash_count': len(set(headers_sha) | set(control_sha) | set(old_artifacts)),
    'unresolved_imports': [], 'missing_objects': [], 'forbidden_tokens': [],
    'source_patches': [], 'toolchain': subprocess.check_output([str(tool), '--version'], text=True).strip(),
    'scope': 'Independent mechanical fresh whole-source compilation of all selected fifteen frozen files, source and compiled-environment public inventory, transitive axiom queries, complete real header/config/selected cache and sidecar hashes before/after. Other library caches reused. This is not a full dependency rebuild or a mathematical semantic review of this batch.',
    'full_original_theorem_proved': False, 'submitted': False,
    'utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
save('verification.json', result)
status('PASS' if passed else 'FAIL', source_count=15, public_count=len(queries),
       actual_header_source_count=result['actual_header_source_count'],
       selected_old_artifact_count=len(old_artifacts), hashes_unchanged=unchanged)
raise SystemExit(0 if passed else 1)
