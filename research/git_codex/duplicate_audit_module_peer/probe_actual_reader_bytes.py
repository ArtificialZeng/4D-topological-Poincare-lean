"""Official Lean fixture for the exact two existing 783-byte reader bodies.

No Git invocation. The imported NormalizedHandleExtension module is an explicit
one-theorem SOFTWARE FIXTURE, not the real CX-001 proof or a project receipt.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
E = W / 'evidence/exact-existing-reader-bytes'
assert not E.exists()
E.mkdir()
SPEC = importlib.util.spec_from_file_location('reviewed_validation', ROOT / 'tools/proof_orchestrator/validation.py')
v = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(v)
local = json.loads((ROOT / 'coord/LOCAL_ENVIRONMENT.json').read_text())
tool = Path(local['lean']).resolve()
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
inputs = [ROOT / 'coord/milestones/CX-001' / stamp / 'AllOwned.lean'
          for stamp in ['20261018T031058Z', '20261018T031152Z']]
body = inputs[0].read_bytes()
assert len(body) == 783 and body == inputs[1].read_bytes()
expected = '21824886ad0d30c16f65b47a66672859d50be320eb5b929939e3960a69853871'
assert all(sha(p) == expected for p in inputs)
fixture = E / 'fixture'
proof = fixture / 'proofs/NormalizedHandleExtension.lean'
proof.parent.mkdir(parents=True)
proof.write_text('theorem software_fixture_only : True := True.intro\n')
rows = [{'source': 'proofs/NormalizedHandleExtension.lean', 'module': 'NormalizedHandleExtension',
         'object': 'objects/NormalizedHandleExtension.olean', 'log': 'proof.txt'}]
for index, part in enumerate(['first', 'second'], 1):
    source = 'coord/milestones/CX-TEST/' + part + '/AllOwned.lean'
    p = fixture / source
    p.parent.mkdir(parents=True)
    p.write_bytes(body)
    rows.append({'source': source, 'module': 'AllOwned',
                 'object': ('objects/' if index == 1 else 'duplicate-objects/0002/') + 'AllOwned.olean',
                 'log': part + '-compile.txt', 'zero': 'zero-owned-%04d' % index})
objects = E / 'objects'
objects.mkdir()
base_env = {k: val for k, val in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
base_env['LEAN_PATH'] = os.pathsep.join([str(objects), str(tool.parent.parent / 'lib/lean')])
base_env['PYTHONDONTWRITEBYTECODE'] = '1'
version = subprocess.check_output([str(tool), '--version'], env=base_env, text=True, timeout=30).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
runs, zero_counts = [], []
deadline = time.monotonic() + 90


def run(label, command, env, text=None):
    started = time.monotonic()
    proc = subprocess.run(command, cwd=fixture, env=env, input=text, text=True,
                          capture_output=True, timeout=deadline - time.monotonic())
    log = proc.stdout + proc.stderr
    (E / label).write_text(log)
    runs.append({'command': command, 'exit_code': proc.returncode,
                 'seconds': time.monotonic() - started, 'log': label, 'log_sha256': sha(E / label)})
    assert proc.returncode == 0, log
    return log


for row in rows:
    (E / row['object']).parent.mkdir(parents=True, exist_ok=True)
    run(row['log'], v._compile_command(tool, fixture, E, row), base_env)
    if 'zero' in row:
        reader = v._audit_source(['AllOwned'])
        (E / (row['zero'] + '.lean')).write_text(reader)
        env = dict(base_env, LEAN_PATH=str((E / row['object']).parent) + os.pathsep + base_env['LEAN_PATH'])
        log = run(row['zero'] + '.txt', [str(tool), '--stdin'], env, reader)
        declarations, loaded = v._parse_audit(log, ['AllOwned'], allow_empty=True)
        assert not declarations
        assert [p for m, p in loaded if m == 'AllOwned'] == [str(E / row['object'])]
        zero_counts.append(len(declarations))
reader = v._audit_source(['NormalizedHandleExtension', 'AllOwned'])
(E / 'main-audit.lean').write_text(reader)
log = run('main-audit.txt', [str(tool), '--stdin'], base_env, reader)
declarations, loaded = v._parse_audit(log, ['NormalizedHandleExtension', 'AllOwned'])
assert len(declarations) == 1 and declarations[0]['module'] == 'NormalizedHandleExtension'
assert all('duplicate-objects' not in path for _, path in loaded)
assert all(sha(p) == expected for p in inputs)
verification = {'status': 'EXACT_EXISTING_READER_BYTES_OFFICIAL435_FIXTURE_PASS',
                'input_readers': {str(p): sha(p) for p in inputs}, 'input_bytes': 783,
                'tool_version': version, 'compile_count': 3, 'all_compile_exit_zero': True,
                'isolated_owned_counts': zero_counts, 'main_owned_fixture_count': len(declarations),
                'main_loader_excludes_duplicate_prefix': True, 'software_fixture_math_module_only': True,
                'real_CX001_mathematics_compiled': False, 'candidate_or_union_gate_receipt': False,
                'git_calls': False, 'original_reader_files_unchanged': True, 'runs': runs,
                'fresh_objects': {str(p): sha(p) for p in E.rglob('*.olean')}}
(E / 'verification.json').write_text(json.dumps(verification, indent=2) + '\n')
print(json.dumps({k: verification[k] for k in ['status', 'compile_count', 'isolated_owned_counts',
      'main_owned_fixture_count', 'git_calls']}, indent=2), flush=True)
