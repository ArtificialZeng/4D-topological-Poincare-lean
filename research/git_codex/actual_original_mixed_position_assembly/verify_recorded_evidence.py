#!/usr/bin/env python3
"""Check this scope's current bytes against all retained official build receipts.
No Lean rebuild or whole-bank traversal. Outputs an evidence record, not a proof.
"""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
checks = []

def check(label, condition):
    checks.append({"check": label, "pass": bool(condition)})
    if not condition:
        raise RuntimeError(label)

envpath = ROOT / 'environment/environment.json'
env = json.loads(envpath.read_text())
version = subprocess.check_output([env['lean'], '--version'], text=True).strip()
check('official Lean 4.35.0', '4.35.0' in version and 'eb6cafb7290e8bd5' in version)
receipts = []
for path in sorted((ROOT / 'build').glob('*.json')):
    r = json.loads(path.read_text())
    tag = path.stem
    snap = pathlib.Path(r['source_snapshot'])
    log = pathlib.Path(r['log_path'])
    config = pathlib.Path(r['environment_snapshot'])
    check(tag + ': source before/after/snapshot bytes',
          r['source_sha256'] == r['source_sha256_after'] == r['source_snapshot_sha256'] == sha(snap))
    check(tag + ': log bytes', sha(log) == r['log_sha256'])
    check(tag + ': environment archive and before/after',
          r['environment_sha256'] == r['environment_sha256_after'] == sha(config))
    check(tag + ': wrapper bytes', sha(ROOT / 'environment/build.py') == r['wrapper_sha256'])
    check(tag + ': exact official executable and isolated scope',
          r['command'][0] == env['lean'] and pathlib.Path(r['cwd']) == ROOT
          and r['command'][3] == '--root=' + str(ROOT / 'source'))
    check(tag + ': no unrecorded timeout/resource failure', r['watchdog_reason'] is None)
    receipts.append((path, r))

sources = sorted((ROOT / 'source').glob('*.lean'))
current = []
for src in sources:
    matches = [(p, r) for p, r in receipts
               if r['module'] == src.stem and r['exit_code'] == 0 and r['source_sha256'] == sha(src)]
    check(src.name + ': current bytes have successful receipt', len(matches) > 0)
    p, r = matches[-1]
    obj = pathlib.Path(r['olean_path'])
    check(src.name + ': successful object is current', sha(obj) == r['olean_sha256'])
    log = pathlib.Path(r['log_path']).read_text()
    check(src.name + ': current successful build has no warnings/errors',
          ': warning:' not in log and ': error:' not in log)
    check(src.name + ': current source has no placeholder',
          not re.search(r'\b(sorry|sorryAx|admit)\b', src.read_text()))
    current.append({"module": src.stem, "source": str(src.relative_to(ROOT)),
                    "source_sha256": sha(src), "object_sha256": sha(obj),
                    "receipt": str(p.relative_to(ROOT)), "receipt_sha256": sha(p)})

audit = next(x for x in current if x['module'] == 'AuditOriginalMixedAssembly')
ar = json.loads((ROOT / audit['receipt']).read_text())
alog = pathlib.Path(ar['log_path']).read_text()
check('owned/current module std3/safety marker',
      'ORIGINAL_RAW_TYPE_NO_EXTRA_PREMISES_STD3_SAFETY_PASS' in alog)
check('honest scope marker', 'FINITE_MIXED_POSITION_ONLY_NOT_EMBEDDED_DUAL_DET' in alog)
rows = [line.split('\t') for line in alog.splitlines() if line.startswith('AUDIT\t')]
modules = {m: int(n) for m, n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$', alog, re.M)}
total = int(re.search(r'^ALL\t(\d+)$', alog, re.M)[1])
check('all current source module origins represented exactly', set(modules) == {s.stem for s in sources})
check('module counts sum to ALL, unique declarations',
      sum(modules.values()) == total == len(rows) == len({r[2] for r in rows}))
freeze = json.loads((ROOT / 'TARGET_FREEZE.json').read_text())
check('unchanged original target source', sha(pathlib.Path(freeze['source'])) == freeze['source_sha256'])
check('unchanged original target frozen bytes', sha(ROOT / freeze['source_snapshot']) == freeze['source_sha256'])
for interface in freeze['intermediate_interfaces']:
    check('unchanged producer interface: ' + interface['name'],
          sha(pathlib.Path(interface['source'])) == interface['source_sha256'] == sha(ROOT / interface['snapshot']))
original = (ROOT / freeze['source_snapshot']).read_text()
raw = (ROOT / 'source/OriginalMixedPositionRaw.lean').read_text()
statement = original[original.index('def originalRelativeMixedPositionTarget : Prop :='):original.index('\n#print axioms originalCollarFirstSheetIsolationTarget')].rstrip()
statement = statement.replace('def originalRelativeMixedPositionTarget : Prop :=', 'theorem actual_original_relative_mixed_position :', 1)
check('literal raw source preserves the complete original quantified statement', statement + ' :=\n  originalRelativeMixedPositionTarget_holds' in raw)
check('full target and raw consumer successful source bound',
      {'OriginalMixedPositionMain', 'OriginalMixedPositionRaw'} <= {x['module'] for x in current})

# Resolve and hash only immediate imports; existing transitive supplier proofs
# are reused, not reconstructed or claimed freshly audited here.
imports = sorted({line.split()[1] for s in sources for line in s.read_text().splitlines()
                  if line.startswith('import ')} | {'OriginalMixedPositionTarget'})
resolved = []
for mod in imports:
    candidates = [pathlib.Path(p) / (mod.replace('.', '/') + '.olean') for p in env['LEAN_PATH'].split(':')]
    obj = next((p for p in candidates if p.exists()), None)
    check('immediate import resolves: ' + mod, obj is not None)
    local = mod in {s.stem for s in sources}
    check('own immediate import resolves to own object: ' + mod,
          not local or obj == ROOT / 'objects' / (mod + '.olean'))
    entry = {"module": mod, "object": str(obj), "object_sha256": sha(obj), "owned": local}
    supplier_source = obj.parent.parent / 'source' / (mod + '.lean')
    if supplier_source.exists():
        entry.update(source=str(supplier_source), source_sha256=sha(supplier_source))
        if not local:
            supplier_receipts = []
            for rp in sorted((obj.parent.parent / 'build').glob(mod + '-*.json')):
                rr = json.loads(rp.read_text())
                if rr.get('exit_code') == 0 and rr.get('source_sha256') == sha(supplier_source) and rr.get('olean_sha256') == sha(obj):
                    supplier_receipts.append(rp)
            if supplier_receipts:
                rp = supplier_receipts[-1]
                rr = json.loads(rp.read_text())
                check('selected supplier source/object/log receipt: ' + mod,
                      rr['source_sha256'] == rr['source_sha256_after'] == sha(pathlib.Path(rr['source_snapshot']))
                      and sha(pathlib.Path(rr['log_path'])) == rr['log_sha256'])
                entry.update(receipt=str(rp), receipt_sha256=sha(rp))
            if mod in {'OriginalMixedPositionTarget', 'ProtectedPreparationMain', 'ProtectedMixedTripleCore'}:
                check('critical original target/producer source-object receipt exists: ' + mod,
                      len(supplier_receipts) > 0)
    resolved.append(entry)

result = {
    "schema": "freedman4d/original-mixed-position-assembly-evidence/v1",
    "status": "AUTHOR_VERIFIED_EXACT_ORIGINAL_MIXED_POSITION",
    "recorded_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "scope": str(ROOT), "lean_version": version, "environment_sha256": sha(envpath),
    "wrapper_sha256": sha(ROOT / 'environment/build.py'),
    "verification_script_sha256": sha(pathlib.Path(__file__)),
    "current_modules": current, "owned_declaration_counts": modules,
    "owned_declarations_total": total,
    "private_count": sum('private=true' in r for row in rows for r in row),
    "generated_count": sum('generated=true' in r for row in rows for r in row),
    "build_attempts": len(receipts), "successful_attempts": sum(r['exit_code'] == 0 for _, r in receipts),
    "failed_attempts_retained": [p.stem for p, r in receipts if r['exit_code'] != 0],
    "immediate_imports_resolved": resolved, "checks": checks,
    "limits": ["Not an independent semantic review of these author proofs",
               "No whole-bank rebuild, hash census, or repeated supplier review",
               "The conclusion is the finite originalRelativeMixedPositionTarget only",
               "Both genuine producer theorems are consumed without additional original hypotheses",
               "No embedded disk, dual, Whitney move, DET, Casson, cancellation or product conclusion"]
}
(ROOT / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({"status": result['status'], "checks": len(checks),
                  "ALL": total, "modules": modules, "attempts": len(receipts),
                  "failures_retained": len(result['failed_attempts_retained'])}))
