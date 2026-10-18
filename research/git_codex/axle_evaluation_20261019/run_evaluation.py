"""Bounded, anonymous AXLE evaluation. Only explicit standalone fixtures leave disk."""
import asyncio
import dataclasses
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from axle import AxleClient

BASE = Path(__file__).resolve().parent
FIX = BASE / 'fixtures'
OUT = BASE / 'evidence'
ROOT = BASE.parents[2]
LEGACY = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
LEAN = LEGACY / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
BANK = ROOT / 'research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects'


def save(name, data):
    (OUT / (name + '.json')).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


def local(name, path):
    env = os.environ.copy()
    env['LEAN_PATH'] = str(BANK)
    t = time.monotonic()
    p = subprocess.run([str(LEAN), str(path)], env=env, capture_output=True, text=True, timeout=45)
    data = dict(exit_code=p.returncode, seconds=time.monotonic()-t, stdout=p.stdout, stderr=p.stderr,
                source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(), lean=str(LEAN), lean_path=str(BANK))
    save('local-' + name, data)
    print('local', name, p.returncode, round(data['seconds'], 3), flush=True)
    return data


async def main():
    # Explicit blank key prevents accidental environment-key lookup or paid authentication.
    async with AxleClient(api_key='', url='https://axle.axiommath.ai',
                          max_concurrency=1, base_timeout_seconds=15) as client:
        envs = await asyncio.wait_for(client.environments(timeout_seconds=15), 30)
        save('sdk-environments', envs)
        assert any(e['name'] == 'lean-4.35.0' for e in envs)
        results = []

        async def call(label, operation, file, **extras):
            request = dict(content=(FIX / file).read_text(), environment='lean-4.35.0',
                           ignore_imports=False, timeout_seconds=30, **extras)
            save(label + '-request', request)
            t = time.monotonic()
            try:
                value = await asyncio.wait_for(getattr(client, operation)(**request), 60)
                data = dataclasses.asdict(value)
                receipt = dict(operation=operation, elapsed_seconds=time.monotonic()-t,
                               authentication='anonymous/no key', response=data)
            except Exception as exc:
                receipt = dict(operation=operation, elapsed_seconds=time.monotonic()-t,
                               error_type=type(exc).__name__, error=str(exc))
            save(label, receipt)
            results.append(dict(label=label, **receipt))
            print(label, round(receipt['elapsed_seconds'],3),
                  json.dumps({k: receipt.get('response', {}).get(k) for k in ['okay','failed_declarations']}),
                  receipt.get('error_type',''), flush=True)
            return receipt

        for label, file in [('valid','Valid.lean'), ('false','FalseProof.lean'),
                            ('sorry','Sorry.lean'), ('axiom','Axiom.lean'),
                            ('real-topology','LocallyFinite.lean'), ('custom-import','CustomImport.lean')]:
            await call(label, 'check', file, theorems_only=False)
            local(label, FIX / file)
        await call('verify-valid', 'verify_proof', 'Valid.lean',
                   formal_statement=(FIX/'NatStatement.lean').read_text(), permitted_sorries=[],
                   allow_statement_axioms=False, allow_bv_decide=False)
        await call('verify-sorry', 'verify_proof', 'Sorry.lean',
                   formal_statement=(FIX/'FalseStatement.lean').read_text(), permitted_sorries=[],
                   allow_statement_axioms=False, allow_bv_decide=False)
        await call('verify-weakened', 'verify_proof', 'Weakened.lean',
                   formal_statement=(FIX/'FalseStatement.lean').read_text(), permitted_sorries=[],
                   allow_statement_axioms=False, allow_bv_decide=False)
        await call('topology-states', 'extract_proof_states', 'LocallyFinite.lean')
        repaired = await call('repair-incomplete', 'repair_proofs', 'Incomplete.lean',
                              repairs=['apply_terminal_tactics'], terminal_tactics=['omega'])
        content = repaired.get('response', {}).get('content')
        if content:
            (FIX/'Repaired.lean').write_text(content)
            local('repaired', FIX/'Repaired.lean')
            await call('verify-repaired', 'verify_proof', 'Repaired.lean',
                       formal_statement=(FIX/'NatStatement.lean').read_text(), permitted_sorries=[],
                       allow_statement_axioms=False, allow_bv_decide=False)
        save('all-results', results)


if __name__ == '__main__':
    asyncio.run(main())
