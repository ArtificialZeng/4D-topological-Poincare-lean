"""Small follow-up: exact cached header, actual local custom module, repair axiom audit."""
import asyncio
import dataclasses
import hashlib
import json
import os
import subprocess
import time

from axle import AxleClient
from run_evaluation import BASE, FIX, OUT, LEAN, BANK, save, local


async def main():
    objects = BASE / 'custom-local-objects'
    objects.mkdir(exist_ok=False)
    source = FIX / 'Lean4D_AXLE_PrivateProbe.lean'
    source.write_text('def localProbeValue : Nat := 17\n')
    env = os.environ.copy()
    env['LEAN_PATH'] = str(objects) + ':' + str(BANK)
    p = subprocess.run([str(LEAN), '-o', str(objects / (source.stem + '.olean')), str(source)],
                       env=env, capture_output=True, text=True, timeout=30)
    save('local-custom-module-build', dict(exit_code=p.returncode, stdout=p.stdout, stderr=p.stderr))
    assert p.returncode == 0
    custom = FIX / 'ActualCustomImport.lean'
    custom.write_text('import Lean4D_AXLE_PrivateProbe\nimport Mathlib.Tactic\n'
                      'theorem localProbeTest : localProbeValue = 17 := rfl\n')
    t = time.monotonic()
    p = subprocess.run([str(LEAN), str(custom)], env=env, capture_output=True, text=True, timeout=30)
    save('local-actual-custom-import', dict(exit_code=p.returncode, seconds=time.monotonic()-t,
                                         stdout=p.stdout, stderr=p.stderr, lean_path=env['LEAN_PATH']))
    assert p.returncode == 0
    cached = FIX / 'LocallyFiniteCachedHeader.lean'
    cached.write_text((FIX/'LocallyFinite.lean').read_text().replace(
        'import Mathlib.Topology.LocallyFinite\nimport Mathlib.Tactic\n', 'import Mathlib\n', 1))
    version = FIX / 'Version.lean'
    version.write_text('import Mathlib\n#eval Lean.versionString\n')
    async with AxleClient(api_key='', url='https://axle.axiommath.ai',
                          max_concurrency=1, base_timeout_seconds=15) as client:
        for label, path, method, extra in [
                ('actual-custom-import', custom, 'check', {'theorems_only':False}),
                ('topology-cached-header', cached, 'check', {'theorems_only':False}),
                ('topology-cached-states', cached, 'extract_proof_states', {}),
                ('server-version', version, 'check', {'theorems_only':False})]:
            request = dict(content=path.read_text(), environment='lean-4.35.0',
                           ignore_imports=False, timeout_seconds=30, **extra)
            save(label+'-request', request)
            t = time.monotonic()
            result = await asyncio.wait_for(getattr(client,method)(**request),60)
            receipt = dict(operation=method, elapsed_seconds=time.monotonic()-t,
                           authentication='anonymous/no key', response=dataclasses.asdict(result))
            save(label,receipt)
            print(label,round(receipt['elapsed_seconds'],3),getattr(result,'okay',None),flush=True)
    audit = FIX / 'RepairedAudit.lean'
    audit.write_text((FIX/'Repaired.lean').read_text()+'\n#print axioms axletest\n')
    local('repaired-axioms',audit)


if __name__ == '__main__':
    asyncio.run(main())
