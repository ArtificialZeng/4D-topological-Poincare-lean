"""Write SUPPLIER_PINS.json: the environment hash; every NON-owned module imported by an owned module, resolved
through the scope's LEAN_PATH (first match wins) with its olean sha256; and every owned module's source/olean sha256."""
import hashlib, json, os, re
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
env_bytes = open(os.path.join(root, 'environment/environment.json'), 'rb').read()
env = json.loads(env_bytes)
path = env['LEAN_PATH'].split(':')
OWNED = ['RelativeCancellationAssemblyTarget', 'RelativeCancellationAssemblyRaw', 'RelativeCancellationAssembly', 'RelativeCancellationAssemblyRetains', 'GateRelativeCancellationAssembly']
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
objects, own = {}, {}
for m in OWNED:
    s = os.path.join(root, 'source', m + '.lean')
    own[m] = {'source_sha256': sha(s), 'olean_sha256': sha(os.path.join(root, 'objects', m + '.olean'))}
    for imp in re.findall(r'^import (\S+)', open(s).read(), re.M):
        if imp in OWNED or imp == 'Lean' or imp in objects:
            continue
        rel = imp.replace('.', '/') + '.olean'
        hit = next(os.path.join(d, rel) for d in path if os.path.exists(os.path.join(d, rel)))
        objects[imp] = {'path': hit, 'sha256': sha(hit)}
# root's transitively used objects (read-only; carry `exists_placedCP3`, `boxCP3Target_holds`)
for m in ['PairRelativeDef', 'PairRelativeTools', 'PairReplacementMain', 'PairReplacementDef']:
    rel = m + '.olean'
    hit = next(os.path.join(d, rel) for d in path if os.path.exists(os.path.join(d, rel)))
    objects[m] = {'path': hit, 'sha256': sha(hit), 'transitive': True}
out = {'environment_sha256': hashlib.sha256(env_bytes).hexdigest(), 'objects': objects, 'own': own}
open(os.path.join(root, 'SUPPLIER_PINS.json'), 'w').write(json.dumps(out, indent=2, ensure_ascii=False) + '\n')
print('ok', len(objects), 'supplier modules,', len(own), 'own')
