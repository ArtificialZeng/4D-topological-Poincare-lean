from pathlib import Path
import json
import re

here = Path.cwd()
i3 = here.parent / 'lead_h1_i3_chain_r16'
base = json.loads((here/'environment/pre-continuation5.json').read_text())
peer = json.loads((i3/'environment/environment.json').read_text())
accepted = set(base['LEAN_PATH'].split(':'))
peer_roots = [Path(x) for x in peer['LEAN_PATH'].split(':')]
collected, names, absent = {}, set(), set()
regex = re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)', re.M)

def visit(name):
    if name in names: return
    names.add(name)
    obj = Path(*name.split('.')).with_suffix('.olean')
    if any((Path(r)/obj).is_file() for r in accepted): return
    provider = next((r for r in peer_roots if (r/obj).is_file()), None)
    if provider is None:
        absent.add(name)
        return
    collected[name] = str(provider)
    stem = obj.with_suffix('.lean')
    src = next((p for p in (provider.parent/'source'/stem, provider.parent/stem,
                            provider/'source'/stem) if p.is_file()),None)
    if src:
        for dep in regex.findall(src.read_text()): visit(dep)
    else:
        absent.add(name+' (source unavailable)')

for m in ('DGPI5','H1I3InitialStripRank'): visit(m)
(here/'dev/collar/peer-supply.json').write_text(json.dumps(
    {'collected':collected,'absent':sorted(absent)},indent=2)+'\n')
print(len(collected), 'modules from', len(set(collected.values())), 'directories')
print('absent:',sorted(absent)[:15])
