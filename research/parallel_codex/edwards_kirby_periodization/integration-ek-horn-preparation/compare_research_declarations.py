"""Read-only comparison of accepted raw vs new canonical compiled censuses.
Only the defining module and private-name module prefix are renamed.
"""
from pathlib import Path
import hashlib,json
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
P=json.loads((EV/'promotion.json').read_text());mp=P['import_rewrite_mapping']
inputs=[W/'cylinder-torus-root-independent/compiled-declarations.json',W.parent/'microbundle_relative_lift/horn-representative-independent/compiled-declarations.json',W.parent/'microbundle_relative_lift/actual-local-immersion-root-independent/compiled-declarations.json',EV/'compiled-declarations.json']
before={str(p):sha(p) for p in inputs};raw=[]
for p in inputs[:-1]:raw+=json.loads(p.read_text())
auto=json.loads((EV/'anonymous-instance-renamings.json').read_text());assert auto['pass']
automatic={d['raw']:d['canonical'] for d in auto['pairs']}
def rename(n):
 if n in automatic:return automatic[n]
 for a,b in mp.items():
  if n.startswith('_private.'+a+'.'):return '_private.'+b+'.'+n[len('_private.'+a+'.'):]
 return n
def val(d):return (d['internal'],d['private'],tuple(sorted(d['axioms'])))
expected={(mp[d['module']],rename(d['name'])):val(d) for d in raw}
actual={(d['module'],d['name']):val(d) for d in json.loads(inputs[-1].read_text())}
assert len(raw)==328 and len(expected)==328
assert expected==actual,('accepted raw / canonical census mismatch',set(expected)^set(actual),[(k,expected[k],actual[k]) for k in expected.keys()&actual.keys() if expected[k]!=actual[k]])
assert all(sha(p)==h for p,h in before.items())
v={'pass':True,'all_compiled':len(actual),'public':sum(not(v[0] or v[1]) for v in actual.values()),'equality':'Exact name,owner,private/internal flags,transitive axiom sets after only approved defining-module and private-module-prefix renaming','input_hashes':before,'anonymous_instance_name_changes':auto['pairs'],'no_lean_or_shared_objects_modified':True}
(EV/'research-canonical-census-comparison.json').write_text(json.dumps(v,indent=2)+'\n')
print('RAW/CANONICAL ACCEPTED DECLARATIONS MATCH',len(actual),v['public'])
