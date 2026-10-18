"""One-time integration of independently reviewed 196 -> 207 sources."""
from pathlib import Path
import hashlib,json,re
r=Path(__file__).resolve().parents[2];p=r/'stable435/formal';g=r/'research/build435stable'
def sha(q): return hashlib.sha256(q.read_bytes()).hexdigest()
reviews=['research/finite_tower_boundary_peer_review/evidence/verification.json','research/infinite_actual_tower_peer_review/verification.json','research/infinite_linear_final_topology_peer_review/verification.json','research/finite_branch_two_kink_peer_review/verification.json','research/infinite_tower_boundary_peer_review/evidence/verification.json']
for f in reviews:
 d=json.loads((r/f).read_text());assert d.get('status')=='pass' or d.get('pass') is True or d.get('verification_passed') is True
base=json.loads((g/'main-verification.json').read_text());assert base['verification_passed'] and base['module_count']==196
assert all(sha(r/f)==h for f,h in base['sources'].items())
old={str(f.relative_to(p)):sha(f) for f in sorted((p/'Poincare4D').glob('*.lean'))};assert len(old)==196
rows=[('research/finite_tower_boundary/'+n+'.lean',n) for n in ['CompatibleAdjunctionTransfer','FiniteTowerBoundary']]
rows += [('research/infinite_actual_tower/'+n+'.lean',n) for n in ['InfiniteLinearTower','InfiniteLinearAtlas','InfiniteLinearHomotopy','InfiniteLinearFinalTopology']]
rows += [('research/finite_branch_attachment/FiniteMarkedAttachment.lean','FiniteMarkedAttachment')]
rows += [('research/two_kink_ports/'+n+'.lean',n) for n in ['TwoKinkPorts','TwoKinkQuotient']]
rows += [('research/infinite_tower_boundary/'+n+'.lean',n) for n in ['InfiniteTowerBoundary','InfiniteTowerInterior']]
assert len(rows)==11
expected={}
for f in reviews:
 d=json.loads((r/f).read_text())
 if 'source' in d and 'sha256' in d: expected[d['source']]=d['sha256']
 for key in ['sources','source_hashes']:
  if isinstance(d.get(key),dict): expected.update(d[key])
# The joint independent review may use its explicit frozen-source field.
d=json.loads((r/reviews[-1]).read_text())
for key in ['frozen_sources','frozen_source_hashes']:
 if isinstance(d.get(key),dict): expected.update(d[key])
for f,n in rows:
 assert f in expected,(f,'missing independent source digest')
 assert sha(r/f)==expected[f]
 assert not (p/'Poincare4D'/(n+'.lean')).exists()
rewrite={Path(f).stem:'Poincare4D.'+n for f,n in rows}
def body(s): return ''.join(l for l in s.splitlines(keepends=True) if not l.startswith('import '))
records=[]
for f,n in rows:
 a=r/f;b=p/'Poincare4D'/(n+'.lean');s=a.read_text()
 t=re.sub(r'^import (\S+)$',lambda m:'import '+rewrite.get(m.group(1),m.group(1)),s,flags=re.M)
 assert body(s)==body(t)
 b.write_text(t)
 records.append({'research_source':f,'research_sha256':sha(a),'canonical_source':str(b.relative_to(r)),'canonical_sha256':sha(b),'proof_body_byte_identical':True})
agg=p/'Poincare4D.lean';agg.write_text(agg.read_text()+''.join('import Poincare4D.'+n+'\n' for f,n in rows))
queryfiles=['research/finite_tower_boundary_peer_review/evidence/AxiomAudit.lean','research/infinite_actual_tower/evidence/AxiomAudit.lean','research/finite_branch_two_kink_peer_review/AxiomAudit.lean','research/infinite_tower_boundary/evidence/AxiomAudit.lean']
audit=g/'AxiomAudit.lean';s=audit.read_text();queries=re.findall(r'^#print axioms (\S+)$',s,re.M);new=[]
for f in queryfiles: new.extend(re.findall(r'^#print axioms (\S+)$',(r/f).read_text(),re.M))
assert len(queries)==3627 and len(new)==162,(len(queries),len(new))
assert len(set(queries+new))==3789
audit.write_text(s+'\n'+''.join('#print axioms '+n+'\n' for n in new))
assert all(sha(p/f)==h for f,h in old.items())
record={'scope':'Actual infinite linear plumbing quotient with boundary/interior atlases and compact-source nullity, generic finite multi-attachment, and genuine two-kink four-port quotient; no general framed Casson handle or final homeomorphism theorem','local_module_count_before':196,'local_module_count_after':207,'vendor_reference_module_count':41,'new_public_queries':162,'total_public_queries_requested':3789,'previous_196_proof_sources_unchanged':True,'previous_source_sha256':old,'new_source_mapping':records,'all_new_proof_bodies_byte_identical':True,'review_evidence':reviews,'full_original_theorem_proved':False,'submitted':False}
(g/'infinite-branch-two-kink-integration.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:v for k,v in record.items() if k not in ['previous_source_sha256','new_source_mapping']},indent=2))
