"""Integrate the independently checked actual two-double-point disk core."""
from pathlib import Path
import hashlib,json,re
r=Path(__file__).resolve().parents[2];p=r/'stable435/formal';g=r/'research/build435stable'
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
base=json.loads((g/'main-verification.json').read_text());assert base['verification_passed'] and base['module_count']==207
assert all(sha(r/f)==h for f,h in base['sources'].items())
peerfile='research/two_kink_core_peer_review/verification.json';peer=json.loads((r/peerfile).read_text());assert peer['pass']
names=['TwoKinkCore','TwoKinkCoreFibers'];sources=[r/'research/two_kink_core'/(n+'.lean') for n in names]
expected=peer['sources'];assert all(sha(f)==expected[str(f.relative_to(r))] for f in sources)
old={str(f.relative_to(p)):sha(f) for f in (p/'Poincare4D').glob('*.lean')};assert len(old)==207
assert all(not (p/'Poincare4D'/f.name).exists() for f in sources)
audit=g/'AxiomAudit.lean';s=audit.read_text();before=re.findall(r'^#print axioms (\S+)$',s,re.M)
new=re.findall(r'^#print axioms (\S+)$',(r/'research/two_kink_core_peer_review/AxiomAudit.lean').read_text(),re.M)
assert len(before)==3789 and len(new)==40 and len(set(before+new))==3829
rewrite={Path(f).stem:'Poincare4D.'+Path(f).stem for f in old};rewrite.update({n:'Poincare4D.'+n for n in names})
def body(s): return ''.join(l for l in s.splitlines(keepends=True) if not l.startswith('import '))
records=[]
for f in sources:
 target=p/'Poincare4D'/f.name;a=f.read_text();b=re.sub(r'^import (\S+)$',lambda m:'import '+rewrite.get(m.group(1),m.group(1)),a,flags=re.M);assert body(a)==body(b)
 target.write_text(b);records.append({'research_source':str(f.relative_to(r)),'research_sha256':sha(f),'canonical_source':str(target.relative_to(r)),'canonical_sha256':sha(target),'proof_body_byte_identical':True})
agg=p/'Poincare4D.lean';agg.write_text(agg.read_text()+''.join('import Poincare4D.'+n+'\n' for n in names))
audit.write_text(s+'\n'+''.join('#print axioms '+n+'\n' for n in new))
assert all(sha(p/f)==h for f,h in old.items())
record={'scope':'Actual two-kink core disk with exactly two distinct prescribed double fibers and exact outer marking; no deformation retraction, rank-two fundamental group, framing or final theorem claimed','local_module_count_before':207,'local_module_count_after':209,'vendor_module_count':41,'new_public_queries':40,'total_public_queries_requested':3829,'previous_207_proof_sources_unchanged':True,'previous_source_sha256':old,'new_source_mapping':records,'independent_review':peerfile,'full_original_theorem_proved':False,'submitted':False}
(g/'two-kink-core-integration.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:v for k,v in record.items() if k not in ['previous_source_sha256','new_source_mapping']},indent=2))
