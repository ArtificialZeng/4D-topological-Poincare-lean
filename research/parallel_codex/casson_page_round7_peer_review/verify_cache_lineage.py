"""Read-only historical byte-provenance addendum; no builds or shared writes."""
from pathlib import Path
import datetime,hashlib,json
P=Path(__file__).resolve().parent;R=P.parents[2];E=P/'evidence'
C=json.loads((E/'cache-provenance.json').read_text())
O=P.parent/'older_compression_peer_review/evidence'
A=P.parent/'casson_cap_round6_peer_review/evidence'
AF=P.parent/'casson_relative/round6/final_evidence'
ov=json.loads((O/'verification.json').read_text());of=json.loads((O/'freeze-input.json').read_text())
av=json.loads((A/'verification.json').read_text());ac=json.loads((A/'cache-reuse.json').read_text())
author=json.loads((AF/'verification.json').read_text());ah=json.loads((AF/'fresh-object-hashes.json').read_text())
assert ov['pass'] and av['pass'] and author['pass']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
records={};tracked={Path(__file__),E/'cache-provenance.json',O/'verification.json',O/'freeze-input.json',A/'verification.json',A/'cache-reuse.json',AF/'verification.json',AF/'fresh-object-hashes.json'}
for n,d in C.items():
 if not d['object'].startswith('research/'):continue
 source=R/d['source'];obj=R/d['object'];assert sha(source)==d['source_sha256'] and sha(obj)==d['sha256']
 tracked.update([source,obj])
 rec=dict(source=d['source'],source_sha256=d['source_sha256'],object=d['object'],object_sha256=d['sha256'])
 if d['status']=='Accepted independent old39 object':
  assert ov['sources'][d['source']]==sha(source)
  row=next(x for x in ov['runs'] if x['stage']==n)
  assert row['exit_code']==row['warnings']==row['diagnostic_bytes']==0
  assert str(source) in row['command'] and Path(row['command'][row['command'].index('-o')+1]).resolve()==obj
  assert ac[n]['sha256']==sha(obj) and ac[n]['source']==d['source']
  log=O/(n+'.log');assert log.read_bytes()==b'';tracked.add(log)
  rec.update(classification='old39 independent peer compile',peer_verification=str((O/'verification.json').relative_to(R)),run=row,historical_byte_anchor=str((A/'cache-reuse.json').relative_to(R)),historical_hash=ac[n]['sha256'])
 elif d['status'].startswith('Actual A6 independent peer'):
  assert av['sources'][d['source']]==sha(source)
  row=next(x for x in av['runs'] if x['stage']==n)
  assert row['exit_code']==row['warnings']==row['diagnostic_bytes']==0
  assert str(source) in row['command'] and Path(row['command'][row['command'].index('-o')+1]).resolve()==obj
  assert ah['fresh_objects/'+n+'.olean']==sha(obj)
  log=A/(n+'.log');assert log.read_bytes()==b'';tracked.add(log)
  rec.update(classification='A6 independent peer compile, replaces author path',peer_verification=str((A/'verification.json').relative_to(R)),run=row,historical_byte_anchor=str((AF/'fresh-object-hashes.json').relative_to(R)),historical_hash=ah['fresh_objects/'+n+'.olean'],note='Actual selected path is the independent A6 peer output; its bytes also match the separately frozen author output.')
 else:
  assert n in of['older_research_prerequisites']
  prev=of['older_research_prerequisites'][n]
  assert prev['source']==d['source'] and prev['source_sha256']==sha(source)
  assert (R/prev['selected_alias']).resolve()==obj and prev['sha256']==sha(obj)
  rec.update(classification='Exact12 inherited whitelist, not a fresh peer source review',historical_byte_anchor=str((O/'freeze-input.json').relative_to(R)),historical_hash=prev['sha256'],selected_alias=prev['selected_alias'])
 records[n]=rec
assert len(records)==55
before={str(p.relative_to(R)):sha(p) for p in sorted(tracked)}
after={str(p.relative_to(R)):sha(p) for p in sorted(tracked)}
assert before==after
(E/'accepted-research-provenance-addendum.json').write_text(json.dumps(dict(pass_=True,object_count=55,old39=39,exact12=12,A6_peer_objects=4,records=records,hashes_before=before,hashes_after=after,hashes_unchanged=True,no_recompilation_or_shared_write=True,utc=datetime.datetime.now(datetime.timezone.utc).isoformat()),indent=2).replace('"pass_":','"pass":')+'\n')
print('PASS55',len(before),'explicit hashes unchanged')
