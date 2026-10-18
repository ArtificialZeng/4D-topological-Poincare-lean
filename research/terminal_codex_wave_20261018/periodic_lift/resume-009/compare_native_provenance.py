"""Compare actual configured native/prior selections with frozen author provenance.
This is additional evidence only; independent source/header/cache preservation
and ROOT_ACCEPTED prerequisite selection are established by verify.py.
"""
from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parent;R=H.parents[3];A=H.parent.parent/'casson_whitehead_geometry/resume-006'
load=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cache=load(H/'cache-reuse.json');ac=load(A/'evidence/final/actual-cache-hashes.json');ah=load(A/'evidence/final/hashes-before.json');dp=load(A/'evidence/final/direct-prerequisites.json')
rows={}
for n,c in cache.items():
 a=ac[n];p=R/c['source'];physical=Path(c['resolved_path'])
 assert c['source_sha256']==sha(p)
 assert c['sha256']==a['sha256']==sha(physical)
 assert c['header_sha256']==a['binary_header_prefix_sha256']
 source_records=[]
 if str(p) in ah:
  assert ah[str(p)]==c['source_sha256'];source_records.append('author final scoped before hash')
 if n in dp:
  assert dp[n]['source']['sha256']==c['source_sha256'];source_records.append('author final direct-prerequisite source hash')
 if c['provenance'].startswith('Additional'):
  assert not p.is_relative_to(R/'research') and not physical.is_relative_to(R/'research')
  assert Path(a['resolved'])==physical
 rows[n]=dict(source=c['source'],source_sha256=c['source_sha256'],independent_selected_object=c['selected_path'],sha256=c['sha256'],frozen_author_object_sha256=a['sha256'],object_equal_frozen_author=True,author_source_freeze_records=source_records,additional_native=c['provenance'].startswith('Additional'),source_and_selected_object_preserved_by_independent_gate=True)
extra={n:rec for n,rec in rows.items() if rec['additional_native']}
assert len(extra)==10
out=dict(all_reused_object_count=len(rows),all_reused_objects_equal_frozen_author=True,additional_native_count=len(extra),additional_native_sources_matching_author_record=sum(bool(rec['author_source_freeze_records']) for rec in extra.values()),additional_native=extra,scope='No author target object was selected; research prerequisites use ROOT_ACCEPTED independent peers. Native caches are reused read-only, not rebuilt. Current full source/object/companion hashes are independently preserved in hashes-before/after.')
(H/'native-author-provenance-comparison.json').write_text(json.dumps(out,indent=2)+'\n')
print('All',len(rows),'reused objects match frozen author object hashes; additional native source records matched',out['additional_native_sources_matching_author_record'],'of10')
