#!/usr/bin/env python3
"""Read-only source inventory; never follows cache symlinks or changes prior work."""
import os,json,hashlib,re,collections,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
out=root/'coord/audit';out.mkdir(parents=True,exist_ok=True)
skip_roots={'sources','toolchains','exports','tmp','differential-geometry','stable435/differential-geometry','research/mathlib_upstream','research/frenzymath_audit/PoincareConjecture'}
skip_names={'.git','.lake','__pycache__','node_modules','objects','reference-objects','native-cache','cache'}
exts={'.lean','.md','.py','.sh','.toml','.json','.txt','.pdf','.yml','.yaml','.patch','.diff'}
secret=re.compile(rb'(?:-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|sk-(?:proj-|ant-)?[A-Za-z0-9_-]{40,})')
selected=[];excluded=[];suspects=[];stats=collections.Counter();lean=[]
for base,dirs,files in os.walk(root,followlinks=False):
 dirs[:]=sorted(d for d in dirs if d not in skip_names and not Path(base,d).is_symlink() and str(Path(base,d).relative_to(root)) not in skip_roots)
 for n in sorted(files):
  p=Path(base,n);rel=str(p.relative_to(root))
  if rel.startswith('coord/audit/') or p.is_symlink() or p.suffix not in exts:continue
  size=p.stat().st_size
  if p.suffix=='.json' and size>262144:
   excluded.append({'path':rel,'bytes':size,'sha256':hashlib.file_digest(p.open('rb'),'sha256').hexdigest() if hasattr(hashlib,'file_digest') else hashlib.sha256(p.read_bytes()).hexdigest(),'reason':'large historical evidence retained locally; digest indexed'});continue
  data=p.read_bytes()
  if secret.search(data):suspects.append(rel);continue
  selected.append({'path':rel,'bytes':size,'sha256':hashlib.sha256(data).hexdigest()});stats[p.suffix]+=1
  if p.suffix=='.lean':lean.append({'path':rel,'lines':data.count(b'\n'),'draft_tokens':len(re.findall(rb'\b(?:sorry|admit|sorryAx|axiom)\b',data))})
report={'selection_policy':'Own source/docs/scripts and small evidence; original directories untouched. Not a claim all selected research is accepted mathematics. Large evidence retained with SHA256; build caches/local transcripts not committed.','selected_count':len(selected),'selected_bytes':sum(x['bytes'] for x in selected),'by_extension':dict(stats),'secret_suspect_paths':suspects,'explicit_readonly_or_external_roots':sorted(skip_roots),'excluded_large_evidence_count':len(excluded),'sources':selected}
(out/'baseline-files.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
(out/'large-evidence-index.json').write_text(json.dumps(excluded,indent=2)+'\n')
(out/'lean-inventory.json').write_text(json.dumps(lean,indent=2)+'\n')
(out/'stage-paths.nul').write_bytes(b'\0'.join(x['path'].encode() for x in selected)+b'\0')
print(json.dumps({k:v for k,v in report.items() if k!='sources'},ensure_ascii=False))
