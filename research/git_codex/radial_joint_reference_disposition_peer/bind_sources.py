from pathlib import Path
import json,hashlib,urllib.request,concurrent.futures
W=Path(__file__).resolve().parent; C=W.parent.parent.parent
J=C/'research/git_codex/radial_family_joint_bank';D=J/'diagnostic_01';L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
write=lambda n,v:(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
rejects=json.loads((D/'strict-rejections.json').read_text());pairs=json.loads((D/'fresh-source-object-pairs.json').read_text());old=json.loads((J/'affected-source-bindings.json').read_text())
manifest=L/'stable435/formal/lake-manifest.json';mathentry=next(x for x in json.loads(manifest.read_text())['packages'] if x['name']=='mathlib');rev=mathentry['rev']
(W/'upstream').mkdir(exist_ok=True)
def check(m):
 row=pairs[m];relative=m.replace('.','/')+'.lean';url='https://raw.githubusercontent.com/leanprover-community/mathlib4/'+rev+'/'+relative
 try:
  raw=urllib.request.urlopen(url,timeout=45).read();h=hashlib.sha256(raw).hexdigest();assert h==row['source_sha256']==old[m]['source_sha256']==sha(row['original_source'])==sha(row['source'])
  q=W/'upstream'/relative;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(raw)
  return m,dict(row,upstream_url=url,upstream_sha256=h,upstream_local_snapshot=str(q),original_old_selected_source_sha256=old[m]['source_sha256'],same_upstream_original_snapshot_old_selected_source=True)
 except Exception as e:return m,{'error':str(e),'upstream_url':url}
mods=list(dict.fromkeys(x['module'] for x in rejects))
with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex: result=dict(ex.map(check,mods))
write('six-reference-source-bindings.json',result)
write('mathlib-version-binding.json',{'manifest':str(manifest),'sha256':sha(manifest),'entry':mathentry,'toolchain':(L/'stable435/formal/.lake/packages/mathlib/lean-toolchain').read_text(),'toolchain_sha256':sha(L/'stable435/formal/.lake/packages/mathlib/lean-toolchain')})
compilerroot=L/'toolchains/lean-4.35.0-darwin_aarch64/src/lean'
files=['Lean/Compiler/Old.lean','Lean/Compiler/LCNF/ToDecl.lean','Lean/Elab/PreDefinition/Basic.lean','Lean/Elab/PreDefinition/Main.lean','Lean/Elab/PreDefinition/Structural/Main.lean','Lean/Elab/PreDefinition/WF/Main.lean','Lean/Elab/PreDefinition/PartialFixpoint/Main.lean','Lean/Declaration.lean','Lean/Util/CollectAxioms.lean']
records={str(compilerroot/f):sha(compilerroot/f) for f in files}
K=C/'research/git_codex/reference_native_flags_review'
for n in ['PRIMARY_KERNEL_SOURCES.json','FINAL_REVIEW_FREEZE.json','verification.json','REPORT.md','primary-kernel/type_checker.cpp','primary-kernel/environment.cpp','primary-kernel/declaration.cpp','KernelBoundary.lean','kernel-boundary.log']:
 records[str(K/n)]=sha(K/n)
R=C/'research/git_codex/reference_generated_recursion_disposition'
for n in ['DISPOSITION.json','FINAL_DISPOSITION.json','REPORT.md']:records[str(R/n)]=sha(R/n)
write('kernel-compiler-prior-disposition-bindings.json',records)
print(json.dumps({m:{'verified': 'error' not in r,'sha':r.get('upstream_sha256'),'error':r.get('error')} for m,r in result.items()},indent=2))
