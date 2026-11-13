#!/usr/bin/env python3
"""Read external object families; write a per-module symlink union only here."""
import hashlib,json,os
from pathlib import Path
ROOT=Path(__file__).resolve().parent
PRE=Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment')
DIGEST={}; TREES={}; TOP={}
def sha(p):
 p=str(Path(p).resolve())
 if p not in DIGEST:
  h=hashlib.sha256()
  with open(p,'rb') as f:
   for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
  DIGEST[p]=h.hexdigest()
 return DIGEST[p]
def entries(p):
 p=str(p)
 if p not in TOP:
  TOP[p]=list(os.scandir(p)) if Path(p).is_dir() else []
 return TOP[p]
def tree(p):
 p=Path(p).resolve(); key=str(p)
 if key not in TREES:
  out={}
  for e in entries(p):
   if e.is_dir():
    for rel,f in tree(Path(e.path)).items():out[e.name+'/'+rel]=f
   elif e.name.endswith('.olean'):out[e.name]=str(Path(e.path).resolve())
  TREES[key]=out
 return TREES[key]
def modules(cfg):
 pkgs={};out={}
 for d in cfg['LEAN_PATH'].split(':'):
  for e in entries(d):
   if e.is_dir():pkg=e.name
   elif e.name.endswith('.olean'):pkg=e.name[:-6]
   else:continue
   if pkg in pkgs and pkgs[pkg]!=d:continue
   pkgs[pkg]=d
   if e.is_dir():
    for rel,f in tree(Path(e.path)).items():out[pkg+'.'+rel[:-6].replace('/','.')]=f
   else:out[pkg]=str(Path(e.path).resolve())
 return out

def main():
 inv=json.loads((ROOT/'inventory_r2.json').read_text()); basefile=PRE/'environment/repaired.json';base=json.loads(basefile.read_text())
 families=[('predecessor',str(basefile),base)]
 for g in inv['gates']:
  families.append((g['gate'],g['environment'],json.loads(Path(g['environment']).read_text())))
 # Explicit cross-chain scopes are additional suppliers even without a fresh acceptance.
 extra=[Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_relative_cancellation_assembly'), Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2'), Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_joint_association')]
 for scope in extra:
  e=scope/'environment/environment.json'
  if e.is_file():families.append((scope.name,str(e),json.loads(e.read_text())))
 candidates={}; family_info={}
 for label,env,cfg in families:
  assert cfg['lean']==base['lean'],env
  mm=modules(cfg); family_info[label]={'environment':env,'sha256':sha(env),'module_count':len(mm)}
  for mod,p in mm.items():
   rows=candidates.setdefault(mod,{})
   rows.setdefault(p,[]).append(label)
  print('Read family',label,'modules',len(mm),flush=True)
 manualfile=ROOT/'environment/selection_overrides.manual.json'; manual=json.loads(manualfile.read_text()) if manualfile.exists() else {}
 # Prefer existing predecessor bytes; use a gate's worker object for a new module.
 worker_roots=[g['worker_scope']+'/objects/' for g in inv['gates']]
 chosen={};conflicts=[];duplicates=[]
 for mod,variants in sorted(candidates.items()):
  paths=list(variants)
  default=next((p for p in paths if 'predecessor' in variants[p]),None)
  if default is None:default=next((p for p in paths if any(p.startswith(w) for w in worker_roots)),paths[0])
  reason='Preserve predecessor repaired selection' if 'predecessor' in variants[default] else 'New module: accepted worker object, then first effective accepted environment'
  if mod in manual:default=manual[mod]['path'];reason=manual[mod]['reason']; assert Path(default).is_file()
  chosen[mod]={'path':default,'families':variants.get(default,[]),'reason':reason}
  if len(paths)>1:
   row={'module':mod,'selected_path':default,'selected_sha256':sha(default),'reason':reason,'variants':[{'path':p,'sha256':sha(p),'families':labels} for p,labels in variants.items()]}
   duplicates.append(row)
   if len({v['sha256'] for v in row['variants']})>1:conflicts.append(row)
 union=ROOT/'union_r2';union.mkdir(exist_ok=True)
 for mod,row in chosen.items():
  original=Path(row['path']); dest=union/Path(*mod.split('.')).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
  for suffix in ['', '.server','.private',':ir',':ir.sig',':ilean']:
   if suffix.startswith(':'):src=original.with_suffix('.'+suffix[1:]);dst=dest.with_suffix('.'+suffix[1:])
   else:src=Path(str(original)+suffix);dst=Path(str(dest)+suffix)
   if dst.is_symlink():
    if src.is_file() and dst.resolve()==src.resolve():continue
    dst.unlink()
   elif dst.exists():raise RuntimeError('Refusing overwrite '+str(dst))
   if src.is_file():dst.symlink_to(src.resolve())
 env=dict(base,scope=str(ROOT),objects=str(ROOT/'objects'),source_dir=str(ROOT/'source'),LEAN_PATH=str(ROOT/'objects')+':'+str(union),purpose='LEAD-CX-UNIFY-ENV-R2: predecessor plus post-sweep accepted suppliers',max_seconds=240,max_rss_gb=8,no_dependency_rebuild=True,predecessor=str(basefile),rebuilt_modules=[])
 env['selection_overrides']={r['module']:{'path':r['selected_path'],'sha256':r['selected_sha256'],'reason':r['reason']} for r in duplicates}
 env['family_environments']=family_info
 for n,obj in [('unified_r2.json',env),('environment.json',env),('module_selections.json',chosen),('conflicts.json',conflicts),('duplicate_modules.json',duplicates)]:
  (ROOT/'environment'/n).write_text(json.dumps(obj,indent=2)+'\n')
 lines=['# Same-named module selections','',f'{len(duplicates)} same-named modules have multiple physical candidates; {len(conflicts)} have different SHA256s. Every duplicate has an explicit selection override in unified_r2.json. Identical candidates are fully listed in environment/duplicate_modules.json.','']
 for row in duplicates:
  lines+=['## '+row['module'],'','Choice: `'+row['selected_path']+'`; SHA256 `'+row['selected_sha256']+'`. '+row['reason']+'.','', '| Candidate | SHA256 | Families |','|---|---|---|']
  for v in row['variants']:lines.append('| `'+v['path']+'` | `'+v['sha256']+'` | '+', '.join(v['families'])+' |')
  lines.append('')
 (ROOT/'CONFLICTS.md').write_text('\n'.join(lines)+'\n')
 with (ROOT/'HANDOFF.md').open('a') as f:f.write(f'\nStep 3: Materialized union_r2 and environment/unified_r2.json: {len(chosen)} modules, {len(duplicates)} multi-path names, {len(conflicts)} differing-byte conflicts. Base choices preserved initially; explicit overrides recorded. No rebuilds. Cross-chain tests next.\n')
 print('UNION',len(chosen),'modules;',len(duplicates),'multi-path names;',len(conflicts),'differing-byte conflicts')
if __name__=='__main__':main()
