#!/usr/bin/env python3
"""Read-only: resolve a family's LEAN_PATH per module (same rule as setup_r2.modules) and compare with R2 selections."""
import json,os,sys,hashlib
from pathlib import Path
R2=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2')
DIG={}
def sha(p):
    p=str(Path(p).resolve())
    if p not in DIG:
        h=hashlib.sha256()
        with open(p,'rb') as f:
            for b in iter(lambda:f.read(1<<20),b''):h.update(b)
        DIG[p]=h.hexdigest()
    return DIG[p]
def tree(p):
    out={}
    for e in os.scandir(p):
        if e.is_dir():
            for r,f in tree(e.path).items(): out[e.name+'/'+r]=f
        elif e.name.endswith('.olean'): out[e.name]=str(Path(e.path).resolve())
    return out
def modules(lean_path):
    pkgs={};out={}
    for d in lean_path.split(':'):
        if not os.path.isdir(d): continue
        for e in os.scandir(d):
            if e.is_dir(): pkg=e.name
            elif e.name.endswith('.olean'): pkg=e.name[:-6]
            else: continue
            if pkg in pkgs: continue
            pkgs[pkg]=d
            if e.is_dir():
                for r,f in tree(e.path).items(): out[pkg+'.'+r[:-6].replace('/','.')]=f
            else: out[pkg]=str(Path(e.path).resolve())
    return out
if __name__=='__main__':
    env=json.load(open(sys.argv[1]))
    sel=json.load(open(R2/'environment/module_selections.json'))
    mm=modules(env['LEAN_PATH'])
    new=[m for m in mm if m not in sel]
    diff=[m for m in mm if m in sel and Path(mm[m]).resolve()!=Path(sel[m]['path']).resolve() and sha(mm[m])!=sha(sel[m]['path'])]
    print('family modules',len(mm),'new',len(new),'differing-bytes vs R2',len(diff))
    print('new:',sorted(new)[:60]); print('diff:',sorted(diff)[:60])
    json.dump({'new':sorted(new),'diff':sorted(diff),'paths':{m:mm[m] for m in new+diff}},open(sys.argv[2],'w'),indent=1)
