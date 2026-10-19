#!/usr/bin/env python3
import importlib.util,json,pathlib,os,subprocess
spec=importlib.util.spec_from_file_location('resume', '/tmp/lean4d_capture_resume.py')
r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
c=r.c
def credential_check(data,path):
    # Exact candidate validation, without rescanning every byte in Python's
    # multi-pattern regular expressions for large evidence JSON files.
    prefixes=[b'-----BEGIN ',b'sk-',b'gho_',b'ghp_',b'ghu_',b'ghs_',b'ghr_',b'github_pat_',b'AKIA',b'ASIA',b'AIza',b'ya29.',b'xox',b'sk_live_',b'rk_live_']
    for prefix in prefixes:
        pos=data.find(prefix)
        while pos>=0:
            window=data[max(0,pos-1):pos+1024]
            for label,pattern in c.SECRET_PATTERNS:
                if pattern.search(window):raise c.CaptureBlocked(path,label)
            pos=data.find(prefix,pos+1)
c.credential_check=credential_check
def discover(self,wt,changed,untracked):
    candidates={p:'TRACKED_CHANGE' for p in changed if c.safe_relative(p) and not c.pruned(p)}
    for p in untracked:
        if c.allowed_untracked(p) and not c.pruned(p):candidates.setdefault(p,'UNTRACKED_ALLOWED')
    args=['rg','--files','--hidden','--no-ignore','--null','-g','*.lean',
        '-g','!**/.git/**','-g','!**/node_modules/**','-g','!**/toolchains/**',
        '-g','!**/.lake/packages/**','-g','!**/.lake/build/**','.']
    p=subprocess.run(args,cwd=wt,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if p.returncode not in (0,1):raise c.CaptureBlocked(wt,'rg-source-enumeration-failed')
    for raw in p.stdout.split(b'\0'):
        if not raw:continue
        name=os.fsdecode(raw)
        if name.startswith('./'):name=name[2:]
        if c.safe_relative(name) and not c.pruned(name):candidates.setdefault(name,'ALL_LEAN_INCLUDING_IGNORED')
    nested=[]
    for name in untracked:
        d=pathlib.Path(wt)/name
        if name.endswith('/') and (d/'.git').exists():
            nested.append(self.nested_metadata(d,name.rstrip('/')))
            for f in d.iterdir():
                rel=f.relative_to(wt).as_posix()
                if f.is_file() and c.allowed_nested(rel) and not c.is_lean(rel) and f.stat().st_size<=1024*1024:
                    candidates[rel]='NESTED_BUILD_CONFIG_OR_LICENSE'
    skips=[{'path':'enumeration','reason':'rg enumerates all Lean; Git HEAD retains unchanged tracked bytes; caches/Git internals pruned'}]
    for name in list(candidates):
        p=pathlib.Path(wt)/name
        if not c.is_lean(name) and name not in changed and p.is_file() and p.stat().st_size>128*1024:
            candidates.pop(name);skips.append({'path':name,'reason':'large untracked supporting evidence stays local; all Lean retained'})
    return candidates,nested,skips
r.original_discover=discover
def main():
    d=r.OUT/'capture-final'
    old=json.loads((d/'manifest.json').read_text())
    preserved=[w for w in old['worktrees'] if w.get('status')=='CAPTURED']
    for w in preserved:
        if 'files' not in w and w.get('files_manifest'):
            w['files']=json.loads((d/w['files_manifest']).read_text())['files']
    p=r.build(r.OUT/'capture-complete')
    p.manifest=old;p.manifest['status']='IN_PROGRESS';p.manifest['worktrees']=preserved
    p.manifest['resumed_with']='HEAD unchanged tracked bytes + literal-HEAD diff + all ignored/untracked Lean via rg enumeration; split manifests; no compiled object enumeration'
    p.visited={w['path'] for w in preserved}
    for w in preserved:
        for f in w.get('files',[]):
            if 'sha256' in f:p.blobs[f['sha256']]=f['git_blob']
    p.run();print('ALL_WORKTREE_CAPTURE_COMPLETE',flush=True)
if __name__=='__main__':main()
