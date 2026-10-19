#!/usr/bin/env python3
"""Resume private source capture with incremental indexes and split manifests."""
import importlib.util,json,pathlib,hashlib,os,sys,subprocess
OUT=pathlib.Path('/Users/zeng/Lean4D-checkpoints/20261019T174122Z')
spec=importlib.util.spec_from_file_location('capture_core', OUT/'capture_worktrees.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
original_discover=c.Checkpointer.discover
original_capture=c.Checkpointer.capture_worktree
def discover(self,wt,changed,untracked):
    candidates,nested,skips=original_discover(self,wt,changed,untracked)
    # HEAD stores unchanged tracked bytes already. Git's literal-HEAD diff
    # identifies modifications; ignored/new Lean remains fully enumerated.
    head=self.capture_heads[str(wt)]
    tracked={os.fsdecode(p) for p in c.git(wt,['ls-tree','-r','--name-only','-z',head]).split(b'\0') if p}
    candidates={p:k for p,k in candidates.items() if p not in tracked or p in changed}
    return candidates,nested,skips
def capture(self,record,ordinal,total):
    wt=str(pathlib.Path(record['worktree']).resolve())
    if wt in self.visited:return
    self.capture_heads[wt]=c.git(wt,['rev-parse','HEAD']).decode().strip()
    return original_capture(self,record,ordinal,total)
def save(self):
    self.output.mkdir(parents=True,exist_ok=True)
    meta={k:v for k,v in self.manifest.items() if k!='worktrees'}
    meta['manifest_layout']='split-worktree-details-v1'
    meta['worktrees']=[]
    directory=self.output/'worktree-manifests';directory.mkdir(exist_ok=True)
    for w in self.manifest['worktrees']:
        header={k:v for k,v in w.items() if k!='files'}
        if w.get('status')=='CAPTURED':
            token=w['snapshot_commit']
            path=directory/(token+'.json')
            if not path.exists():
                temp=path.with_suffix('.json.tmp');temp.write_text(json.dumps(w,separators=(',',':'))+'\n');os.replace(temp,path)
            header['files_manifest']='worktree-manifests/'+path.name
        else:header['files']=[]
        meta['worktrees'].append(header)
    temp=self.output/'manifest.json.tmp';temp.write_text(json.dumps(meta,indent=2)+'\n');os.replace(temp,self.output/'manifest.json')
c.Checkpointer.discover=discover
c.Checkpointer.capture_worktree=capture
c.Checkpointer.save=save

def build(output):
    p=c.Checkpointer('/Users/zeng/Lean4D-worktrees/integration',output,OUT.name)
    p.capture_heads={}
    return p

def main():
    old=json.loads((OUT/'capture/manifest.json').read_text())
    preserved=[w for w in old['worktrees'] if w.get('status')=='CAPTURED']
    assert preserved and preserved[0]['snapshot_commit']=='2345281321ce05b0cf3b3923dab283758eda3daa'
    # A real same-repository, temporary-index smoke test on an already
    # captured historical worktree must reproduce exactly the same tree.
    test=preserved[1]
    p=build(OUT/'capture-smoke-incremental')
    record={'worktree':test['path'],'branch':test.get('branch'),'HEAD':test['HEAD']}
    p.capture_worktree(record,1,1)
    actual=p.manifest['worktrees'][0]['snapshot_tree']
    assert actual==test['snapshot_tree'],(actual,test['snapshot_tree'])
    (OUT/'INCREMENTAL_CAPTURE_TEST.json').write_text(json.dumps({'test':'real temporary-index capture preserves the same complete source tree','passed':True,'expected_tree':test['snapshot_tree'],'actual_tree':actual,'author_index_modified':False},indent=2)+'\n')
    p=build(OUT/'capture-fast')
    p.manifest=old
    p.manifest['status']='IN_PROGRESS'
    p.manifest['worktrees']=preserved
    p.manifest['resumed_with']='unchanged tracked bytes retained in HEAD; all changed/untracked/ignored Lean captured; split manifests'
    p.visited={w['path'] for w in preserved}
    for w in preserved:
        for f in w.get('files',[]):
            if 'sha256' in f:p.blobs[f['sha256']]=f['git_blob']
    p.run()
    print('INCREMENTAL_CAPTURE_COMPLETE',flush=True)
if __name__=='__main__':main()
