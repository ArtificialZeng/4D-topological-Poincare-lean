# Lead gate, step 1: refresh the overlay of build products (symlinks) under $GATE_HOME/ov.
# Usage: GATE_HOME=<scratch dir> python3 gate_build_ov.py
import os,sys,subprocess
P='/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern'
GATE_HOME=os.environ.get('GATE_HOME') or sys.exit('set GATE_HOME to a scratch directory')
OV=GATE_HOME+'/ov'
D=P+'/Poincare4DModern/Accept/.direct/Poincare4DModern'
L=P+'/.lake/build/lib/lean/Poincare4DModern'
n=0; unresolved=[]; fromdirect=0; fromlake=0
def link(src,rel):
    global n
    dst=OV+'/Poincare4DModern/'+rel
    os.makedirs(os.path.dirname(dst),exist_ok=True)
    if os.path.lexists(dst): os.remove(dst)
    os.symlink(src,dst); n+=1
seen=set()
for root,dirs,files in os.walk(D):
    for f in files:
        full=os.path.join(root,f); rel=os.path.relpath(full,D)
        tgt=None
        if os.path.exists(full): tgt=os.path.realpath(full)
        elif os.path.islink(full):
            raw=os.readlink(full)
            for base in (P, os.path.dirname(full)):
                c=os.path.normpath(os.path.join(base,raw))
                if os.path.exists(c): tgt=os.path.realpath(c); break
            if tgt is None and os.path.exists(os.path.join(L,rel)): tgt=os.path.join(L,rel)
        if tgt is None: unresolved.append((rel, os.readlink(full) if os.path.islink(full) else '?')); continue
        link(tgt,rel); seen.add(rel); fromdirect+=1
for root,dirs,files in os.walk(L):
    for f in files:
        full=os.path.join(root,f); rel=os.path.relpath(full,L)
        if rel in seen: continue
        link(os.path.realpath(full),rel); fromlake+=1
print('links',n,'from_direct',fromdirect,'from_lake_only',fromlake,'unresolved',len(unresolved))
for u in unresolved[:12]: print('UNRESOLVED',u)
