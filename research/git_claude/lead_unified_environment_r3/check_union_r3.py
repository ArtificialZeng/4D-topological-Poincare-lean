#!/usr/bin/env python3
"""Compare union_r3 with union_r2 file by file (symlink targets)."""
import os
from pathlib import Path
R2U=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/union_r2'); R3U=Path(__file__).resolve().parent/'union_r3'
def walk(u):
    out={}
    for dp,dn,fn in os.walk(u):
        for f in fn:
            p=Path(dp)/f
            if p.is_symlink(): out[str(p.relative_to(u))]=os.path.realpath(p)
    return out
a=walk(R2U); b=walk(R3U)
only2=sorted(set(a)-set(b)); only3=sorted(set(b)-set(a)); ch=sorted(k for k in set(a)&set(b) if a[k]!=b[k])
print('r2 files',len(a),'r3 files',len(b),'only_r2',len(only2),only2[:5],'only_r3',len(only3),'changed',ch)
print('only_r3 roots',sorted({k.split('.')[0] for k in only3})[:60])
