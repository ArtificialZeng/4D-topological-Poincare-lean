"""Same exact classification as hook_orbit.py, for the source-rotated charts Phi_alpha(u,z)=Phi(u+alpha,z).
Phi_alpha(T2) = Phi(T2) as a set (T2 is rotation invariant); a slice at frame angle theta is computed for
Phi(T2) and each meridian child at Phi-source angle s has Phi_alpha-source (next frame) angle s - alpha.
Initial hatch angles: cA - alpha and cB - alpha."""
import sys
sys.path.insert(0, sys.argv[1])
from hook_orbit import *
def run(alpha_name, alpha, depthmax=12):
    out={}
    for name,start in [('hatchA',add(cA,sc(alpha,F(-1)))),('hatchB',add(cB,sc(alpha,F(-1))))]:
        level=[start]; tally={}
        for depth in range(0,depthmax+1):
            nxt=[]
            for x in level:
                c,_=classify(x)
                tally[c]=tally.get(c,0)+1
                if c.startswith('hook') or c.startswith('undecided'): continue
                for lab,s in kids(x): nxt.append(add(s,sc(alpha,F(-1))))
            level=nxt
        out[name]=tally
    print(alpha_name, out)
run('alpha=0 (actual chart)', (F(0),F(0)), 8)
run('alpha=cB', cB)
run('alpha=cB+1/4 (proposed)', add(cB,(F(1,4),F(0))))
run('alpha=cB+1/2', add(cB,(F(1,2),F(0))))
