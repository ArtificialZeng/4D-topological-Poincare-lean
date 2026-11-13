# Float evidence for cutoff/active-cone overlap, not a proof.
import math,json,runpy
from pathlib import Path
m=runpy.run_path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/dev/num/r2.py')
st=m['st']
def ds(y):
 if y<=0 or y>=1:return 0.
 s=st(y);return s*(1-s)*(1/y**2+1/(1-y)**2)
def logst(x):
 if x<=0:return -math.inf
 if x>=1:return 0.
 la=-1/x;lb=-1/(1-x);mx=max(la,lb)
 return la-mx-math.log1p(math.exp(-abs(la-lb)))
def logds(y):
 if y<=0 or y>=1:return -math.inf
 return logst(y)+logst(1-y)+math.log(1/y**2+1/(1-y)**2)
eta=1/1024
out=[]
# Core and outside sides give mismatch exactly zero. Sample the entire cutoff strip
# with extra points in the shrinking active-cone overlap near u=1/2,D/eta=1.
for ratio in (1/1024,1/128,1/8):
 for neg,a in ((False,.5),(True,2*math.pi+.5)):
  worst=0.; arg=None; max_relative=0.; min_margin=math.inf; n=0; active=0; max_logE=-math.inf; max_logRel=-math.inf
  for lf in (0.,.001,.01,.1,.25,.5,.75,1.):
   ell=ratio*lf
   for u in [i/400 for i in range(401)]+[.5+i*ratio**2/160 for i in range(321)]:
    if u>1:continue
    Wmin=2*u
    lower=math.sqrt(max(0.,Wmin**2-ell**2))
    depths=[i/80 for i in range(81)]+[lower+(1-lower)*i/80 for i in range(81)] if lower<=1 else [i/80 for i in range(81)]
    phi=st(2-2*u)
    for d in depths:
     if not 0<=d<=1:continue
     W=math.hypot(d,ell)
     if W==0:continue
     y=2*u/W;t=d/W;te=1-phi*(1-t); k=1+(a-1.5)*y/2
     E=0. if not (u>.5 and 0<y<1 and ell>0) else math.exp(max(-1000000000.,math.log(y*k)+logds(y)+logst(2*u-1)+math.log(ell**2/(W*(W+d)))))
     slope=1.5+(a-1.5)*st(y)+2*k*ds(y)
     # Requested direct coefficient*slope comparison, plus the paired-energy margin.
     margin=te*slope-E
     min_margin=min(min_margin,margin);n+=1
     if u>.5 and 0<y<1 and ell>0:
      active+=1
      logE=math.log(y*k)+logds(y)+logst(2*u-1)+math.log(ell**2/(W*(W+d)))
      if logE>max_logE:
       max_logE=logE
       arg=dict(u=u,d=d,ell=ell,y=y,t=t,te=te,phi=phi,slope=slope)
      if te*slope>0:max_logRel=max(max_logRel,logE-math.log(te*slope))
     if E>worst:worst=E;arg=dict(u=u,d=d,ell=ell,y=y,t=t,te=te,phi=phi,slope=slope)
     if te*slope>0:max_relative=max(max_relative,E/(te*slope))
  # Certified algebraic envelope to be proved separately, float evaluation here only:
  # on active overlap W>=eta, 1-t<=ell/eta, hence E<=kmax*max(st')*ratio.
  out.append(dict(ratio=ratio,negative=neg,n=n,active_overlap_points=active,max_mismatch=worst,argmax=arg,
    max_mismatch_over_effective_slope=max_relative,max_log10_mismatch=max_logE/math.log(10),
    max_log10_mismatch_over_effective_slope=max_logRel/math.log(10), log_mismatch_below_quarter=max_logE<math.log(.25),min_effective_slope_minus_mismatch=min_margin,
    paired_margin_over_p=.25-worst/2))
x=dict(evidence='FLOAT_ONLY',eta=eta,eta_lt_009=eta<.009,chosen_ratio=1/1024,criterion='Stable log E=y*k*stD*(1-phi)*(1-t); compare teff*slope-E and paired margin p*(1/4-E/2); float zero denotes underflow, not exact zero',results=out)
Path('dev/num/pcj_strip2.json').write_text(json.dumps(x,indent=2)+'\n')
for r in out:print({k:v for k,v in r.items() if k!='argmax'})
