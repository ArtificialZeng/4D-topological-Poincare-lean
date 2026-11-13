# Decimal/log evidence only. No numerical result is imported into Lean.
from decimal import Decimal as D, localcontext
from pathlib import Path
import json, math, runpy
m=runpy.run_path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/dev/num/r2.py')
st=m['st']
def ds(x):
 if not 0<x<1:return 0.
 s=st(x);return s*(1-s)*(1/x**2+1/(1-x)**2)
def logst(x):
 if x<=0:return D('-Infinity')
 if x>=1:return D(0)
 la=-1/x;lb=-1/(1-x);mx=max(la,lb)
 return la-mx-(1+(-abs(la-lb)).exp()).ln()
def logds(x):return logst(x)+logst(1-x)+(1/x**2+1/(1-x)**2).ln()
rows=[]
with localcontext() as ctx:
 ctx.prec=90
 for Bint in (2,4,8):
  B=D(Bint)
  for neg in (False,True):
   a=D(str(2*math.pi+.5)) if neg else D('.5')
   C=1+(a+2)*B;p=1/(2*C**2);Ke=5+16*B;Kc=3+4*B+(a+6)*B
   eps=p/(128*Ke);cs=min(1/D(1024),1/(16*(1+(a+2)*B)));c=min(cs,p/(128*Kc));eta=1/D(1024)
   maxlog=D('-Infinity');maxrel=D('-Infinity');nactive=0
   for f in (D('.1'),D('.25'),D('.5'),D(1)):
    ell=c*f;top=((1+ell**2).sqrt()-1)/2
    for i in range(1,20):
     u=D('.5')+top*D(i)/20;d0=(4*u*u-ell*ell).sqrt()
     for k in range(1,21):
      d=d0+(1-d0)*D(k)/20;W=(d*d+ell*ell).sqrt();y=2*u/W;t=d/W
      if not 0<y<1:continue
      kk=1+(a-D('1.5'))*y/2
      logE=(y*kk).ln()+logds(y)+logst(2*u-1)+(ell**2/(W*(W+d))).ln()
      te=t+(logst(2*u-1)+(ell**2/(W*(W+d))).ln()).exp()
      sy=logst(y).exp();dy=logds(y).exp();slope=D('1.5')+(a-D('1.5'))*sy+2*kk*dy
      maxlog=max(maxlog,logE);maxrel=max(maxrel,logE-(te*slope).ln());nactive+=1
   # Full-strip float grid: the derived mismatch vanishes away from the tiny overlap.
   # The overlap itself is separately resolved above with 90 decimal digits.
   nstrip=0;min_margin=1e100
   for ui in range(-100,101):
    u=ui/100;phi=st(2-2*abs(u))
    for di in range(21):
     d=di/20;ell=float(c);W=math.hypot(d,ell);y=2*u/W;t=d/W;te=1-phi*(1-t)
     kk=1+(float(a)-1.5)*y/2;E=0. if not(.5<u and 0<y<1) else abs(y*kk*ds(y)*(te-t))
     slope=1.5+(float(a)-1.5)*st(y)+2*kk*ds(y)
     min_margin=min(min_margin,te*slope-E);nstrip+=1
   Aloc=eps*(1+c)+c+2*B*c
   error=2*Aloc+eps+B*(3+c)*(4*eps+c)+B*c*(a+2)
   rows.append(dict(negative=neg,B=Bint,eta=str(eta),c=str(c),p=str(p),epsilon=str(eps),active_points=nactive,strip_points=nstrip,
    max_log10_mismatch=str(maxlog/D(10).ln()),max_log10_mismatch_over_effective_slope=str(maxrel/D(10).ln()),
    float_min_effective_slope_minus_mismatch=min_margin,analytic_mismatch_bound=str(c*(a+2)*B),
    analytic_mismatch_le_1over16=c*(a+2)*B<=1/D(16),full_error_over_p=str(error/p),full_error_le_pover64=error<=p/64))
result=dict(evidence='NUMERIC_ONLY_90_DECIMAL_DIGITS',uniform_j='same signed-X scalar formula for both junctions',max_sampled_stD=max(ds(i/10000) for i in range(10001)),rows=rows)
Path('dev/num/pcj_transfer3_check.json').write_text(json.dumps(result,indent=2)+'\n')
for r in rows:print({k:r[k] for k in ('negative','B','c','active_points','strip_points','analytic_mismatch_le_1over16','full_error_le_pover64','max_log10_mismatch_over_effective_slope')})
