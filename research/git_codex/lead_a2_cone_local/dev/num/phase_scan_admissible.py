# Corrected exploratory scan: transition width 2*epsilon; original width=epsilon scan retained.
# Float evidence only, transcribed reviewer formulas. No Lean proof claimed.
from pathlib import Path
import math,json,random
ref=Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/dev/num/r2.py')
exec(ref.read_text().split('def det(M):')[0])
def inv(neg,j,y):
 b,n,alpha,v=y
 sig=(n-b) if j else (b-n)
 ss=b+n-2*r
 D=(-2*ss+math.sqrt(ss*ss+3*sig*sig))/3
 W=max(D,0)
 for _ in range(80):
  beta=(-alpha+eps(neg)*pc(neg)+eps(neg)*(1-sw(W,sig))*v+(2*pi if neg else 0)) if j else alpha-eps(neg)*sw(W,sig)*v
  if neg:
   zr=beta+sig-sg(W,beta-sig); u=beta-sig-zr/2
  else: zr=2*beta-pi;u=-sig
  Wn=math.sqrt(D*D+lam(math.hypot(zr,v))**2)
  if abs(Wn-W)<1e-18:break
  W=Wn
 tau=(u-Lp(neg))/(2*(Rp(neg)-Lp(neg)))
 return tau,D,zr,v
random.seed(1611)
rows=[]
for neg in [False,True]:
 for j in [False,True]:
  for eta in [1/128,1/1024,1e-5]:
   E=eta/16
   DELTA=.03;C=E/4;WD=2*E
   worst=-1e100;largest_shift=-1e100;where=None
   for ii in range(12000):
    frac=random.random() if ii%3 else (1-10**(-random.uniform(1,10)))
    X=eta*frac;D=E*random.random();a=random.uniform(-pi,pi)
    rad=DELTA+E*random.random() if ii%2 else DELTA*random.random()
    zr=rad*math.cos(a);zi=rad*math.sin(a)
    tau=jTau(j)+jSide(j)*X
    y=F(neg,j,eta,tau,-D,zr,zi)
    ti,di,ur,vi=inv(neg,j,y)
    recovered=jSide(j)*(ti-jTau(j))
    ratio=(recovered-X)/(eta-X)
    if ratio>worst:worst=ratio;where=[tau,-D,zr,zi,recovered]
    largest_shift=max(largest_shift,recovered-eta)
   rows.append(dict(negative=neg,j=j,eta=eta,epsilon=E,max_relative_shift=worst,max_recovered_minus_eta=largest_shift,point=where))
Path('dev/num/phase_scan_admissible.json').write_text(json.dumps(rows,indent=2)+'\n')
print('samples',len(rows)*12000,'max relative shift',max(x['max_relative_shift'] for x in rows),'max phase overshoot',max(x['max_recovered_minus_eta'] for x in rows))
