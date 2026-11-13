"""Diagnostic local inverse of cone values; not a certificate for chosenTube."""
import math,cmath,json
from pathlib import Path
import model4 as m
eta=1/128;epsilon=eta/16
m.DELTA=.03;m.C=eta/16;m.WD=8*m.C

def local_inverse(neg,j,y):
 b,n,alpha,v=y;theta=v-m.eps(neg)*alpha+m.pc(neg)
 if j:
  rho1,rho2=n,b;a1=m.eps(neg)*theta+(2*m.pi if neg else 0);a2=m.eps(neg)*alpha+(2*m.pi if neg else 0)
 else:rho1,rho2=b,n;a1,a2=alpha,theta
 center=m.pi if neg else m.pi/2
 a1=m.argAt(center,cmath.exp(1j*a1));a2=m.argAt(center,cmath.exp(1j*a2))
 sigma=rho1-rho2;s=rho1+rho2-2*m.r
 D=(-2*s+math.sqrt(s*s+3*sigma*sigma))/3
 vi=a2+m.eps(neg)*a1-m.pc(neg);zr=0
 for _ in range(50):
  dt=math.hypot(D,m.lam(math.hypot(zr,vi)))
  beta=a1-m.eps(neg)*m.sw(dt,sigma)*vi
  zr_new=beta+sigma-m.sg(dt,beta-sigma) if neg else 2*beta-m.pi
  if abs(zr_new-zr)<1e-15:zr=zr_new;break
  zr=zr_new
 dt=math.hypot(D,m.lam(math.hypot(zr,vi)));beta=a1-m.eps(neg)*m.sw(dt,sigma)*vi
 u=beta-sigma-zr/2 if neg else -sigma
 tau=(u-m.Lp(neg))/(2*(m.Rp(neg)-m.Lp(neg)))
 return tau,D,zr,vi
rows=[]
for neg in [False,True]:
 for j in [False,True]:
  count=0;maxex=-1;witness=None;potential=[]
  for rad in [0,.015,.03,.03+epsilon/8,.03+epsilon/2,.03+epsilon*.999]:
   for ia in range(16):
    zr=rad*math.cos(ia*m.pi/8);zi=rad*math.sin(ia*m.pi/8)
    for D in [0,epsilon/10000,epsilon/8,epsilon*.999]:
     if D==0 and rad<=m.DELTA:continue
     for f in [0,.01,.1,.25,.5,.6,.75,.9,.99,.99999,1]:
      tau=m.jTau(j)+m.jSide(j)*f*eta;y=m.F(neg,j,eta,tau,-D,zr,zi)
      if y[0]>m.pR+1e-12:continue
      out=local_inverse(neg,j,y);x=m.jSide(j)*(out[0]-m.jTau(j));ex=x-eta
      count+=1
      if ex>maxex:maxex=ex;witness=[tau,D,zr,zi,list(out)]
      if ex>1e-10 and math.hypot(out[2],out[3])<m.DELTA+epsilon and 0<=out[1]<epsilon:
       potential.append(witness)
  rows.append({'negative':neg,'junction':j,'samples':count,'max_order_excess':maxex,'max_witness':witness,'potential_candidates':potential[:3],'pass':not potential})
res={'status':'diagnostic only; profile/preparation certificate not identified','eta':eta,'epsilon':epsilon,'rows':rows,'pass':all(x['pass'] for x in rows)}
Path(__file__).with_name('check_readout7_results.json').write_text(json.dumps(res,indent=2)+'\n')
print('local inverse ordering diagnostic: samples',sum(x['samples'] for x in rows),'max excess',max(x['max_order_excess'] for x in rows),'PASS',res['pass'])
