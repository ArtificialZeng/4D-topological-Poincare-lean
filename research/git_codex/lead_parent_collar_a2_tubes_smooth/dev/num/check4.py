"""Deterministic numerical diagnosis of the two weight identities (not a Lean certificate)."""
import math,json
from pathlib import Path

def st(x):
 if x<=0:return 0.0
 if x>=1:return 1.0
 a=-1/x;b=-1/(1-x)
 return 1/(1+math.exp(b-a)) if abs(b-a)<700 else (0.0 if b-a>0 else 1.0)

def cut(e,x):return st(2-2*abs(x)/e)
def blend(d,x):return 1-st(2*x/d)
rows=[];errA=errB=0.0;countA=countB=0
for eta in [1/128,1/256,1/1024]:
 for sign in [False,True]:
  for j in [False,True]:
   for epsfrac in [1/1024,1/64,1/16]:
    for kappafrac in [1/1024,1/64,0.99/16]:
     eps=eta*epsfrac;kappa=eta*kappafrac
     assert eps+kappa<eta/8+1e-20
     for Dfrac in [0.01,0.5,0.99]:
      D=eps*Dfrac
      for lamfrac in [0.0,0.1,0.99]:
       ell=kappa*lamfrac;d=math.hypot(D,ell)
       loc=0.24;out=0.27
       for side in [-1.25,-1,-.75,-.1,0]:
        x=eta*side;w=blend(d,x);loc2=loc-cut(eta,x)*(d-D)
        polar=loc2+w*(out-loc2)
        errA=max(errA,abs(polar-out));countA+=1
       for side in [.75,.9,1,1.1,1.25]:
        x=eta*side;w=blend(d,x);loc2=loc-cut(eta,x)*(d-D)
        polar=loc2+w*(out-loc2)
        actual=polar if x<eta else loc
        errB=max(errB,abs(actual-loc2));countB+=1
rows=[{'eta':e,'cut_at_half':cut(e,e/2),'cut_at_three_quarters':cut(e,3*e/4),'cut_at_edge':cut(e,e)} for e in [1/128,1/256,1/1024]]
result={'diagnostic_only':True,'A_samples':countA,'B_samples':countB,'A_max_error':errA,'B_max_error':errB,'cutoff_checks':rows,'scope':'radial blend algebra and actual branch selection near signed edge; not quotient membership or injectivity'}
assert errA<1e-14 and errB<1e-14
Path(__file__).with_name('check4.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
