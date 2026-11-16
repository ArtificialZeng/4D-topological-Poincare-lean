"""Diagnostic only: invert zero-profile depth-zero core extension against annular cone samples.
The annular profile uses the Lipschitz-1/4 upper envelope (not a smooth profile).
This is not a proof of the residual CoreConeInteriorCase.
"""
import math,json
import model4 as M
eta=1/128

def solve(A,b):
 a=[list(row)+[v] for row,v in zip(A,b)]
 for k in range(3):
  p=max(range(k,3),key=lambda i:abs(a[i][k]))
  if abs(a[p][k])<1e-12: raise ValueError('singular')
  a[k],a[p]=a[p],a[k];z=a[k][k];a[k]=[v/z for v in a[k]]
  for i in range(3):
   if i!=k:
    z=a[i][k];a[i]=[x-z*y for x,y in zip(a[i],a[k])]
 return [a[i][3] for i in range(3)]
def val(neg,j,x,lam):
 M.lam=lam
 y=M.F(neg,j,eta,x[0],0,x[1],x[2])
 return [y[0],y[2],y[3]]
results=[]
for neg in (False,True):
 for j in (False,True):
  ratios=[];failed=0;resmax=0
  for delta in (.001,.03,.06):
   for frac in (.01,.2,.8):
    excess=eta/16*frac;s=delta+excess;lv=excess/4
    profile=lambda r,d=delta:min(max(r-d,0)/4,eta/16)
    for theta in [2*math.pi*i/24 for i in range(24)]:
     for X in [eta*f for f in (.001,.05,.4,.9)]+[lv*f for f in (.05,.25,.49)]:
      x0=[M.jTau(j)+M.jSide(j)*X,s*math.cos(theta),s*math.sin(theta)]
      target=val(neg,j,x0,profile);x=x0[:]
      try:
       for it in range(10):
        v=val(neg,j,x,lambda r:0.0);err=[a-b for a,b in zip(v,target)]
        if max(map(abs,err))<2e-13: break
        cols=[]
        for k in range(3):
         xx=x[:];xx[k]+=1e-7;vv=val(neg,j,xx,lambda r:0.0)
         cols.append([(a-b)/1e-7 for a,b in zip(vv,v)])
        step=solve([[cols[k][i] for k in range(3)] for i in range(3)],err)
        x=[a-b for a,b in zip(x,step)]
       residual=max(abs(a-b) for a,b in zip(val(neg,j,x,lambda r:0.0),target))
       resmax=max(resmax,residual)
       if residual>1e-9: failed+=1;continue
       ratios.append((math.hypot(x[1],x[2])-delta)/excess)
      except (ValueError,OverflowError,ZeroDivisionError):failed+=1
  results.append(dict(negative=neg,j=j,samples=len(ratios),failed=failed,min_radial_excess_ratio=min(ratios),max_residual=resmax))
with open('dev/num/core10_results.json','w') as f:json.dump(results,f,indent=2)
print(json.dumps(results))
