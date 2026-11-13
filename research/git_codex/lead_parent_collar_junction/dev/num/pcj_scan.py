# Float evidence only. Independent reviewer transcription loaded read-only.
import runpy, json, math
from pathlib import Path
m=runpy.run_path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/dev/num/r2.py')
eta=1/1024; c=1/1024; kap=c*eta
results=[]
for neg in (False,True):
 for j in (False,True):
  vals=[]; ratios=[]
  for delta in (.001,.03,.055):
   m['F'].__globals__['DELTA']=delta
   m['F'].__globals__['C']=kap
   m['F'].__globals__['WD']=4*kap/c
   for zr in (0.,delta+.0001,delta+.001,delta+.004,.061):
    for d in (0.,1e-8,eta/100,eta/2,.99*eta):
     W=math.hypot(d,m['lam'](math.hypot(zr,.001)))
     if W==0: continue
     ratios.append(d/W)
     xs=sorted(set([v*eta for v in (-.99,-.75,-.51,-.49,0,.49,.51,.75,.99)]+[v*W/2 for v in (.01,.2,.5,.668,.9,.99)]))
     for X in xs:
      if abs(X)>=eta: continue
      tau=m['jTau'](j)+m['jSide'](j)*X
      p=[tau,-d,zr,.001]
      h=min(1e-9,max(W*1e-4,1e-12))
      f=lambda p:m['F'](neg,j,eta,*p)
      vals.append(m['det'](m['jac'](f,p,h)))
  results.append(dict(negative=neg,j=j,n=len(vals),det_min=min(vals),det_max=max(vals),DDtilde_min=min(ratios),DDtilde_max=max(ratios)))
out=dict(evidence='FLOAT_ONLY_NOT_PROOF',eta=eta,c=c,kappa=kap,kappa_over_eta=kap/eta,results=results)
Path('dev/num/pcj_scan.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
