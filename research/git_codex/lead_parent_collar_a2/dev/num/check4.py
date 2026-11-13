"""Deterministic floating diagnostics, not Lean or a proof. All artifacts stay in scope."""
import json,math,random
from pathlib import Path
import model4 as m
ROOT=Path(__file__).resolve().parent

def solve(A,b):
    M=[list(a)+[v] for a,v in zip(A,b)]
    for c in range(4):
        p=max(range(c,4),key=lambda i:abs(M[i][c]))
        if abs(M[p][c])<1e-12:return None
        M[c],M[p]=M[p],M[c]
        z=M[c][c]; M[c]=[x/z for x in M[c]]
        for i in range(4):
            if i!=c:
                z=M[i][c];M[i]=[x-z*y for x,y in zip(M[i],M[c])]
    return [M[i][-1] for i in range(4)]

def newton(f,target,p):
    for it in range(18):
        y=f(p);res=[a-b for a,b in zip(y,target)]
        if max(map(abs,res))<2e-12:return p
        h=1e-7; cols=[]
        for k in range(4):
            a=p[:];b=p[:];a[k]+=h;b[k]-=h
            cols.append([(u-v)/(2*h) for u,v in zip(f(a),f(b))])
        step=solve([[cols[k][i] for k in range(4)] for i in range(4)],res)
        if step is None:return None
        accepted=False
        for damp in [1,.5,.25,.125,.0625,.03125]:
            q=[x-damp*d for x,d in zip(p,step)]
            try:ny=f(q)
            except (ValueError,OverflowError,ZeroDivisionError):continue
            if max(abs(a-b) for a,b in zip(ny,target))<max(map(abs,res)):
                p=q;accepted=True;break
        if not accepted:return None
    return None

def check(cap):
    rng=random.Random(34119013); rows=[];fail=[]
    for neg in [False,True]:
      for j in [False,True]:
       for ratio in [1/64,1/32,1/16]:
        m.DELTA=.03;m.C=ratio*cap;m.WD=16*m.C
        eps=cap/16;rho=.06;count=0;minlo=1;minhi=1;maxnormal=-1;maxslope=-1e100
        for rad in [0,.015,.03,.0301,.032,.04,.055]:
         for angle in [i*math.pi/4 for i in range(8)]:
          zr=rad*math.cos(angle);zi=rad*math.sin(angle)
          for D in [0,eps*1e-6,eps*.01,eps*.25,eps]:
           if D==0 and rad<=m.DELTA:continue
           prev=None
           for frac in [0,1e-6,.01,.1,.25,.49,.5,.6,.75,.9,.99999,1,1.00001,1.05,1.2]:
            X=frac*cap;tau=m.jTau(j)+m.jSide(j)*X
            p=[tau,-D,zr,zi];v=m.F(neg,j,cap,*p)
            if frac<1:
                count+=1;minlo=min(minlo,v[0]-m.r);minhi=min(minhi,.5-v[0]);maxnormal=max(maxnormal,abs(v[1])-m.r)
            if prev is not None:
                slope=(v[0]-prev[1])/(X-prev[0]);maxslope=max(maxslope,slope)
            prev=(X,v[0])
        collision=[];converged=0;trials=100
        f=lambda p:m.F(neg,j,cap,*p)
        for _ in range(trials):
            X=cap*rng.uniform(.55,.999);D=eps*rng.uniform(.05,.95)
            rad=rng.uniform(.034,.055);a=rng.uniform(0,2*math.pi);zr=rad*math.cos(a);zi=rad*math.sin(a)
            p=[m.jTau(j)+m.jSide(j)*X,-D,zr,zi];target=f(p)
            start=[m.jTau(j)+m.jSide(j)*cap*rng.uniform(1.001,1.2),-D,zr+rng.uniform(-.002,.002),zi+rng.uniform(-.002,.002)]
            q=newton(f,target,start)
            if q is None:continue
            converged+=1;Xp=m.jSide(j)*(q[0]-m.jTau(j))
            if Xp>=cap*(1+1e-7) and Xp<=1.25*cap and -eps<=q[1]<=0 and math.hypot(q[2],q[3])<rho:
                if max(abs(x-y) for x,y in zip(p,q))>1e-7:collision.append({'p':p,'q':q,'image':target})
        ok=minlo>0 and minhi>0 and maxnormal<=2e-12 and maxslope<0 and not collision
        row={'negative':neg,'j':j,'kappa_eta':ratio,'samples':count,'min_base_lower_margin':minlo,'min_base_upper_margin':minhi,'max_normal_excess':maxnormal,'max_radial_slope_across_interface':maxslope,'newton_trials':trials,'newton_converged':converged,'cross_interface_collisions':collision,'pass':ok}
        rows.append(row)
        if not ok:fail.append(row)
    return {'eta_cap':cap,'epsilon_eta':1/16,'delta':.03,'rho':.06,'rows':rows,'pass':not fail,'note':'Finite sampled float evidence only; not global injectivity or a formal proof.'}

runs=[]
for cap in [1/128,1/256,1/512,1/1024]:
    result=check(cap);runs.append(result)
    if result['pass']:break
out={'runs':runs,'selected_eta_cap':result['eta_cap'],'pass':result['pass']}
(ROOT/'check4_results.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS=',out['pass'],'selected etaCap=',out['selected_eta_cap'],'attempted caps=',[r['eta_cap'] for r in runs])
for r in result['rows']:
 print('neg=%s j=%s k/e=%.6f samples=%d margins=(%.8g,%.8g) normal_excess=%.3g max_slope=%.6g Newton=%d/%d collisions=%d pass=%s'%(r['negative'],r['j'],r['kappa_eta'],r['samples'],r['min_base_lower_margin'],r['min_base_upper_margin'],r['max_normal_excess'],r['max_radial_slope_across_interface'],r['newton_converged'],r['newton_trials'],len(r['cross_interface_collisions']),r['pass']))
raise SystemExit(0 if out['pass'] else 1)
