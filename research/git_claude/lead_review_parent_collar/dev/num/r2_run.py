exec(open('r2.py').read())
random.seed(1)
import sys
E0=float(sys.argv[1]); EPS=0.01; RHO=0.06
def inbox(j,p): return abs(p[0]-jTau(j))<E0 and -E0<p[1]<=0 and abs(complex(p[2],p[3]))<RHO and (p[1]<0 or abs(complex(p[2],p[3]))>DELTA)
# (a) the review pair, rev1 vs rev2 (positive sign, j=false)
p1=[1.250062e-04,-5.0e-06,3.5e-02,0.0]; p2=[2.450616e-04,-5.000025e-06,3.500149e-02,7.476690e-07]
for rev in (1,2):
    a=F(False,False,E0,*p1,rev=rev); b=F(False,False,E0,*p2,rev=rev); print("review pair rev%d max|F(p2)-F(p1)|=%.3e"%(rev,max(abs(a[i]-b[i]) for i in range(4))))
for rev in (1,2):
  for neg in ((False,True) if len(sys.argv)<3 else ((sys.argv[2]=='1'),)):
    for j in (False,True):
        f=lambda p:F(neg,j,E0,*p,rev=rev)
        # (b) det sign scan: cone region at D/D~ small and moderate, plus cutoff region, plus deeper points
        signs=set(); n=0; mn=1e9
        for rad in [0.0305,0.031,0.033,0.035,0.04,0.05,0.059]:
          lm=lam(rad)
          for Dr in [0.0,0.001,0.01,0.1,1.0,10.0]:
            D=min(Dr*lm,E0*0.9); dt=math.sqrt(D*D+lm*lm)
            for y in [-0.5,0.1,0.3,0.5,0.6,0.668,0.7,0.8,0.9,1.0,1.5]:
              for X in ([y*dt/2]+([E0*y] if y>0 else [])):
                for th in [0.0,1.0,2.5]:
                  p=[jTau(j)+jSide(j)*X,-D,rad*math.cos(th),rad*math.sin(th)]
                  if not inbox(j,p): continue
                  h=max(dt*1e-4,1e-12)
                  d=det(jac(f,p,h)); n+=1; signs.add(d>0); mn=min(mn,abs(d))
        # (c) Newton collision search: seed p1 in cone, p2 = shifted along X by ~D~/2
        coll=0; tries=0
        for s in range(400):
            rad=random.uniform(0.031,0.059); th=random.uniform(0,2*pi); lm=lam(rad)
            D=lm*random.choice([0.0,0.003,0.03,0.3]); dt=math.sqrt(D*D+lm*lm)
            y1=random.uniform(0.2,0.7); y2=y1+random.uniform(0.2,0.6)
            q1=[jTau(j)+jSide(j)*y1*dt/2,-D,rad*math.cos(th),rad*math.sin(th)]
            if not inbox(j,q1): continue
            tries+=1; f1=f(q1); q=[jTau(j)+jSide(j)*y2*dt/2,-D,q1[2],q1[3]]; ok=False
            for it in range(40):
                fq=f(q); res=[fq[i]-f1[i] for i in range(4)]
                if max(abs(x) for x in res)<1e-11*dt: ok=True; break
                dx=solve(jac(f,q,max(dt*1e-5,1e-13)),[-x for x in res])
                if dx is None: break
                q=[q[i]+dx[i] for i in range(4)]
            if ok and inbox(j,q) and max(abs(q[i]-q1[i]) for i in range(4))>1e-3*dt:
                coll+=1; print('   collision q1=',['%.4e'%x for x in q1],' q2=',['%.4e'%x for x in q],' lam=%.2e'%lm)
        print("E0=%.4f "%E0+"rev%d neg=%-5s j=%-5s det: %d pts, signs=%s, min|det|=%.2e; Newton: %d seeds, %d parent-side collisions"%(rev,neg,j,n,sorted(signs),mn,tries,coll))
