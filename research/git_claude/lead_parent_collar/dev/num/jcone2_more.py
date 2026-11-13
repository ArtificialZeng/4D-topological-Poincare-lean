# Additional scans for rev2: wide X range (cutoff region), depth zero, outside extension D<0; Newton collision search.
import math, random
exec(open('dev/num/jcone2.py').read().split('if __name__')[0])
def wide(neg,j,Dsign):
    mn,mx=1e9,-1e9
    for rad in [0.0302,0.031,0.035,0.045]:
        zr,zi=rad*math.cos(0.7),rad*math.sin(0.7); L0=lam(rad)
        for D in ([0.0,1e-6,0.01*L0,L0,0.003] if Dsign>=0 else [-0.01*L0,-0.5*L0,-L0]):
            for k in range(-80,81):
                X=k*2*ETA0/80
                d=jac(neg,j,(jTau(j)+X,-D,zr,zi),True); mn=min(mn,d); mx=max(mx,d)
    return mn,mx
def solve(A,b):
    n=len(b); M=[A[i][:]+[b[i]] for i in range(n)]
    for c in range(n):
        piv=max(range(c,n),key=lambda i:abs(M[i][c])); M[c],M[piv]=M[piv],M[c]
        if abs(M[c][c])<1e-300: return None
        for i in range(n):
            if i!=c:
                f=M[i][c]/M[c][c]; M[i]=[M[i][k]-f*M[c][k] for k in range(n+1)]
    return [M[i][n]/M[i][i] for i in range(n)]
def newton(neg,j,rev2,p1,p):
    f1=F(neg,j,*p1,rev2)
    for it in range(40):
        f=F(neg,j,*p,rev2); res=[f[i]-f1[i] for i in range(4)]
        if max(abs(x) for x in res)<1e-14: break
        h=1e-10; J=[[0]*4 for _ in range(4)]
        for k in range(4):
            pp=list(p); pp[k]+=h; fp=F(neg,j,*pp,rev2)
            for i in range(4): J[i][k]=(fp[i]-f[i])/h
        dx=solve(J,[-x for x in res])
        if dx is None: return None
        p=[p[i]+dx[i] for i in range(4)]
    f=F(neg,j,*p,rev2); return p,max(abs(f[i]-f1[i]) for i in range(4))
def collisions(neg,j,rev2,N=300,seed=1):
    random.seed(seed); found=0; worst=None
    for _ in range(N):
        rad=random.uniform(0.0301,0.05); th=random.uniform(0,2*pi); L0=lam(rad)
        D=L0*random.choice([0.0,0.001,0.01,0.1,1.0]); dt=math.sqrt(D*D+L0*L0)
        y1=random.uniform(0,1); y2=random.uniform(0,1.2)
        p1=[jTau(j)+jSide(j)*y1*dt/2,-D,rad*math.cos(th),rad*math.sin(th)]
        p=[jTau(j)+jSide(j)*y2*dt/2,-D*random.uniform(0.9,1.1),p1[2],p1[3]]
        r=newton(neg,j,rev2,p1,p)
        if r is None: continue
        q,resid=r; sep=max(abs(q[i]-p1[i]) for i in range(4))
        if resid<1e-13 and sep>1e-8 and q[1]<=0:
            found+=1
            if worst is None or sep>worst[0]: worst=(sep,p1,q)
    return found,worst
for neg in [False,True]:
    for j in [False,True]:
        a=wide(neg,j,1); b=wide(neg,j,-1)
        print("rev2 neg=%d j=%d wide X in [-2eta0,2eta0], D>=0: det in [%+.3e,%+.3e]; outside ext D<0: [%+.3e,%+.3e]"%(neg,j,a[0],a[1],b[0],b[1]))
for rev2 in [False,True]:
    for neg in [False,True]:
        for j in [False,True]:
            n,w=collisions(neg,j,rev2)
            s="none" if w is None else "e.g. sep=%.2e p1=%s p2=%s"%(w[0],["%.4e"%v for v in w[1]],["%.4e"%v for v in w[2]])
            print("collision search rev2=%d neg=%d j=%d: distinct parent-side preimages found=%d; %s"%(rev2,neg,j,n,s))
