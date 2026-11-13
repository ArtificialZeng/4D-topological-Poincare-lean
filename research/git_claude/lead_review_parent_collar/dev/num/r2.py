# Reviewer's independent float transcription of the frozen revision-2 cone jPolarR2 (PCollStatementsR2.lean:42-51)
# and of the revision-1 cone jPolarR, both signs, both junctions. Evidence only.
import math, cmath, random, sys
r=1/8; gap=1/8; pR=1/4; pi=math.pi
def eNIG(x): return math.exp(-1/x) if x>0 else 0.0
def st(x): a=eNIG(x); b=eNIG(1-x); return a/(a+b)
def hump(t): return t*(1-t)
def gamma(t,u):
    return complex((1-2*t)*(1+2*hump(t)-(pR+5*pR*hump(t))*math.sin(u/2)),
                   (pR+3*pR*hump(t))*math.cos(u/2)-4*u*hump(t)**2)
def smoothstep(t): return 3*t*t-2*t**3
def eps(neg): return -1.0 if neg else 1.0
def pc(neg): return 0.0 if neg else pi
def Lp(neg): return pi/2-gap if neg else -gap
def Rp(neg): return 3*pi/2+gap if neg else gap
def normalAngle(neg,t,u,v): return pi/2-eps(neg)*(1-2*smoothstep(t))*u/2+v
def argAt(c,z): return c+cmath.phase(z*cmath.exp(-1j*c))
def smax(d,t): return (t+math.sqrt(t*t+d*d))/2
def sg(d,t): return pi-t+2*smax(d,t-pi/2)-2*smax(d,t-3*pi/2)
def sw(d,s): return 0.5+(math.sqrt((s-gap/2)**2+d*d)-math.sqrt((s+gap/2)**2+d*d))/(2*gap)
def cR1(d,s): return r+(s+math.sqrt(s*s+d*d))/2-d
def cR2(d,s): return r+(-s+math.sqrt(s*s+d*d))/2-d
def base(neg,d,u,v):
    if neg:
        g=sg(d,u+v/2); return ((g-u+v/2)/2,(g+u+3*v/2)/2)
    return (-u,pi/2+v/2)
DELTA=0.03; C=0.001; WD=0.01
def lam(s): return C*st((s-DELTA)/WD)
def jTau(j): return 0.5 if j else 0.0
def jSide(j): return -1.0 if j else 1.0
def jCut(e0,X): return st(2-2*abs(X)/e0)
def F(neg,j,e0,tau,imx,zr,zi,rev=2):
    D=-imx; z=complex(zr,zi); dt=math.sqrt(D*D+lam(abs(z))**2)
    u=Lp(neg)+2*tau*(Rp(neg)-Lp(neg)); b1,b2=base(neg,dt,u,zr)
    if j:
        L=[cR2(D,b1),cR1(D,b1),-b2+eps(neg)*pc(neg)+eps(neg)*(1-sw(dt,b1))*zi+(2*pi if neg else 0),zi]
    else:
        L=[cR1(D,b1),cR2(D,b1),b2+eps(neg)*sw(dt,b1)*zi,zi]
    X=tau-jTau(j)
    if rev==2: L[0]-=jCut(e0,X)*(dt-D)
    t=(2-2*tau) if j else -2*tau; g=gamma(t,zr)-(-1 if j else 1); a=argAt(pi/2,g)
    O=[abs(g),r+imx,a,normalAngle(neg,t,zr,zi)+eps(neg)*a-pc(neg)]
    w=(1-st(2*jSide(j)*X/dt)) if dt>0 else (1 if jSide(j)*X<=0 else 0)
    return [L[i]+w*(O[i]-L[i]) for i in range(4)]
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**c*M[0][c]*det([row[:c]+row[c+1:] for row in M[1:]]) for c in range(len(M)))
def jac(f,p,h):
    cols=[]
    for k in range(4):
        pp=list(p); pm=list(p); pp[k]+=h; pm[k]-=h; a=f(pp); b=f(pm); cols.append([(a[i]-b[i])/(2*h) for i in range(4)])
    return [[cols[k][i] for k in range(4)] for i in range(4)]
def solve(A,b):
    n=len(b); M=[A[i][:]+[b[i]] for i in range(n)]
    for c in range(n):
        piv=max(range(c,n),key=lambda i:abs(M[i][c])); M[c],M[piv]=M[piv],M[c]
        if abs(M[c][c])<1e-300: return None
        for i in range(n):
            if i!=c:
                f=M[i][c]/M[c][c]; M[i]=[M[i][k]-f*M[c][k] for k in range(n+1)]
    return [M[i][n]/M[i][i] for i in range(n)]
