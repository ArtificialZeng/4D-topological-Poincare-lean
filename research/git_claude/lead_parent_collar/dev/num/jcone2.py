# Float transcription (NOT a proof) of the frozen jPolarR (rev 1) and the redesigned jPolarR2 (rev 2),
# both signs, both junctions. Jacobian-sign scan over the cone, plus Newton collision search.
import math, cmath, random, sys
rn=1/8; gap=1/8; pR=1/4; pi=math.pi
def eNIG(x): return math.exp(-1/x) if x>0 else 0.0
def st(x): a=eNIG(x); b=eNIG(1-x); return a/(a+b)
def hump(t): return t*(1-t)
def gamma(t,u):
    gx=(1-2*t)*(1+2*hump(t)-(pR+5*pR*hump(t))*math.sin(u/2))
    gy=(pR+3*pR*hump(t))*math.cos(u/2)-4*u*hump(t)**2
    return complex(gx,gy)
def smoothstep(t): return 3*t*t-2*t**3
def eps(neg): return -1.0 if neg else 1.0
def pc(neg): return 0.0 if neg else pi
def normalAngle(neg,t,u,v): return pi/2-eps(neg)*(1-2*smoothstep(t))*u/2+v
def argAt(c,z): return c+cmath.phase(z*cmath.exp(-1j*c))
def sw(d,s): return 0.5+(math.sqrt((s-gap/2)**2+d*d)-math.sqrt((s+gap/2)**2+d*d))/(2*gap)
def smax(d,t): return (t+math.sqrt(t*t+d*d))/2
def sgraph(d,t): return pi-t+2*smax(d,t-pi/2)-2*smax(d,t-3*pi/2)
def cR1(d,s): return rn+(s+math.sqrt(s*s+d*d))/2-d
def cR2(d,s): return rn+(-s+math.sqrt(s*s+d*d))/2-d
def Lp(neg): return pi/2-gap if neg else -gap
def Rp(neg): return 3*pi/2+gap if neg else gap
def base(neg,d,u,r):
    if neg:
        t=u+r/2; g=sgraph(d,t); return ((g-u+r/2)/2,(g+u+3*r/2)/2)
    return (-u,pi/2+r/2)
def jTau(j): return 0.5 if j else 0.0
def jSide(j): return -1.0 if j else 1.0
DELTA=0.03; LAMC=0.001; LAMW=0.01; ETA0=0.02
def lam(s): return LAMC*st((s-DELTA)/LAMW)
def phi(X): return st(2-2*abs(X)/ETA0)
def F(neg,j,x,imx,zr,zi,rev2):
    D=-imx; z=complex(zr,zi); dt=math.sqrt(D*D+lam(abs(z))**2)
    u=Lp(neg)+2*x*(Rp(neg)-Lp(neg)); b1,b2=base(neg,dt,u,zr); e=eps(neg)
    X=x-jTau(j); corr=phi(X)*(dt-D) if rev2 else 0.0
    if j: L=(cR2(D,b1)-corr,cR1(D,b1),-b2+e*pc(neg)+e*(1-sw(dt,b1))*zi+(2*pi if neg else 0.0),zi)
    else: L=(cR1(D,b1)-corr,cR2(D,b1),b2+e*sw(dt,b1)*zi,zi)
    t=(2-2*x) if j else -2*x; g=gamma(t,zr)-(-1 if j else 1); a=argAt(pi/2,g)
    O=(abs(g),rn+imx,a,normalAngle(neg,t,zr,zi)+e*a-pc(neg))
    sX=jSide(j)*X
    w=(1-st(2*sX/dt)) if dt>0 else (1.0 if sX<=0 else 0.0)
    return tuple(L[i]+w*(O[i]-L[i]) for i in range(4))
def det4(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**c*M[0][c]*det4([row[:c]+row[c+1:] for row in M[1:]]) for c in range(len(M)))
def jac(neg,j,p,rev2,h=1e-9):
    cols=[]
    for k in range(4):
        pp=list(p); pm=list(p); pp[k]+=h; pm[k]-=h
        a=F(neg,j,*pp,rev2); b=F(neg,j,*pm,rev2); cols.append([(a[i]-b[i])/(2*h) for i in range(4)])
    return det4([[cols[k][i] for k in range(4)] for i in range(4)])
def scan(neg,j,rev2):
    mn,mx=1e9,-1e9; n=0
    for rad in [0.025,0.0302,0.031,0.035,0.045]:
        for th in [0.0,1.0,2.5,4.0]:
            zr,zi=rad*math.cos(th),rad*math.sin(th); L0=lam(rad)
            for D in [1e-7,1e-5,0.01*L0,0.3*L0,L0,3*L0,0.003]:
                if D<=0: continue
                dt=math.sqrt(D*D+L0*L0)
                for y in [-0.3,0.05,0.2,0.4,0.5,0.6,0.668,0.7,0.8,0.95,1.2]:
                    x=jTau(j)+jSide(j)*y*dt/2
                    d=jac(neg,j,(x,-D,zr,zi),rev2); n+=1; mn=min(mn,d); mx=max(mx,d)
    return n,mn,mx
if __name__=="__main__":
    for rev2 in [False,True]:
        for neg in [False,True]:
            for j in [False,True]:
                n,mn,mx=scan(neg,j,rev2)
                print("rev2=%d neg=%d j=%d points=%d det min=%+.3e max=%+.3e SIGN_%s"%(rev2,neg,j,n,mn,mx,"CONST" if mn*mx>0 else "CHANGES"))
