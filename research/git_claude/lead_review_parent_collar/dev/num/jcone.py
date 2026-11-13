# Float evaluation of the frozen jPolarR (negative=false, j=false) -- reviewer evidence, not a proof.
import math, cmath
r=1/8; gap=1/8; pR=1/4; pi=math.pi
def eNIG(x): return math.exp(-1/x) if x>0 else 0.0
def st(x): a=eNIG(x); b=eNIG(1-x); return a/(a+b)
def hump(t): return t*(1-t)
def gamma(t,u):
    gx=(1-2*t)*(1+2*hump(t)-(pR+5*pR*hump(t))*math.sin(u/2))
    gy=(pR+3*pR*hump(t))*math.cos(u/2)-4*u*hump(t)**2
    return complex(gx,gy)
def smoothstep(t): return 3*t*t-2*t**3
def normalAngle(t,u,v): return pi/2-1*(1-2*smoothstep(t))*u/2+v
def argAt(c,z): return c+cmath.phase(z*cmath.exp(-1j*c))
def sw(d,s): return 0.5+(math.sqrt((s-gap/2)**2+d*d)-math.sqrt((s+gap/2)**2+d*d))/(2*gap)
def cR1(d,s): return r+(s+math.sqrt(s*s+d*d))/2-d
def cR2(d,s): return r+(-s+math.sqrt(s*s+d*d))/2-d
DELTA=0.03
def lam(s,c=0.001,w=0.01): return c*st((s-DELTA)/w)
def F(tau,imx,zr,zi):
    D=-imx; z=complex(zr,zi); dt=math.sqrt(D*D+lam(abs(z))**2)
    u=-gap+2*tau*(2*gap); s=-u; b2=pi/2+zr/2
    L=(cR1(D,s),cR2(D,s),b2+sw(dt,s)*zi,zi)
    t=-2*tau; g=gamma(t,zr)-1; a=argAt(pi/2,g)
    O=(abs(g),r+imx,a,normalAngle(t,zr,zi)+a-pi)
    w=1-st(2*tau/dt) if dt>0 else (1 if tau<=0 else 0)
    return tuple(L[i]+w*(O[i]-L[i]) for i in range(4))
def jac(p,h=1e-9):
    J=[]
    for k in range(4):
        pp=list(p); pm=list(p); pp[k]+=h; pm[k]-=h
        a=F(*pp); b=F(*pm); J.append([(a[i]-b[i])/(2*h) for i in range(4)])
    M=[[J[k][i] for k in range(4)] for i in range(4)]
    def det(M):
        if len(M)==1: return M[0][0]
        return sum((-1)**c*M[0][c]*det([row[:c]+row[c+1:] for row in M[1:]]) for c in range(len(M)))
    return det(M)
zr,zi=0.0,0.0; 
for rad in [0.0302,0.031,0.035]:
    zr=rad; L0=lam(rad); 
    for D in [0.0, L0*0.01]:
        print("‖ζ‖=%.4f lam=%.2e D=%.1e"%(rad,L0,D), ["y=%.2f det=%+.3e"%(y,jac((y*math.sqrt(D*D+L0*L0)/2,-D,zr,zi))) for y in [-0.2,0.3,0.5,0.6,0.7,0.9,1.2]])
# direct non-injectivity search at D=0: same image?
rad=0.031; L0=lam(rad)
p1=(0.5*L0/2,0.0,rad,0.0)
f1=F(*p1)
best=None
for i in range(1,4000):
    y=0.5+i*0.5/4000; f2=F(y*L0/2,0.0,rad,0.0)
    if best is None or abs(f2[0]-f1[0])<best[0]: best=(abs(f2[0]-f1[0]),y,[f2[k]-f1[k] for k in range(4)])
print("D=0 radial match: y=0.5 vs y=%.4f, image diff"%best[1], ["%.2e"%x for x in best[2]])
