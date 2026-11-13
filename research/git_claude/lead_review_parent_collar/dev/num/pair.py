exec(open('jcone.py').read().split('zr,zi=0.0,0.0')[0])
import math
rad=0.035; L0=lam(rad); D1=L0*0.01; dt=math.sqrt(D1*D1+L0*L0)
p1=[0.5*dt/2,-D1,rad,0.0]; f1=F(*p1)
p=[1.0*dt/2,-D1,rad,0.0]
def solve(A,b):
    n=len(b); M=[A[i][:]+[b[i]] for i in range(n)]
    for c in range(n):
        piv=max(range(c,n),key=lambda i:abs(M[i][c])); M[c],M[piv]=M[piv],M[c]
        for i in range(n):
            if i!=c:
                f=M[i][c]/M[c][c]; M[i]=[M[i][k]-f*M[c][k] for k in range(n+1)]
    return [M[i][n]/M[i][i] for i in range(n)]
for it in range(30):
    f=F(*p); res=[f[i]-f1[i] for i in range(4)]
    h=1e-10; J=[[0]*4 for _ in range(4)]
    for k in range(4):
        pp=p[:]; pp[k]+=h; fp=F(*pp)
        for i in range(4): J[i][k]=(fp[i]-f[i])/h
    dx=solve(J,[-x for x in res]); p=[p[i]+dx[i] for i in range(4)]
f=F(*p)
print("lam=%.3e p1="%L0,["%.6e"%x for x in p1]); print("p2=",["%.6e"%x for x in p])
print("|F(p2)-F(p1)|=",max(abs(f[i]-f1[i]) for i in range(4)), " y1=%.3f y2=%.3f"%(2*p1[0]/dt, 2*p[0]/math.sqrt(p[1]**2+lam(abs(complex(p[2],p[3])))**2)))
