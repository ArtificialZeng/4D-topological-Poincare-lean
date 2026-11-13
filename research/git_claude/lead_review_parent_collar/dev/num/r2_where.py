exec(open('r2.py').read())
import sys
E0=float(sys.argv[1]); NEG=sys.argv[2]=="1"; RHO=0.06
def inbox(j,p): return abs(p[0]-jTau(j))<E0 and -E0<p[1]<=0 and abs(complex(p[2],p[3]))<RHO and (p[1]<0 or abs(complex(p[2],p[3]))>DELTA)
for neg,j in [(NEG,False),(NEG,True)]:
    f=lambda p:F(neg,j,E0,*p,rev=2); g=lambda p:F(neg,j,E0,*p,rev=1)
    for rad in [0.0305,0.031,0.033,0.035,0.04,0.05,0.059]:
      lm=lam(rad)
      for Dr in [0.0,0.001,0.01,0.1,1.0,10.0]:
        D=min(Dr*lm,E0*0.9); dt=math.sqrt(D*D+lm*lm)
        for y in [-0.5,0.1,0.3,0.5,0.6,0.668,0.7,0.8,0.9,1.0,1.5]:
          for X in ([y*dt/2]+([E0*y] if y>0 else [])):
            for th in [0.0,1.0,2.5]:
              p=[jTau(j)+jSide(j)*X,-D,rad*math.cos(th),rad*math.sin(th)]
              if not inbox(j,p): continue
              h=max(dt*1e-4,1e-12); d=det(jac(f,p,h))
              if d>0: print("neg j=%s rad=%.4f lam=%.2e D=%.2e X=%.3e th=%.1f det2=%.3e det1=%.3e"%(j,rad,lm,D,X,th,d,det(jac(g,p,h))))
