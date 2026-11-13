exec(open('r2.py').read())
import sys
# fine X scans through the whole box (cone + cutoff), D=0 and small D, many angles
def scan(neg,j,E0,rads,Xs,Ds,ths):
    out=[]
    for rad in rads:
        lm=lam(rad)
        for D in Ds:
            for X in Xs:
                for th in ths:
                    p=[jTau(j)+jSide(j)*X,-D,rad*math.cos(th),rad*math.sin(th)]
                    if D==0 and rad<=DELTA: continue
                    d=det(jac(lambda q:F(neg,j,E0,*q,rev=2),p,max(1e-4*math.sqrt(D*D+lm*lm),1e-12)))
                    out.append((d,rad,D,X,th))
    return out
ths=[k*2*math.pi/12 for k in range(12)]
for neg,E0 in [(True,0.02),(True,0.009),(False,0.02),(False,1/32),(False,0.005)]:
    for j in (False,True):
        Xs=[k*E0/200 for k in range(-100,200)]
        o=scan(neg,j,E0,[0.035,0.04,0.05],Xs,[0.0,1e-5],ths)
        pos=[x for x in o if x[0]>0]; neg_=[x for x in o if x[0]<0]
        msg="neg=%d j=%d E0=%.4f kappa/E0=%.3f: %d pts, det in [%.3e, %.3e]"%(neg,j,E0,C/E0,len(o),min(x[0] for x in o),max(x[0] for x in o))
        if pos and neg_: 
            xs=[x[3] for x in pos]; msg+="  SIGN CHANGE, positive det for X in [%.4f, %.4f]"%(min(xs),max(xs))
        print(msg)
print("negative-sign corner crossing sigma=0 at X = gap/(2*jRL true) = %.5f"%(gap/(2*(Rp(True)-Lp(True)))))
