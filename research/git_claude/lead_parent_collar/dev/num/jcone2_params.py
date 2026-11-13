# Robustness of rev2 in the profile parameters: Lipschitz ~ LAMC/LAMW*max st' (max st' ~ 2), bound LAMC vs ETA0.
import math
src=open('dev/num/jcone2.py').read().split('if __name__')[0]
for (c,w,eta) in [(0.001,0.01,0.02),(0.001,0.002,0.02),(0.004,0.004,0.02),(0.005,0.01,0.02),(0.01,0.02,0.02)]:
    g={}
    exec(src,g); g['LAMC']=c; g['LAMW']=w; g['ETA0']=eta
    for rev2 in [True]:
        out=[]
        for neg in [False,True]:
            for j in [False,True]:
                n,mn,mx=g['scan'](neg,j,rev2); out.append("neg=%d j=%d [%+.2e,%+.2e]%s"%(neg,j,mn,mx,"" if mn*mx>0 else " SIGN_CHANGES"))
        print("LAMC=%g LAMW=%g (Lip~%.2f) kappa/eta0=%.2f: "%(c,w,2*c/w,c/eta)+"; ".join(out))
