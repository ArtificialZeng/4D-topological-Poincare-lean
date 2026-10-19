import numpy as np
exec(open(__file__.replace('cp2_framing_twist.py','cp2_framing_gauss.py')).read().split("for r in [1/16")[0])
def curve_v(s,zeta,r):
    # zeta may be an array (per-sample source twist)
    th=np.zeros_like(s); w=np.zeros_like(s,dtype=complex)
    z=np.broadcast_to(zeta,s.shape).astype(complex)
    m=(s<=sW1); t=4*s[m]-3*pi+0.75; th[m]=t; w[m]=WI(t)+r*np.exp(1j*AI(t))*z[m]
    m=(s>sW1)&(s<=sW2); tt=s[m]-cA; ph=-kH*tt; d=0.25+r*z[m].real
    th[m]=thA+eps*d*np.cos(ph); w[m]=d*np.sin(ph)+1j*r*z[m].imag
    m=(s>sW2)&(s<sW3); t=9*pi-0.75-4*s[m]; th[m]=t; w[m]=-WI(t)+r*np.exp(1j*(pi+AI(t)))*np.conj(z[m])
    m=(s>=sW3); tt=s[m]-cB; ph=kH*tt; d=0.25+r*z[m].real
    th[m]=thB-eps*d*np.cos(ph); w[m]=1j*d*np.sin(ph)-r*z[m].imag
    return th,w
s=sW4+2*np.pi*np.linspace(0,1,16000,endpoint=False)
th0,w0=curve_v(s,0j,0.0); A=emb(th0,w0)
for k in [-3,-2,-1,0,1,2]:
    th1,w1=curve_v(s,np.exp(1j*k*s),1/16)
    print("k",k,"lk",round(gauss(A,emb(th1,w1)),3))
# orientation reference: fibre framing of the untwisted solid torus in the same R^3 model is 0
s2=np.linspace(0,2*np.pi,4000,endpoint=False)
F0=emb(s2,np.zeros_like(s2,dtype=complex)); F1=emb(s2,np.full_like(s2,0.5+0.3j,dtype=complex))
print("fibre lk",round(gauss(F0,F1),4))
