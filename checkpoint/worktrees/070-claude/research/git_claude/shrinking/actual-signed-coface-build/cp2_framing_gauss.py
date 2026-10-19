import numpy as np
pi=np.pi
sW4=3*pi/4-111/512; sW1=5*pi/4-81/512; sW2=7*pi/4-111/512; sW3=9*pi/4-81/512
LH=pi/2-15/256; kH=pi/LH; cA=sW1+LH/2; cB=sW3+LH/2
eps=1/32; thA=15/128; thB=-15/128
def clamp01(x): return np.clip(x,0,1)
def WI(t): k=clamp01((t-(3/8-1/128))*64); return 0.25j+k*(0.25-0.25j)
def AI(t): return pi/2*(1-clamp01(2*(t-0.5)))
def curve(s,zeta,r):
    th=np.zeros_like(s); w=np.zeros_like(s,dtype=complex)
    m=(s<=sW1); t=4*s[m]-3*pi+0.75; th[m]=t; w[m]=WI(t)+r*np.exp(1j*AI(t))*zeta
    m=(s>sW1)&(s<=sW2); tt=s[m]-cA; ph=-kH*tt; d=0.25+r*zeta.real
    th[m]=thA+eps*d*np.cos(ph); w[m]=d*np.sin(ph)+1j*r*zeta.imag
    m=(s>sW2)&(s<sW3); t=9*pi-0.75-4*s[m]; th[m]=t; w[m]=-WI(t)+r*np.exp(1j*(pi+AI(t)))*np.conj(zeta)
    m=(s>=sW3); tt=s[m]-cB; ph=kH*tt; d=0.25+r*zeta.real
    th[m]=thB-eps*d*np.cos(ph); w[m]=1j*d*np.sin(ph)-r*zeta.imag
    return th,w
def emb(th,w,R0=3.0):
    return np.stack([(R0+w.real)*np.cos(th),(R0+w.real)*np.sin(th),w.imag],axis=1)
def gauss(A,B):
    dA=np.roll(A,-1,0)-A; dB=np.roll(B,-1,0)-B; mA=A+dA/2; mB=B+dB/2
    tot=0.0
    for i in range(0,len(mA),500):
        a=mA[i:i+500,None,:]; da=dA[i:i+500,None,:]
        diff=a-mB[None,:,:]; cr=np.cross(da,dB[None,:,:])
        tot+=np.sum(np.einsum('ijk,ijk->ij',diff,cr)/np.linalg.norm(diff,axis=2)**3)
    return tot/(4*pi)
def sample(N):
    # dense near hook ends and tips
    u=np.linspace(0,1,N,endpoint=False)
    s=sW4+2*pi*u
    return s
for r in [1/16,1/32,1/64]:
    for N in [8000,16000]:
        s=sample(N)
        th0,w0=curve(s,1+0j,0.0); th1,w1=curve(s,1+0j,r)
        A=emb(th0,w0); B=emb(th1,w1)
        mind=np.min(np.linalg.norm(A[:,None,:][::40]-B[None,::1,:],axis=2))
        print(f"r={r:.5f} N={N} lk={gauss(A,B):.4f} (min sampled dist {mind:.4f})")
# also a pushoff with zeta=i and zeta=-1 to confirm independence of the boundary point
for z in [1j,-1+0j,np.exp(0.7j)]:
    s=sample(16000); th0,w0=curve(s,1+0j,0.0); th1,w1=curve(s,z,1/32)
    print("zeta",z,"lk",round(gauss(emb(th0,w0),emb(th1,w1)),4))
