"""Exact orbit of hatched-disk slice angles under the ACTUAL tube chart (no rotation).
Angles are a + b*pi with exact rationals a, b; pi is enclosed in [PLO, PHI] (rigorous decimal bounds).
A branch angle theta (frame ambient angle) is classified:
  generic : slice = arc I + arc III cross-sections (2 meridian disks)
  clasp   : theta in (thB, thA) mod 2pi  (4 meridian disks)
  hookA   : theta in (thA, thA + 33/4096] mod 2pi -> slice meets hook A strictly beyond its junction (non-meridional)
  hookB   : theta in [thB - 33/4096, thB) mod 2pi
Children (source angles of the meridian disks) are computed only for meridian slices."""
from fractions import Fraction as F
PLO=F(314159265358979,10**14); PHI=F(314159265358980,10**14)
def iv(x):  # x=(a,b) -> interval [lo,hi] of a+b*pi
    a,b=x; v1=a+b*PLO; v2=a+b*PHI; return (min(v1,v2),max(v1,v2))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sc(x,c): return (x[0]*c,x[1]*c)
PI=(F(0),F(1))
sW4=(F(-111,512),F(3,4)); sW1=(F(-81,512),F(5,4)); sW2=(F(-111,512),F(7,4)); sW3=(F(-81,512),F(9,4))
LH=(F(-15,256),F(1,2)); cA=add(sW1,sc(LH,F(1,2))); cB=add(sW3,sc(LH,F(1,2)))
thA=(F(15,128),F(0)); thB=(F(-15,128),F(0)); HW=F(33,4096)
def lt(x,y):  # certified x<y ; None if undecided
    a=iv(x); b=iv(y)
    if a[1]<b[0]: return True
    if a[0]>b[1]: return False
    return None
def red(x):  # reduce angle mod 2pi into (-pi, pi], certified (exact pi handled symbolically)
    for k in range(-20,21):
        y=add(x,sc(PI,F(-2*k)))
        if y==PI: return y,k
        if lt(sc(PI,F(-1)),y) and not lt(PI,y) and lt(PI,y) is not None: return y,k
    raise Exception('reduce undecided')
def classify(x):
    y,_=red(x)
    d=add(y,sc(thA,F(-1)))   # y - thA
    lo,hi=iv(d)
    if lo>0 and hi<=HW: return 'hookA',iv(d)
    if not(hi<=0 or lo>HW) and not(lo>0 and hi<=HW): return 'undecidedA',iv(d)
    e=add(y,sc(thB,F(-1)))   # y - thB
    lo2,hi2=iv(e)
    if hi2<0 and lo2>=-HW: return 'hookB',iv(e)
    if not(lo2>=0 or hi2<-HW) and not(hi2<0 and lo2>=-HW): return 'undecidedB',iv(e)
    if lt(thB,y) and lt(y,thA): return 'clasp',None
    if (lt(thB,y) is None) or (lt(y,thA) is None): return 'undecidedC',None
    return 'generic',None
def kids(x):
    out=[]
    for m in range(-6,7):  # arc I: 4s-3pi+3/4 = x+2pi m
        s=sc(add(add(x,sc(PI,F(3+2*m))),(F(-3,4),F(0))),F(1,4))
        if lt(sW4,s) and lt(s,sW1): out.append(('I',s))
        elif lt(sW4,s) is None or lt(s,sW1) is None: raise Exception('undecided arc I range')
    for m in range(-6,7):  # arc III: 9pi-3/4-4s = x+2pi m
        s=sc(add(add(sc(x,F(-1)),sc(PI,F(9-2*m))),(F(-3,4),F(0))),F(1,4))
        if lt(sW2,s) and lt(s,sW3): out.append(('III',s))
        elif lt(sW2,s) is None or lt(s,sW3) is None: raise Exception('undecided arc III range')
    return out
for name,start in [('cA',cA),('cB',cB)]:
    level=[('',start)]; found=None
    for depth in range(0,13):
        nxt=[]; counts={}
        for word,x in level:
            c,info=classify(x)
            counts[c]=counts.get(c,0)+1
            if c.startswith('hook') or c.startswith('undecided'):
                if found is None: found=(depth,word,x,c,info)
                continue
            for lab,s in kids(x): nxt.append((word+('.' if word else '')+lab,s))
        print(name,'depth',depth,'nodes',len(level),counts)
        if found: break
        level=nxt
    if found:
        d,w,x,c,info=found
        print('FIRST NON-MERIDIONAL:',name,'depth',d,'branch',w,'angle a+b*pi with a=',x[0],'b=',x[1],'class',c,'offset interval',[float(info[0]),float(info[1])] if info else None)
        print('  exact offset bounds (rational):',info)
