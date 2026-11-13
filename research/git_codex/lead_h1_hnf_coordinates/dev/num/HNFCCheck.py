"""Non-proof numerical diagnostics; stable rescaling of the inverse profile."""
import math, json, random

def h(s):
    return math.exp(-1/s) if s > 0 else 0.0

def r(a,s):
    # Mathematically s + (41 / h(a)) * h(s-1).
    if s <= 1: return s
    e = 1/a - 1/(s-1)
    return s + (41*math.exp(e) if e < 700 else math.inf)

def q(a,s):
    if s <= 1: return s
    lo,hi=1.,1.+a
    for _ in range(100):
        mid=(lo+hi)/2
        if r(a,mid) < s: lo=mid
        else: hi=mid
    return (lo+hi)/2

random.seed(535)
checks=0; largest_inverse_error=0.
for a in [.01,.1,.5,.99]:
    for b in [.001,1.,10000.]:
        beta=b/(41*(1+b))
        for _ in range(1000):
            x,z=random.uniform(0,40),random.uniform(0,40)
            s=x/math.sqrt(1+z*z)
            xp=q(a,s); zp=beta*z
            assert xp < 1+a and zp < b and zp < 40
            assert (xp >= 1) == (x*x >= 1+z*z)
            largest_inverse_error=max(largest_inverse_error,abs(r(a,xp)-s))
            checks+=1
# Original suggested x * Q(v) has the wrong sign and radius.
s=.8; z=2.; x=s*math.sqrt(1+z*z)
print(json.dumps({'samples':checks, 'inverse_max_abs_error':largest_inverse_error,
 'original_formula_counterexample':{'x':x,'z':z,'s':s,'suggested_xprime':x,
 'mu0':x*x-z*z-1,'corrected_xprime':q(.5,s)},
 'profile':'r_a(t)=t+41*expNegInvGlue(t-1)/expNegInvGlue(a); q_a=r_a^{-1}',
 'transverse_scale':'b/(41*(1+b))'}, indent=2))
