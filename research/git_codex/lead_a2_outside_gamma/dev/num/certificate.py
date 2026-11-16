from fractions import Fraction as F
from math import comb
# polynomial operations in x
def add(a,b): return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def scale(a,c):return [v*c for v in a]
def mul(a,b):
 out=[F(0)]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):out[i+j]+=u*v
 return out
h=[F(1,4),0,F(-1,4)]; x=[0,F(1)]
d=add(add(scale(mul(x,add([1],scale(h,5))),F(1023,81920)),scale(add([1],scale(h,3)),F(-1,1536))),scale(mul(h,h),F(2,3)))
p=add(add(d,scale(h,F(-1,10))),scale(x,F(-1,256)))
b=[sum(p[k]*F(comb(i,k),comb(len(p)-1,k)) for k in range(i+1)) for i in range(len(p))]
print('d slack power',list(map(str,p)));print('Bernstein',list(map(str,b)))
