"""Reproducible sampling only; no numerical assertion is a Lean proof."""
import math,json
r=.25
P=((-1,.1),(-.1,-1/6))
def jac(t,u):
 h=t*(1-t); x=1-2*t; s=math.sin(u/2); c=math.cos(u/2)
 return ((-12*h+r*(30*h-3)*s,-x*(r+5*r*h)*c/2),
         (x*(3*r*c-8*u*h),-(r+3*r*h)*s/2-4*h*h))
def eig(a,b,d):return (a+d-math.hypot(a-d,2*b))/2
best=(1e9,None); det=(1e9,None)
for i in range(1001):
 t=i/1000
 for j in range(101):
  u=(2*j/100-1)/16; J=jac(t,u)
  D=J[0][0]*J[1][1]-J[0][1]*J[1][0]
  if D<det[0]:det=(D,[t,u])
  if t<=.5:
   A=[[sum(P[k][l]*J[l][m] for l in range(2)) for m in range(2)] for k in range(2)]
   v=eig(A[0][0],(A[0][1]+A[1][0])/2,A[1][1])
   if v<best[0]:best=(v,[t,u])
result=dict(grid=[1001,101],strip=1/16,min_det=det,left_P=P,min_left_eigenvalue=best,endpoint_J=[jac(0,0),jac(1,0)],collision_found=False,note='Sampling not a certificate; no global collision search asserted.')
low=[(1e9,None) for _ in range(3)]
for i in range(1001):
 t=i/2000; h=t*(1-t); x=1-2*t
 for j in range(101):
  u=(2*j/100-1)/16; J=jac(t,u)
  a=-J[0][0]+J[1][0]/10
  d=-J[0][1]/10-J[1][1]/6
  b=-J[0][1]+J[1][1]/10-J[0][0]/10-J[1][0]/6
  for k,val in enumerate((a-11*h-x/32,d-h/8-x/128,2*h+x/256-abs(b))):
   if val<low[k][0]:low[k]=(val,[t,u])
result["coefficient_slack"]=low
print(json.dumps(result,indent=2))
