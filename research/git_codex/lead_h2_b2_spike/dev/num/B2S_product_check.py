"""Reproducible floating-point diagnostics, not a certificate or Lean evidence."""
import math,json,random
from pathlib import Path
random.seed(35116)
# Quintic C2 diagnostic cutoff, NOT the final C-infinity bump.
def cut(t):
    u=abs(t)
    if u<=1:return 1.,0.
    if u>=2:return 0.,0.
    v=u-1
    h=1-10*v**3+15*v**4-6*v**5
    hp=(-30*v**2+60*v**3-30*v**4)*(1 if t>=0 else -1)
    return h,hp
# For χ2(|y|²) use cut(|y|/R). Radial derivative bounded by 15/(8R).
c=2.;a=.1;R=.01
s0=s1=min(a*a/(16*(1+2*c)),R*R/(16*a*c))
def grad(t,y):
    rho=math.sqrt(sum(z*z for z in y))
    u,du=cut(t/a);du/=a
    v,dv=cut(rho/R);dv/=R
    d0=3*t*t+s0-(s0+s1)*v*(u+t*du)
    gy=[2*sgn*z-(s0+s1)*t*u*dv*z/rho if rho else 0.
        for z,sgn in zip(y,[-1,-1,1,1])]
    return d0,gy
mins={'x_slope':1e9,'transverse_norm':1e9};counts=[0,0]
for _ in range(100000):
    t=random.uniform(-2*a,2*a)
    v=[random.gauss(0,1) for _ in range(4)];norm=math.sqrt(sum(z*z for z in v))
    rho=random.uniform(0,2*R);y=[z*rho/norm for z in v]
    dx,dy=grad(t,y)
    if a<=abs(t)<=2*a:mins['x_slope']=min(mins['x_slope'],dx);counts[0]+=1
    if R<=rho<=2*R:mins['transverse_norm']=min(mins['transverse_norm'],math.sqrt(sum(z*z for z in dy)));counts[1]+=1
r=math.sqrt(s1/3)
result={'diagnostic_only':True,'cutoff_regularity':'C2 quintic; no claim of C-infinity',
 'a':a,'R':R,'c':c,'s0':s0,'s1':s1,'model_root':r,
 'smallness_x':s0+s1<=a*a/(1+2*c),'smallness_t':(s0+s1)*a*c<R*R,
 'theoretical_x_lower':3*a*a-s1-2*c*(s0+s1),
 'theoretical_t_lower':2*R-(c/R)*(s0+s1)*(2*a),
 'sample_minima':mins,'region_counts':counts,
 'root_gradients':[grad(t,[0,0,0,0])[0] for t in [-r,r]],
 'chart_image_positive_root':r**3+s0*r,
 'frozen_root_required':r,
 'chart_pullback_issue':'global baseline flattening sends r to r^3+s0*r, not r; exact frozen formula not supplied by this change alone'}
Path('dev/num/B2S_product_results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
