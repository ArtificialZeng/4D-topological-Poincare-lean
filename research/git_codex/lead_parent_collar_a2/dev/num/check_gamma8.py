"""Finite diagnostics for possible outside-strip inverse arguments. Not a proof."""
import math,json
from pathlib import Path
import model4 as m
max_ratio=0;worst=None
for i in range(-128,129):
 t=i/(128*64)
 if t==0:continue
 for j in range(-64,65):
  u=j/(64*16)
  ratio=abs(m.gamma(t,u)-m.gamma(0,u))/abs(t)
  if ratio>max_ratio:max_ratio=ratio;worst=[t,u]
max_rho_u=-1e9;where_rho=None;min_angle_t=1e9;where_angle=None
for i in range(129):
 t=i/256
 for j in range(-64,65):
  u=j/(64*16);z=m.gamma(t,u)-1;eps=1e-6
  zt=(m.gamma(t+eps,u)-m.gamma(t-eps,u))/(2*eps)
  zu=(m.gamma(t,u+eps)-m.gamma(t,u-eps))/(2*eps)
  rho_u=(z.conjugate()*zu).real/abs(z);angle_t=(z.conjugate()*zt).imag/(abs(z)**2)
  if rho_u>max_rho_u:max_rho_u=rho_u;where_rho=[t,u]
  if angle_t<min_angle_t:min_angle_t=angle_t;where_angle=[t,u]
r={'status':'diagnostic only','near_endpoint_samples':256*129,'near_endpoint_max_norm_difference_over_abs_t':max_ratio,'near_endpoint_worst':worst,'first_half_max_rho_u':max_rho_u,'first_half_rho_witness':where_rho,'first_half_min_angle_t':min_angle_t,'first_half_angle_witness':where_angle}
Path(__file__).with_name('check_gamma8_results.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
