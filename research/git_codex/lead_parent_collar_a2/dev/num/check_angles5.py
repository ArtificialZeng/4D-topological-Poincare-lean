"""Finite diagnostics for exactly the angular windows required by jPolarOK; not proof."""
import math,json
from pathlib import Path
import model4 as m
rows=[];cap=1/128
for neg in [False,True]:
 for j in [False,True]:
  for ratio in [1/64,1/32,1/16]:
   m.DELTA=.03;m.C=ratio*cap;m.WD=16*m.C
   ma=mt=0.0;mn=1.0;count=0
   for rad in [0,.015,.03,.0301,.032,.04,.055,.0624]:
    for ia in range(16):
     zr=rad*math.cos(ia*math.pi/8);zi=rad*math.sin(ia*math.pi/8)
     for D in [0,cap/16000,cap/128,cap/16]:
      for frac in [0,.01,.1,.25,.49,.5,.6,.75,.9,.99999,1]:
       tau=m.jTau(j)+m.jSide(j)*frac*cap
       y=m.F(neg,j,cap,tau,-D,zr,zi)
       alpha=y[2];theta=y[3]-m.eps(neg)*alpha+m.pc(neg)
       ma=max(ma,abs(alpha-m.pi/2));mt=max(mt,abs(theta-m.pi/2));mn=min(mn,y[1]);count+=1
   rows.append({'negative':neg,'j':j,'kappa_eta':ratio,'samples':count,'max_abs_alpha_minus_pi2':ma,'max_abs_theta_minus_pi2':mt,'min_normal_radius':mn,'pass':ma<m.pi/2 and mt<m.pi/2 and mn>0})
result={'eta_cap':cap,'epsilon_eta':1/16,'window':'abs(alpha-pi/2)<pi/2 and abs(theta-pi/2)<pi/2','rows':rows,'pass':all(r['pass'] for r in rows)}
Path(__file__).with_name('check_angles5_results.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS',result['pass'],'samples',sum(r['samples'] for r in rows),'max alpha',max(r['max_abs_alpha_minus_pi2'] for r in rows),'max theta',max(r['max_abs_theta_minus_pi2'] for r in rows),'min normal',min(r['min_normal_radius'] for r in rows))
