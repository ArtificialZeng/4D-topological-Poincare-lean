# Transfer3: exact inequality chain BEFORE Lean coding

New lead allocation (AcceptPCollJunction2, bfabf9992). Goal: the A2 frozen junctionUniformTarget, one eta,c for BOTH j. PCA2JunctionUniform-001 is already official exit 0 in the A2 scope; source/receipt/object hashes will be verified and imported without editing its scope or environment configuration. Old failed sources remain unchanged.

Put D=-Im x>=0, W=sqrt(D^2+lambda(norm zeta)^2)>0, X=Re x-tau_j,
y=2*s_j*X/W, t=D/W, phi=jCut(eta,X), u=1-phi*(1-t), a=2*jRL(negative), b=3/2.
Then t,u in [0,1]. S(y)=b+(a-b)*st(y)+((a-b)*y+2)*stD(y) >= min(a,b)>=1/2.
The radial Im coefficient in the local model is u. The cone weight's depth coefficient is t; these must remain distinct.

1. With k=1+(a-b)*y/2, e=(u-t)*y*k*stD(y), the one-parameter cr(y,u) model differs from the actual strip model by radial e*Im(vx).
   Outside active cutoff/cone overlap e=0. Inside it, |X|>eta/2 and 0<=y<=1 force W>=eta.
   Thus 0<=u-t=(1-phi)*(1-D/W)<=kappa/eta, and
   |e| <= (kappa/eta)*(a+2)*jB <= c*(a+2)*jB.
   Choose cs=min(1/1024,1/(16*(1+(a+2)*jB))). Then cs*(a+2)*jB<=1/16.
   C=1+(a+2)*jB, p=1/(2*C^2). The model paired slope/coefficient bound is >=p/4*nsq(v).
   Mismatch costs <=p*|e|*|Re(vx)*Im(vx)| <=p/32*nsq(v), because 2|Re(vx)*Im(vx)|<=nsq(v).
   Hence the distinct-(t,u) strip model is >=7p/32*nsq(v)>=p/8*nsq(v).
   This is the precise positive quadratic-form comparison; u may be zero, so no strict positivity of u alone is assumed.

2. Let B>=0 be the profile-independent cutoff bound from pcj_cutoff_bound (norm dphi<=2B/eta).
   Independent-depth H has local derivative error <=epsilon and collar-difference Taylor error <=2epsilon*max(norm(x-tau),|W|).
   After profile substitution, local derivative error <=Aloc*norm(v), Aloc=epsilon*(1+L)+L+2Bc.
   Outside derivative error <=epsilon*norm(v).
   In the active cone norm(x-tau)<=2W, so the Taylor error <=4epsilon W; cutoff addback <=cW, hence jump error <=(4epsilon+c)W.
   Full weight derivative <=jB/W*(3+L)*norm(v). Its difference from the nominal t-weight derivative <=jB/W*L*norm(v).
   Nominal jump norm <=(a+2)W. W factors cancel before taking a uniform bound.

3. Therefore actual derivative minus strip model has norm <=
   [2Aloc+epsilon+jB*(3+L)*(4epsilon+c)+jB*L*(a+2)]*norm(v)
   <=[Ke*epsilon+Kc*c]*norm(v), for 0<=L<=c<=1,
   Ke=5+16*jB, Kc=3+4B+(a+6)*jB.
   Choose epsilon=p/(128Ke), c=min(cs,p/(128Kc)). These depend on negative and finite derivative bounds, NEVER j, delta or the profile.
   Then Ke*epsilon+Kc*c<=p/64. Pair error <=4*(p/64)*norm(v)^2<=p/16*nsq(v).
   Actual paired derivative >=p/8*nsq(v)-p/16*nsq(v)=p/16*nsq(v).

4. For fixed negative,rho,epsilon use pcj_joint_uniform2 separately at false and true, giving r_false,r_true>0; define
   r=min(r_false,r_true), eta=min(r/8,1/1024).
   This explicit MIN formula does not depend on the input junction j. Both neighborhoods restrict to r.
   All constants are selected before delta/profile. eta<0.009, c<=1/1024<1/8.
   Integrate on the convex negative-depth box, extend downward-shift limits to Im x<=0, infer injectivity and derivative invertibility, then IFT open image.

Numerical prerequisite: use stable logs and high-precision Decimal for the shrinking overlap when c^2 is below double resolution. Numeric B values are illustrative finite bounds, not evaluation of the noncomputable jB choice. Floats/Decimals never supply a Lean proof. Execute dev/num/pcj_transfer3_check.py and record its output before creating PCJTransfer3.lean.

Numeric prerequisite completed before coding PCJTransfer3: six illustrative (sign,B=Bcut) cases B=2,4,8, each 1,520 high-precision active-overlap points plus 4,221 full-strip float points. All mismatch and full-error budgets pass. Max sampled stD=2. The normalized signed-X coefficient is identical at both junctions; the selected eta,c formulas have no j argument. See dev/num/pcj_transfer3_check.json/log.
