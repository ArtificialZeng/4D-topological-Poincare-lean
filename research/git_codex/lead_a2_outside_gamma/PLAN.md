# OGI plan (before Lean)
Formula: hump(t)=t(1-t), portRadius=1/4.
Library bounds: hump_nonneg on [0,1]; hump_le_quarter globally;
hump_reflect; hasDerivAt_smoothstep=6*hump; core x derivative=-12*hump;
core y derivative=3*portRadius*(1-2*t); transverse derivatives at u=0;
coreJacobian_eq and coreJacobian_pos. There is no general hump derivative
lemma in this file; direct differentiation gives 1-2*t.
exists_uniform_strip and exists_uniform_strip_strict give existential widths
for base membership, not injectivity at width 1/16.
Route (a) impossible: J(1,0)=-J(0,0), both invertible.
Route (b): split t at 1/2, separate by sign of X, and seek constant
preconditioners on each half. Reflection supplies the right half.
Candidate left P=[[-1,1/10],[-1/10,-1/6]].
Numerics in dev/num must precede any Lean invocation.
Prove a left-half quadratic lower bound; apply scalar mean value theorem
on a segment, then injectivity; combine halves by sign and midpoint.
Numerical outcome: sampled determinant >=0.09375; min left eigenvalue ~0.011806.
No collision found; sampling is not a collision exclusion certificate.
Exact proof constants: a>=11h+x/32, d>=h/10+x/256,
|b|<=2h+x/256, where x=1-2t, b=(PJ)12+(PJ)21.
The d lower bound has an explicit positive degree-4 Bernstein certificate
in x on [0,1]. These bounds yield uniform coercivity via two Young inequalities.
Consumer: |u|<=norm(zeta)<radius+epsilon<=min(1/16,outsideWidth),
using PieceParameters.small and PieceParameters.outside_width separately.
