# LEAD-CX-A2-GAMMA mathematical report
Scope: the planar outside-curve injection only; the original theorem is incomplete.
Authority: Claude leads. No other worktree was changed.

Route: two convex half rectangles, constant preconditioner on the left,
reflection on the right, and separation by the sign of the real coordinate.
A single constant preconditioner on the full rectangle cannot work:
J(0,0)=[[0,-1/8],[3/4,0]] and J(1,0)=-J(0,0).
Fixed-u monotonicity of gammaX also fails near endpoints for negative u.
Python sampling: dev/num/sample.py; exact fractions: dev/num/certificate.py.
Sampling is exploratory and is not part of any formal proof.

The following are bounded Mathlib-level obligations and proof hints.
All variables below are real. Open Set and BoundaryPeriodicOutside.

1. theorem trig_bounds (hu : |u| ≤ 1/16) :
   |Real.sin (u/2)| ≤ 1/32 ∧ 1023/1024 ≤ Real.cos (u/2) ∧
   Real.cos (u/2) ≤ 1
Hint: abs_sin_le_abs; one_sub_sq_div_two_le_cos; cos_le_one.

2. With h=hump t, x=1-2*t and t∈Icc 0 (1/2), prove
   0≤h, h≤1/4, 0≤x, x≤1, x^2+4*h=1.
Hint: library hump_nonneg/hump_le_quarter and ring.

3. Define j11=-12h+(30h-3)sin(u/2)/4,
   j12=-x(1+5h)cos(u/2)/8,
   j21=x(3cos(u/2)/4-8uh), j22=-(1+3h)sin(u/2)/8-4h^2.
For |u|≤1/16 prove a=-j11+j21/10≥11h+x/32,
   d=-j12/10-j22/6≥h/10+x/256, and
   |b|=|-j12+j22/10-j11/10-j21/6|≤2h+x/256.
Hint: interval products; substitute h=(1-x^2)/4 in the d bound.
Its degree-four Bernstein coefficients (before binomial factors) are
159/10240, 28279/1310720, 106063/5898240, 1663/1966080,
1949/245760. All are positive. See coefficient_bounds for the identity.

4. theorem quadratic_coercive (hh : 0≤h) (hx : 0≤x)
   (hid : 1≤4*(h+x)) (ha : 11h+x/32≤a)
   (hd : h/10+x/256≤d) (hb : |b|≤2h+x/256) (v w : ℝ) :
   (v^2+w^2)/10000≤a*v^2+b*v*w+d*w^2
Hint: squares (21|v|-2|w|)^2 and (|v|-|w|)^2.

5. Define pair(z,v,w)=(-re z+im z/10)v+(-re z/10-im z/6)w.
For a,b in Icc 0 (1/2) ×ˢ Icc (-1/16) (1/16), prove
((a.1-b.1)^2+(a.2-b.2)^2)/10000 ≤
pair(gamma a.1 a.2-gamma b.1 b.2,a.1-b.1,a.2-b.2).
Hint: line_deriv, convex_Icc.prod, exists_hasDerivAt_eq_slope.
This gives left_inj directly by nonnegativity of squares.

6. Prove 0≤(gamma t u).re ↔ t≤1/2 for t∈Icc 0 1.
Hint: the other factor of gammaX is positive even for arbitrary u,
using sin≤1 and portRadius=1/4. Reflection gives right_inj.
Equal real coordinates put both points in the same closed half.

Consumer bound: |u|≤norm(zeta)<radius+epsilon≤1/16 by small;
also radius+epsilon≤outsideWidth by outside_width. outsideWidth is
an existential base-membership width, not an explicit numeric constant.
The proof covers the full closed 1/16 strip, hence the requested open strip.
Validation status and exact official receipts are recorded in HANDOFF.md.
No claim of independent acceptance or full Poincare completion is made.
