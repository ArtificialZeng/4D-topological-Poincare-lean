# Actual connected Whitney boundary framing and thickening

Status: two own proof sources frozen after official Lean 4.35.0 full checks,
both empty source logs; all 62 public declarations queried for axioms.
`verification.json`, `source-freeze.json`, and `AxiomAudit.log` record this
limited author check. This is not an independent peer or recursive dependency
hash gate. No canonical or reference file was edited.

`ConnectedWhitneyFraming` uses the actual finger immersion and actual lens
W(r,q)=(1,r,0,2q-r²+s²). Its two normal-quotient representatives are
L=(-2,0,2,r²-s²-q), R=(2,0,2,q). On the upper arc L is exactly the negative
sheet derivative and R is orthogonal to that sheet; on the lower arc R is
exactly the positive sheet derivative and L is orthogonal to it. At both
corners the prescriptions agree. Their constant normal projections are
(-2,2) and (2,2), and the ordered actual disk/normal frame has determinant 16.
The Euclidean dot product is explicitly related to the actual Euclidean
coordinate isometry; no inner product for a max-norm product is assumed.

`ConnectedWhitneyThickening.thickeningChart s` is a genuine open partial
homeomorphism on the actual ambient product. Its source restriction depends
only on the normal parameter and contains Plane × ball(0,δ) for one δ>0,
uniformly over every real s and every point of the entire base plane.
Both the chart and its inverse are ContDiffOn ℝ ∞ over their entire domains.
The inverse is obtained from an actual analytic inverse germ followed by a
proved smooth-neighborhood restriction, not extrapolated from one point.

The complete polynomial map H(r,q,λ,μ) is

    (1−2λ+2μ+λ²+μ², r,
     2λ+2μ−3λ²+3μ²+λ³+μ³,
     (2−λ+μ)q+(λ−1)(r²−s²)).

It equals W at zero normal parameter, equals F_s²(-1+λ,r) on the entire
upper sheet collar q=μ=0, and equals F_s²(1+μ,r) on the entire lower sheet
collar q=r²−s², λ=0. These are exact actual-sheet equalities, not first-order
matches. The stable consumer APIs are `thickeningChart_apply`,
`mem_thickeningChart_source`, `whole_zero_in_source`,
`exists_uniform_normal_disk`, `thickening_upper_sheet`,
`thickening_lower_sheet`, `contDiffOn_thickeningChart`, and
`contDiffOn_thickeningChart_symm` in `Poincare4D.CoreWhitneyFraming`.

Scope: this proves a specific clean framed Whitney-lens neighborhood for the
connected finger model. It does not prove Freedman's general π1-improvement
lemma, construct global geometric duals, or establish π1-negligibility.
