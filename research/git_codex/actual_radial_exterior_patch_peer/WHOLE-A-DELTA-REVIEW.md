# Whole-A radial constraint and height-control delta review

**PASS for the bounded semantics reviewed here.** No defect found in the
whole-A homogeneous extraction, its original-chart sign conversion, the
resulting radius-rate statement, or the four height lemmas. This is not a
no-entry, confinement, exact-crossing or original Poincare acceptance.

Reviewer: internal Codex `claude_current_consumer`, 2026-10-20. I authored the
earlier generic gluing helper, but did not author this whole-A delta or the
four height lemmas. This review supplements, and does not replace or broaden,
the earlier independent `REVIEW.md` of the base field-and-flow construction.

## Frozen scope and evidence

Compared only the two mathematical source deltas from
`4624ac778d326595a15675801ab9cce11421cc29` to
`6f2f404d9d7b0d97a5646f371f462c08e570e062`, plus the four height lemmas in the
flow module that the earlier review did not cover.

| Source at 6f2f404d9 | SHA256 |
| --- | --- |
| PrescribedLocalFieldGluing.lean | 8cec94ca15b05955928cbe43d00cd6299db1fb3bee0681cf8881a137968764e0 |
| ActualRadialExteriorPatch.lean | a2cca3226255d6073201016db732d709056aa5c9e66619bccf19f0105bd74ad3 |
| ActualRadialExteriorFlow.lean | 3512bbd13e8bda0e836235014a35a924918aacb79f98b4094d49c3a79b506ab0 |

The flow source is unchanged between these two commits. Its height lemmas at
lines 61, 71, 81 and 96 are newly covered by this review, not newly attributed
to the 6f2 delta.

Existing author evidence `build/Audit-003.json` reports official Lean4.35.0
exit0 with stable audit source. Its observed log has module counts 2, 1, 27,
29, total 59, with only propext, Classical.choice and Quot.sound. The receipt
records log SHA256
`96cf9123ed7625a1e8906eb217f4377941296382d12a2178481b42ea6f8bcc93`.
No compilation or repeated source/axiom audit was performed by this reviewer.

## Whole-A extraction

`PrescribedLocalFieldGluing.lean:86–94` now extracts, for every x in A,

    Z(x) + rate_x(Z(x)) • R(x) = 0.

It uses only `hVheight (Sum.inr phi) x hx`, the existing global homogeneous
constraint conclusion, for every continuous dual functional phi. Expanding
the continuous-linear identity plus `rate.smulRight R` gives the dual
evaluation of exactly the displayed vector. The separating-dual theorem then
annihilates that vector. Neither x in K nor `hVrate` occurs in this argument.
The arbitrary dual index remains legitimate because the reused gluer permits
an arbitrary homogeneous-constraint index; its partition sum has a separate
locally finite covering index.

The old exact matching result is retained separately at lines 98–100. Only
there is the rate-on-K conclusion substituted: x in A intersect K gives
rate(Z)=-1, so the homogeneous equation becomes Z-R=0. No rate=-1 conclusion
has been extended to A outside K. The local providers, closedness A, A subset
the open region O, prescribed local smoothness/rate/constraints, compact K and
all original gluing assumptions are unchanged.

## Original-chart signs and radius rate

The actual caller still takes `rate=dg`, `R=-Wr`, and final `V=-Z`, where Wr
is `chartRadialField Dq` for the SAME original chart. At patch lines 120–129,
the whole-A equation is

    Z + dg(Z) • (-Wr) = 0,

which gives `Z=dg(Z) • Wr` and therefore

    V=(-dg(Z)) • Wr.

The witness returned by `hparallelV` is exactly `-rate x (Z x)`. Its sign is
consistent with the earlier decreasing-rate gluer and final increasing
field. In particular, the unchanged global gluer bounds imply this scalar
lies in [0,1], although the new `parallel` field itself asserts only existence
of a real scalar. Outside K it is not asserted to be one. Exact V=Wr and
dg(V)=1 remain on A intersect K and K respectively.

`radius_rate_shell` is genuinely stated on WHOLE A (structure lines 54–56).
Its proof at patch lines 160–162 substitutes the actual scalar multiple and
uses linearity of the native derivative of `actualRadiusSq Dq`, followed by
the existing original-chart radial radius-rate theorem. The required shell
membership is supplied by the unchanged `hAO hx`. It uses no x in K, desired
radius certificate, or trajectory hypothesis. It proves a pointwise vector
field derivative statement; it does not itself integrate that statement
along a trajectory outside A.

The unchanged radial matching, compact support, native smoothness, end
tangency, increasing global rate bounds, and original JointFamily interior
supplier are preserved. Neither the chart, the capped ambient W, nor the
original regularity assumptions are replaced.

## Four height lemmas

`height_monotone` differentiates the actual composition g(flow(x,t)), using
the supplied `OriginalMorseData.smooth` and the actual integral-curve law. The
field's global lower bound dg(V)>=0 gives a nonnegative derivative at every
real time, hence monotonicity on the real line. No rate-on-K or regular-band
assumption is used to assert that global derivative bound.

`height_sub_time_antitone` applies the same chain rule to g(flow(x,t))-t. Its
derivative is dg(V)-1<=0 by the global upper bound, so it is antitone. This is
an elapsed-time upper bound, not the equality g(flow(x,t))=g(x)+t.

`height_forward_bounds` uses t>=0, these two monotonicity statements, and the
actual initial-value law at time zero to conclude

    g(x) <= g(flow(x,t)) <= g(x)+t.

`height_mem_crossing_slab` additionally assumes g(x)=ell and
t in [0,upper-ell]. The preceding inequalities give height in [ell,upper].
If upper<ell, its time-interval hypothesis is simply unsatisfiable; no hidden
ordering premise is needed. No assertion that the height reaches upper at
the endpoint is made.

## Retained confinement and crossing obligations

Whole-A zero radius rate is useful new data, but this review does not infer
that a trajectory stays in A, avoids an excluded chart ball, stays in K, or
hits the requested upper level at the prescribed time. The existing supplied
K and A still require actual geometric construction and coverage. In
particular, A is only assumed closed and contained in `actualShell Dq`; it
does not automatically cover a full radius barrier, and that shell excludes
both split axes.

A later no-entry argument must establish the actual annular barrier and its
strict chart-radius/axis margins, and justify invariance or first-contact
control using the appropriate local smooth dynamics. Once confinement in
the true rate-one region K is established, an exact height/crossing formula
can be derived there. The four reviewed height lemmas alone give only
height bounds. No no-entry theorem, protected endpoint map, inverse, open
overlap compatibility, common-level belt placement, Whitney disk/move,
cancellation, DET, product structure or Poincare conclusion is certified.

Only this new review file was written. Reviewed source, the earlier review,
compiler artifacts, task state, shared index and Git history were untouched.
