# Curve-avoiding actual parallel belt — author checkpoint

Contributor: **Codex**. Three new mathematical sources; **18 owned declarations**.

## Exact genuine avoidance result

`Poincare4D.CurveAvoidingParallelBelt.exists_small_curve_avoiding_parallel_belt`
takes an original four-halfspace charted T2 space X, positive original radius r,
original open O and whole smooth normal tube
`T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂4⟯ O`, a compact real
one-dimensional smooth manifold Y (model ℝ), finitely many ORIGINAL smooth maps
`F j : Y → X`, and positive ε. It internally produces **ONE** `a : NormalBall r`
with `norm a < ε`, `norm a < r/4`, and
`∀j, Disjoint (range (normalSlice O T a)) (range (F j))`.

This is true disjointness of the WHOLE parallel old-tube S2 from EVERY whole
original curve, not finite meetings, not per-curve different normal values,
and not a merely local curve-piece conclusion. No curve normal frame, desired
rank/null-set/regular-value/avoidance certificate or desired map is input.

The source proof works without extra source T2/second-countability assumptions;
applications having those properties are included. Its smooth source model is
ℝ, which is legitimately boundaryless. The original ambient X/W is not made
boundaryless, and the proof never imposes a false normed-space structure on Y
or its open curve domain.

## Actual mathematical proof

`CurveNormalReading` defines the actual preimage of the OLD O in Y, lifts the
ORIGINAL curve there, and reads the two-dimensional normal coordinate of OLD
`T.symm`. The reading is truly smooth. Its normal sublevel core is proved to
map exactly to the preimage of the original compact tube product. Compactness
comes from actual compact Y and this compact product in T2 X, then the real
open-subtype embedding; the open curve domain is not assumed compact.

`curveNormalReading_not_surjective` uses the ACTUAL derivative and the actual
model dimensions of its tangent fibers: source finrank one, target finrank two.
A surjective linear map would imply `2 ≤ 1`. No derivative/rank conclusion is
hypothesized. In particular arbitrary tangent fibers are not identified by an
unproved equivalence.

The already proved manifold Sard theorem is applied to each real compact core;
the finite union of the actual bad-value sets is null. A genuine positive
normal ball supplies ONE value outside that union, regular for every curve.
If that parallel slice met a curve at any original point, that point would lie
in the actual preimage domain and its normal reading would equal the chosen
value. This would make its genuine derivative surjective, contradicting the
proved dimension obstruction. Curves outside O are covered by this argument:
any intersection point with the slice is necessarily inside O.

This adapts the previously accepted DS092 finite-common-value construction to
the real one-dimensional source. Existing normal tube/product and Sard facts
are reused. There is no new ODE proof or unproved Sard-null input.

## Actual ambient and original JointFamily consumers

`exists_actual_ambient_curve_avoiding_belt` consumes the SAME old T and the
already-proved real compact ambient dynamics. The endpoint on EVERY original
zero-sphere point is exactly the chosen curve-avoiding normal slice. It gives
true disjointness of the actual ambient image itself, the genuine compact
support core, exterior pointwise identity and joint C∞. No desired isotopy is
assumed.

`exists_actual_joint_curve_avoiding_belt` consumes an ORIGINAL JointFamily F,
its real selected native index-two chart, the SAME existing actual regular-band
smooth transport B and canonical `FullLevel U g t`, plus finitely many original
compact-one-dimensional smooth curve maps into that SAME level. The ONE chosen
normal parameter works for all of them. The SAME actual ambient endpoint takes
the ENTIRE old transported belt sphere to the actual parallel sphere and its
whole image avoids every original curve. Both physical ends are fixed
pointwise for ALL real times, with joint smoothness. The required original tube
interior geometry is discharged by the existing actual JointFamily producer;
no tube-interior/support-fixing conclusion is added as a hypothesis.

The selected chart-index equality is explicit original family geometry, not a
new intrinsic-index axiom. The existing index-aware real family producer can
supply that equality in matching intrinsic-index applications.

## Limits and next genuine consumer

This establishes the precise SAME-level avoidance input. It does not produce
an arbitrary original attaching-S1 parameterization/placement, put arbitrary
handles on one common level, shrink the NEXT original thick handle to miss the
moved sphere, or transport this belt across its next critical level. Those
compatibilities must still be proved using the actual moved sphere and original
next-handle data. No Whitney framing/disk/move, DET, signed intersection
cancellation, 2/3 cancellation, proper product or Poincare conclusion is made.

## Verification and provenance

Official Lean **4.35.0**: all three new mathematical sources and Audit exit0,
zero warnings; all **18 owned declarations** pass transitive standard-three
axiom and unsafe/partial/implementedBy/new-axiom checks. Exact successful
compiled bytes, commands and full printed terminal types are in
`verification.json`, `environment.json` and `build/Audit-001.log`.

Frozen reused dependencies are ambient proof7478865e6aca70062a1ad0fd0305243d04fddae6,
external DS092 dc97edbe98c82878e4eb90918ad1611ce33effb6, simultaneous ambient
proofd226e1289f9b157e65f3df757350b41cbada05c4, and their independent milestone
review571ef49bc347f67cdd30e58ce89dd996fc626de2. Those reused declarations are
not counted as new Codex work. No old mathematical source/cache was modified,
no reference library rebuilt, no public push or external model invocation made.
Author compilation is not independent acceptance or integration.
