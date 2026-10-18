# Actual local band with exact complete port faces

`formal435/Poincare4D/BoundaryPeriodicLocal.lean` constructs concrete real coordinate homeomorphisms, their actual local boundary chart restrictions, and a continuous closed local-arc family with exact whole-face formulas at both actual ports. No earlier proof source or aggregate is changed.

The input real coordinates are `(s,u,v)`. For the negative plumbing, the actual two-dimensional base homeomorphism is

```text
t=s+u/2,
sigma=(graph(t)-s+u/2)/2,
theta=(graph(t)+s+3u/2)/2.
```

Its explicit inverse first reads `t=theta-sigma`, then `u=theta+sigma-graph(t)`, and finally `s=t-u/2`. Both inverse identities and both continuous directions are proved using the already concrete continuous three-piece graph. For the positive plumbing the actual base homeomorphism is `(sigma,theta)=(-s,pi/2+u/2)`, with inverse `(-sigma,2theta-pi)`.

Put `epsilon=1` in the positive case and `epsilon=-1` in the negative case, and `c=pi` or zero respectively. The continuous cutoff is the literal clamped function

```text
f(sigma)=min(1,max(0,(gap/2-sigma)/gap)),   gap=R-r>0.
```

The actual three-dimensional phase change is

```text
theta1=theta+epsilon*f(sigma)*v,
theta2=-epsilon*theta+c+(1-f(sigma))*v.
```

The inverse reads `v=theta2+epsilon*theta1-c` and then `theta=theta1-epsilon*f(sigma)*v`, retaining `sigma`. Both inverse identities and joint continuity are proved. `localCoordinates` is the composition of these actual global real-three-space homeomorphisms. No smoothness or orientation-return premise is inserted.

On each explicit strict-radius, short-phase-window domain, this coordinate homeomorphism is composed with the actual unit-phase windows and `LocalPlumbingBoundary.boundaryChart`. It is an actual open embedding into the original whole-boundary topology. The exact physical reconstruction theorem and `boundaryChart_eq_closedBoundaryPoint` prove that this open chart is the restriction of the same actual closed physical map, retaining every transverse coordinate.

For the closed-arc consumer, `Transverse=Ioo(-gap,gap)×Real`: only `u` is bounded and `v` is arbitrary. `longitudinal` is the affine interval coordinate between the actual endpoints: `(-gap,gap)` in the positive case, and `(pi/2-gap,3pi/2+gap)` in the negative case. Throughout this whole interval the physical `sigma` lies in `[-gap,gap]`. In the negative case this is proved by the three genuine graph formulas, which give `sigma=pi/2-s`, `u/2`, or `3pi/2-s`; in the positive case it is `-s`.

The two actual radii are therefore between `r` and `R`, with one equal to `r`. Unit-phase norm identities prove membership in the actual closed crossing and in its physical boundary. Applying the original local-boundary map constructs

```lean
closedArcPoint negative : unitInterval → Transverse → BoundarySpace negative
```

with genuine joint continuity. In particular this construction includes both outer-radius port faces; it does not try to pass these faces through a strict-radius local chart.

`endPort negative side u v` is an actual element of the existing marked solid torus. Its exact canonical coordinates are

```text
base:   iR * exp(+iu/2) left,   iR * exp(-iu/2) right;
normal angle: pi/2-epsilon*u/2+v left,
              pi/2+epsilon*u/2+v right.
```

These formulas hold for all real `v`. `coordinates_left/right` and `physical_left/right` prove the full physical end formulas. The negative right physical phases differ by a full period from the negatives of the canonical end phases; the actual exponential periodicity and actual complex conjugation prove their equality. The right face uses the original signed swap.

`closedArcPoint_zero/one` identify both actual boundary faces with the original local-port inclusions at these whole torus faces. `closedArcPoint_zero_outside/one_outside` give the same faces through the actual outside-port inclusions, using the proved global gluing coherence. No agreement only on a zero section is substituted for these full transverse equalities.

The module does not prove whole closed-family injectivity, zero-section injectivity, a periodic global disk product, a solid-torus embedding, a return-map trivialization, or a zero-framing comparison. The core-injectivity obligation is being handled separately rather than inserted as a field or inferred from the local charts.

Lean 4.35.0-rc3 built the frozen module with 3428 jobs, zero warnings and zero errors. All 69 public declarations, including the continuity declarations carrying attributes, were queried for axioms and use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or additional axiom occurs. SHA256: `bf7e4bbfb8f2210d6fc01ee01c042d1ee06f63de48f915bac455e338fc3b9206`.

Exact commands, logs, all queries, and unchanged before/after hashes of this source and five frozen geometric dependencies are recorded in `build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log`. The proof source is frozen.
