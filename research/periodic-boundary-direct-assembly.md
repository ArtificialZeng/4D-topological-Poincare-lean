# Direct periodic boundary family: geometry and checked Lean interfaces

This document began as a read-only review with one small standalone Lean probe in `research/PeriodicBoundaryGluingProbe.lean`. The original review did not modify frozen project sources. The implementation update below records the later actual proof, without assuming local injectivity, a periodic tubular neighborhood or a framing.

## Completed implementation update

The direct route is now implemented in fifteen new frozen modules and integrated with the previous 99. The unified Lean 4.35.0-rc3 build checks 114 local modules, 4435 jobs, zero warnings; all 2054 axiom queries use only the standard three axioms. `research/build435/main-verification.json` records stable proof hashes, the clean reference sources, and the original target/submission flags remaining false.

The actual full-face periodic family is `BoundaryPeriodicFamily.periodicFamily`. Its core is actually injective (`BoundaryPeriodicCore`) and generates the whole plumbing (`BoundaryPeriodicGenerator`). Local/outside actual inverse charts and `BoundaryPeriodicInteriorInjectivity` prove open inverses on both open parameter arcs. `BoundaryPeriodicPortInverse` implements actual whole-face first-jet matching and the continuous piecewise derivative field. Its planar strict inverse-function theorem and explicit continuous normal-phase shear give an actual three-dimensional seam open embedding. `BoundaryPeriodicSeamSource` and `BoundaryPeriodicSeamInjectivity` prove the full transverse comparison to the same periodic family, including the quotient circle endpoints.

`BoundaryPeriodicTube.core_mem_inverseLocus` covers every actual circle point with these proved inverses. It then actually applies compact-core injectivity expansion and the tube lemma, chooses a positive complex closed disk in the transverse coordinate image, and constructs `tube`. `isClosedEmbedding_tube`, `isOpenEmbedding_interiorTube`, `core_mem_range_interiorTube` and `tube_center` prove the closed solid torus, its open interior image, coverage of the whole core, and exact center identification. The open transverse strip is not assigned a proper-space instance: compactness is that of the actual complex closed disk. The final theorem has no local-inverse, injectivity or generation premise.

Every new module has a fresh independent semantic/kernel audit. The final report is `research/boundary-periodic-tube-semantic-audit.md`. The rest of this document retains the original derivation and API study. Statements below about a then-missing concrete derivative or tube constructor describe that earlier study; those obligations have now been discharged by the named modules. Required zero-framing comparison, genuine four-dimensional recursive stages and the original four-dimensional recognition theorem remain unproved.

## Actual Bezier Jacobian

For the stated family let `R=L=1/4`, `K=4`, `zL(u)=iR exp(iu/2)`, `zR(u)=iR exp(-iu/2)`, with control points

`P0=1+zL`, `P1=1+(1+L/R)zL`, `P2=-1+(1+L/R)zR`, `P3=-1+zR`.

Subtract `i K u t^2(1-t)^2` from the cubic Bezier base. At `u=0`,

- `x(t)=1-6t^2+4t^3`, `y(t)=R+3L t(1-t)`;
- `x_t=-12t(1-t)`, `y_t=3L(1-2t)`;
- `x_u=(R/2)(2t-1)(1+5t(1-t))`, `y_u=-K t^2(1-t)^2`.

Consequently

`det D_(t,u) base = 12K t^3(1-t)^3 + (3LR/2)(2t-1)^2(1+5t(1-t))`.

This is strictly positive throughout `[0,1]`: away from `t=1/2` the second summand is positive; at the midpoint the first is positive. For the actual constants the endpoint values are `3/32`, and the midpoint value is `3/4`. Without the K correction, the midpoint transverse derivative vanishes. Positive K suffices for this central Jacobian calculation; a small transverse radius must still be chosen from actual geometric membership estimates.

The standalone Lean probe proves the actual rational-coefficient polynomial identity and its positivity on `[0,1]`. A separate Sympy expansion gave residual zero. The probe does not pretend to identify these expressions with the actual map's Frechet derivative: that differentiation and the actual CLM/matrix connection remain for the concrete module.

## Full-face first jets and the orientation of closing

The radial control points give `B_t(0,u)=(3L/R)zL(u)` and `B_t(1,u)=-(3L/R)zR(u)` for every u. The K correction has zero value and zero t derivative at both ends. Thus the endpoint base derivatives are genuinely radial for all transverse parameters, not only at u zero.

A linear interpolation of the normal angle would have endpoint longitudinal derivative proportional to u and would not match a local band whose phase is longitudinally constant near the ports. The selected cubic weight `h(t)=3t^2-2t^3` fixes this: `h(0)=0`, `h(1)=1`, and both endpoint derivatives vanish. This must be used in the actual whole-face derivative proof, together with the local band's actual constant-phase endpoint neighborhoods.

The proposed global direction is local left-to-right, then Bezier right-to-left. If the local band's affine parameter has radial speed magnitude `DeltaS>0`, choose the local interval fraction `lambda=DeltaS/(DeltaS+3L)`. At the right join the local radial speed is `+DeltaS/lambda`, while reversed Bezier contributes `-(-3L)/(1-lambda)`. At the left closing join both are negative. Thus the same ratio matches both endpoints; reversal does not create an opposite sign at one port. The u and v derivatives match by the actual face formulas; v has coefficient one in the normal angle.

It is not necessary to change the global circle parametrization solely to equalize speeds. Around each join, an actual source longitudinal homeomorphism can be piecewise linear with different positive slopes on the two sides. Matching the radial speeds after this local source change suffices for local injectivity and local openness of the original map. The equality of the face maps and all relevant first derivatives must still be proved for every small `(u,v)`.

## A concrete compilable seam proof path

1. Use the already proved actual `GlobalPlumbingBoundarySeam.boundarySeamChart` and the actual normal `radiusWindow` as a fixed target coordinate chart near a port. Use ordinary complex Cartesian base coordinates and a short real normal-angle coordinate. Do not differentiate through the nonsmooth L-corner straightener from `BoundaryPortFlowbox`.
2. Write both actual family branches in these coordinates. The local branch is an affine radius times an exponential phase; the outside branch is the explicit Bezier polynomial with exponential endpoint phases and the cubic normal-angle weight. These formula branches extend smoothly to real parameters near the seam. Prove actual equality to the quotient-space family on the corresponding half-neighborhoods.
3. At the shared face prove equal values and equal full CLMs after the chosen longitudinal rescaling. This includes transverse columns and longitudinal angle derivatives, not just radial speed at `(u,v)=(0,0)`.
4. For the actual piecewise coordinate map, the checked probe `hasFDerivAt_piecewise_shared_jet` derives `HasFDerivAt` from the two actual branch derivatives and shared first jet. Its proof uses `HasFDerivWithinAt.congr` on a partition and its complement, then `HasFDerivWithinAt.union` and `hasFDerivWithinAt_univ`. Closed-halfspace differentiation needs no extra smooth-gluing oracle.
5. Away from the face use actual eventual equality to the smooth branch (`HasFDerivAt.congr_of_eventuallyEq`). Paste the derivative fields with `Continuous.piecewise` from `Mathlib/Topology/Piecewise.lean`; its exact inputs are equality of the fields on the frontier and continuity of both branch fields (or the continuous-on closures variant `continuous_piecewise`). For a local formula this can be done on a proved open neighborhood. Matching only the derivative at one face point would not justify this entire C1-field argument.
6. `Mathlib/Analysis/Calculus/MeanValue.lean`, `hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`, takes eventual `HasFDerivAt f (D y) y` and `ContinuousAt D x`, and produces the actual strict derivative. The probe checks this exact interface.
7. At the central seam point the actual full Jacobian is invertible: the normal-angle v column is one, and the planar determinant is the nonzero radial/angular endpoint determinant, multiplied by the nonzero longitudinal scale. Build the actual `ContinuousLinearEquiv` from its bijective CLM.
8. `HasStrictFDerivAt.toOpenPartialHomeomorph` in `Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean` requires this actual strict derivative and completeness of the finite-dimensional source. It returns an actual partial homeomorphism with the original function as `toFun` and the point in its open source. The probe `local_injective_of_strict` derives a genuine open neighborhood on which the function is injective; the same partial homeomorphism gives local openness. Compose with the actual target seam chart and undo the actual source reparametrization.

This proves local injectivity rather than accepting it as a constructor field. No specialized ready-made strict-derivative `piecewise` theorem was found; the within-derivative union plus continuous derivative field route is already supported by the actual interfaces and checked probe.

## C0 alternative and later global compactness

`DifferentialGeometry/Topology/InvarianceOfDomainManifold.lean` provides `isOpenMap_of_continuous_injective` for actual charted manifolds of the same finite-dimensional Euclidean model, and Euclidean open-image variants. It can replace calculus for openness only after an actual local injectivity proof. Continuity, exact face coherence, or generation of the central circle alone does not supply that injectivity.

After the actual family descends for all transverse parameters to a single jointly continuous map on a neighborhood of `circle × {0}`, local seam embeddings are only one part of the input. One must also prove local embeddings along both open bands and injectivity of the actual central circle. A degree-plus/minus-one coordinate calculation proves generator status and cannot replace this separate injectivity obligation. Then `Set.InjOn.exists_isOpen_superset` and a tube lemma can shrink to a uniform disk domain. The final periodic map and its full overlap equalities must exist before these compactness consumers apply.

A resulting product tube still does not determine zero framing: that remains an actual comparison with a specified geometric push-off or longitude.

Probe verification: Lean 4.35.0-rc3 direct check exited zero with an empty diagnostic log, `research/periodic_boundary_gluing_probe.log`. The probe is isolated research material, not a new project module or an assertion that the final seam map is already constructed.
