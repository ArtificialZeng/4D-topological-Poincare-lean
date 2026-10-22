# Relative Euler excision: exact next proof for root

**SPECIFICATION / REUSE DIAGNOSIS ONLY. No new mathematical theorem or compilation is claimed.** The fastest faithful root task is a scalar bottom-supported winding excision lemma, followed by the actual old/new native-coordinate identification. It can consume C1's future smooth relative coordinates and C4's now-sealed native transition without duplicating either producer. The original `prescribedRelativeEulerTarget` at `334510421` remains unchanged and unproved by this packet.

## The integer chain to prove

Write `c = D.integer.loop`, `c' = D'.loop`, and define the literal nonzero complex ratio `r(u)=c'(u)/c(u)`. The existing multiplication theorem gives

```
wind(c') - wind(c) = wind(r).
```

Let R be the literal rectangle `[0,1] × [0,2]`, with center `q₀=(τ,1/4)`, and let `bτ : Circle ≃ₜ frontier R` be the existing actual radial boundary homeomorphism. At the SAME selected source point `sourcePoint τ ε q`, define:

```
A(q) = old diskCoordinates of [chart_* at affine(baseline q) (ε e1)],
B(q) = nativeReading G D' q e1,
ρ(q) = B(q) / A(q)                      (q on frontier R),
ℓ(u) = ρ(u,0)                          (u in [0,1]).
```

All tangent-base transports in A are literal old baseline point equalities from `G.old_germ`. A is a continuous NONZERO function on the entire rectangle: the old derivative range is the chart image of `span(e0,e2)` by the actual open baseline germ, ε>0, and the invertible source derivative; e1 is independent of that plane. Thus its true quotient class, and its invertible real coordinate reading, are nonzero. This small baseline-reading lemma still needs proof; do not supply its nonvanishing as an unexplained success premise in the final native consumer.

B need not be nonzero inside R: its actual isolated zero is q₀. On the frontier, C4's genuine transition and the whole model zero theorem give nonvanishing. On the other three sides, the patch is the baseline on an open germ and `RelativeCoordinateAgreement` gives B=A. These are u=0, u=1 and v=2, exactly excluded by `relativePatchInterior`; use the real support margins u<1/4, u>3/4 or v>1. Consequently ρ=1 on the three sides and ℓ(0)=ℓ(1)=1.

On the inserted physical bottom, the old and new prescribed loop readings both equal the corresponding A or B multiplied by the SAME nonzero real scalar `theta.sign/ε`. This follows from `G.bottom_lift`, real linearity, `theta.sign_unit` and ε>0. Their ratio is therefore exactly ℓ, without requiring complex-linearity or replacing the prescribed section. Outside that bottom interval, `G.outside_germ`, `G.boundary_value`, the SAME `circleFrontier`, `D.sigma_value`, and `RelativeCoordinateAgreement` give r=1.

The desired chain is then

```
wind(c') - wind(c)
 = wind(r)
 = -wind(ρ ∘ bτ)
 = -(wind(B ∘ bτ) - wind(A ∘ bτ))
 = -orientationSign(L(q₀)) * modelIndex(sg).
```

A extends nonvanishingly across the rectangle, so `wind(A ∘ bτ)=0` by its literal convex contraction. For B, contract only the actual invertible L(q) to L(q₀), while keeping the boundary model reading fixed. Every intermediate value remains nonzero. Then reuse `linearWindingNaturalityTarget_holds` and the SAME-τ model index. No global group-ring, zero-framing or cancellation statement is part of this chain.

## Root's smallest standalone target

Use the following Lean-shaped signature as the raw scalar leaf. It is a specification, **not a compiled `.lean` file**. `Punctured`, `integerWinding`, `circleTime`, `RectangleRadialExcision.rectangle/boundaryPoint`, and `Set.projIcc` are existing APIs. `oneP` abbreviates `⟨(1:ℂ),one_ne_zero⟩`. No lift, homotopy or desired index is supplied.

```lean
-- namespace proposed: Poincare4D.ActualRelativeEulerExcision
∀ (τ ε : ℝ), 0 < τ → τ < 1 → 0 < ε →
  0 < 1/2 - ε*τ → 1/2 + ε*(1-τ) < 1 →
  ∀ (b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle),
    (∀ z, (b z).val = RectangleRadialExcision.boundaryPoint τ z) →
  ∀ (ell : C(unitInterval,Punctured))
    (rho : C(frontier RectangleRadialExcision.rectangle,Punctured))
    (c : C(Circle,Punctured)),
    ell 0 = oneP → ell 1 = oneP →
    (∀ q : frontier RectangleRadialExcision.rectangle,
      ∀ hq : q.val.re ∈ Set.Icc (0:ℝ) 1,
        q.val.im = 0 → rho q = ell ⟨q.val.re,hq⟩) →
    (∀ q : frontier RectangleRadialExcision.rectangle,
      q.val.re = 0 ∨ q.val.re = 1 ∨ q.val.im = 2 → rho q = oneP) →
    (∀ z : Circle, 0 ≤ z.val.im →
      c z = ell (Set.projIcc 0 1 zero_le_one
        (((circleTime z : ℝ)-1/2)/ε+τ))) →
    (∀ z : Circle, z.val.im ≤ 0 → c z = oneP) →
    integerWinding c = -integerWinding (rho.comp b.toContinuousMap)
```

The b input is an already proved explicit radial supplier, pinned by its pointwise formula. It is not an arbitrary orientation assumption. The pointwise c/rho/ell hypotheses are the geometric trace obligations to prove for the actual native readings above; the scalar theorem does not assume a homotopy or winding conclusion. The original final consumer must still produce these traces from G and actual coordinates.

The strict bottom time bounds are genuine consequences to export from fitting: `t₀=1/2-ετ`, `t₁=1/2+ε(1-τ)` lie in (0,1), using the image in `lowerRibbonSource '' edgeMiddleOpen ...` and the actual inverse. They are not new hypotheses of the final native target. Full rectangle fitting also shows that its positive-v points lie in the lens interior. This proves that the physical upper frontier is outside the relative patch, including vertices.

## Two explicit argument lifts: no arccos or new concatenation library

Let `z(t)=circleParameter (t : Turns)` for t∈I. Produce a real argument α of the interval path ℓ, using `AddCircle.isCoveringMap_coe (1:ℝ)` and `IsCoveringMap.liftPath` on `circleParameter.symm ∘ phase ∘ ℓ`. The initial lift can be chosen by quotient surjectivity exactly as in `CircleLiftWinding.lean`; no winding/desired lift is a raw input. The endpoint phases are both 1 because ℓ(0)=ℓ(1)=1.

**Rectangle loop.** On 0≤t≤1/2, Im z(t)≥0. The actual radial formula has height `1/4 + radius τ z * Im z ≥ 1/4`, so it cannot be on the bottom. Frontier classification puts it on one of the other three sides, where ρ=1. On 1/2≤t≤1, its height is ≤1/4<2; it cannot be on the top. It is either bottom, where ρ=ℓ(real coordinate), or a vertical side, where the same identity follows from ℓ(0)=ℓ(1)=1. Let `x(t)=Re (bτ(z(t)))`, regarded as an element of I via closed rectangle membership. Define the real argument

```
α_rect(t) = α(0)       for t ≤ 1/2,
            α(x(t))   for t ≥ 1/2.
```

The radial formula and frontier membership give `x(1/2)=0`, `x(1)=1`: at z=-1 and z=1 the height is 1/4, so only the left or right side is possible; positive radius and 0<τ<1 choose the correct side. The two pieces agree at 1/2. Hence α_rect is continuous and its displacement is α(1)-α(0).

**Original whole ratio.** `BoundaryComparison` sends the upper unit semicircle to the physical LOWER lens edge, at exactly `circleTime(z)=(Re z+1)/2`. Thus its time goes from 1 to 0 on the first half. Set

```
k(t) = projIcc 0 1 (((circleTime(z(t)):ℝ)-1/2)/ε+τ).
α_whole(t) = α(k(t))   for t ≤ 1/2,
             α(0)     for t ≥ 1/2.
```

The strict original time bounds give k(0)=1 and k(1/2)=0. The second half is the unchanged physical upper frontier. The pieces agree at 1/2, give a genuine argument of r, and have displacement α(0)-α(1). `realArgument_independent` and `realArgument_endpoint` now prove the exact minus sign by cancellation of 2π. No monotonicity theorem for b, angle branches, global orientation of e, or arbitrary circle reparameterization theorem is needed.

Use closed-half-interval pasting (or `Continuous.piecewise` with equality on their common boundary) for these real functions. Existing `continuous_projIcc`, covering path lifts and elementary sin-sign facts suffice. DS211 `sourceReversalTarget_holds` at `1a1d149b0` is a valid reusable source-reversal theorem, but it alone does not identify the physical loop with a reversed rectangle loop. The above explicit lifts prove precisely that missing original-parameter comparison. They may make a direct call to DS211 unnecessary; do not disguise target conjugation as source reversal.

## SAME τ and literal R: an actual witness trap

`twistWholeBoundaryIndexTarget_holds` at `8ff17a806` returns **existentially selected τ, Rminus and Rplus**. The prescribed target uses the τ already in G and literal `modelReading`, whose negative branch is `ActualWholePatchQuotient.globalReading`. Applying the existential theorem and silently identifying its arbitrary returned R with this fixed reading is invalid.

The shortest faithful adapter is small, with all substantive proofs already present:

1. `EndpointFlatTwistStrip.crossing_parameter` (`codex/.../actual_endpoint_flat_twist_strip/source/FlatScalar.lean:51`) provides the unique solution of `flatTime u=1/4`. Apply its uniqueness to `G.tau_flat` to obtain uniqueness at the SAME τ.
2. Assemble `WholeCoordinates τ globalReading` from the exact tuple already in `WholePatchMain.lean:11–20`: `globalReading_continuous`, actual kernel/surjectivity/quotient equivalence, `center_normalization`, `global_section_zero`, actual transition, and `global_local_loops`. Do not merely obtain an unspecified existential R.
3. Reuse the existing short radial-excision composition in `WholeBoundaryIndexCore.lean:30–68` with this fixed tuple. `scalarInput_produced` is unconditional in `WholeBoundaryIndexFinal.lean:12` and works for this τ. The positive branch follows from `mirroredReading_e1` and genuine target-conjugation winding. This yields the SAME bτ and literal model readings with index −1/+1.
4. C4's L is defined against these literal readings. Contract it by `q_t=(1-t)q+t*q₀`, inside the convex rectangle. This is the existing `DiskTransitionHomotopy` proof pattern applied to the rectangle; no determinant-sign constancy lemma is needed because the actual invertible transition is directly homotoped to its center value.

## The smooth relative-coordinate issue is real

`ActualIntegerFramingData.coordinates` has type `SmoothNormalCoordinateData`; `coordinate_restrict` binds `diskCoordinates` to its actual smooth global coordinates. `SmoothNormalCoordinateData` requires an open regular room, genuine C∞ native frame sections on that room, the literal quotient basis, and smooth forward AND inverse coordinates. Replacing just `diskCoordinates` by a continuous gauge composed with a three-side retraction does not meet these fields.

The faithful route for C1 is a **relative smooth GL(2,R) extension**, keeping the old target intact:

- Let K be the compact unchanged subset of complexLens (the complement of the relative patch, relative to lens). `G.outside_germ` gives an OPEN neighborhood of K on which the two disks really agree. Restrict the two existing smooth coordinate rooms to that neighborhood. Their literal quotient-coordinate change is a smooth GL-valued map M there; use actual native quotient charts, not an assumed globally continuous Euclidean tangent identification.
- The genuine lens-complement retraction gives a continuous GL-valued extension on lens agreeing with M on K. This is topological input only. Root reports the separate retraction sealed at `7cad73ad` / ALL33; this packet does not re-review that proof or treat it as smooth.
- Obtain an extension smooth near K before global smoothing: because M is defined smoothly on an open neighborhood and the continuous extension agrees on compact K, shrink to a neighborhood where they are uniformly close. Blend their matrix values there with a cutoff, using a quantitative distance from the continuous compact GL image to singular matrices. Do not invoke convexity of GL. This produces a continuous gauge equal to M on a smaller open neighborhood of K.
- Extend its finitely many matrix entries off the closed lens (Tietze, then shrink an open neighborhood to retain invertibility), approximate by a smooth matrix map, and use a smooth cutoff equal to one near K to retain M EXACTLY. Uniform approximation below the same singular-matrix clearance makes the final blend invertible on lens; openness permits a regular-room shrink.
- Rebuild the actual smooth frame/basis using the inverse matrix as appropriate, and the existing smooth basis-coordinate forward/inverse lemmas; then rebuild the normal integer data. This preserves `coordinate_restrict` and gives the required exact relative agreement.

Available analytic pieces include `exists_smooth_section_coordinate_approx` for finite-dimensional coordinate data (the matrix bundle here is a genuine fixed trivial bundle), smooth cutoffs from `exists_contDiff_support_eq_eq_one_iff`, and the native frame-to-smooth-coordinate lemmas in `SmoothBasisCoordinates.lean`. These are ingredients, not an already proved relative GL extension theorem. The missing finite smoothing/extension assembly belongs to C1; root can prove the scalar excision leaf independently now. The fixed-τ native boundary-index composition is the nonoverlapping C4 continuation specified in `C4_NEXT_TASK.md`. A continuous retraction alone, or a nonexistent smooth retraction onto a cornered closed complement, must not be labeled the original matching producer.

## Exact source/API reuse and remaining leaves

| Existing source/API | Precise use | Remaining adaptation |
| --- | --- | --- |
| `WholeBoundarySectionConsumers.lean:34–91`, `WholeCollarTarget.lean:95` | SAME e, literal branch/time comparison and actual circleFrontier | Extract upper/lower pointwise equations, retain vertices |
| `LoopMultiplication.lean:32` | `integerWinding_loopProduct` | Define ratio/inverse loop; inverse winding follows by product=constant 1 |
| `PuncturedWinding.lean:40–84` | `realArgument_phase`, `realArgument_independent`, `realArgument_endpoint` | Interval-path argument lift and the two explicit pasted arguments |
| Mathlib `Topology/Homotopy/Lifting.lean:255–259` | `liftPath`, `liftPath_lifts`, `liftPath_zero` | Apply to phase of ℓ, no new covering theorem |
| `RadialHomeomorph.lean:45`, `WholeBoundaryIndexFinal.lean:12` | Exact bτ and unconditional scalar input | Frontier side classification and endpoint x-values |
| `FramingNaturalityConsumer.lean:64` / `LinearWindingNaturality.lean` | Actual constant real-linear sign factor | Contract C4's variable L inside SAME rectangle |
| `OriginalGermTarget.lean:30`, `FittingTarget.lean:50` | Old open baseline germ, positive ε, full rectangle source bounds | Nonzero old A reading, three-side equality and bottom time bounds |
| C4 `TransitionTarget.lean:65–83`, `TransitionFinal.lean:35` at `cb7baa143` | Actual continuous invertible transition for any genuine linear quotient coordinates | Use the sealed actual supplier; no new audit of its ALL92 is claimed here |

Remaining proof leaves: root owns (1) scalar bottom-supported excision, (2) continuous old baseline reading A and literal ratio trace identities, and (3) native integer assembly using actual C1/C4 outputs. The proposed C4 continuation owns the fixed-τ/globalReading model adapter plus native variable-GL perimeter-index theorem, as detailed in C4_NEXT_TASK.md. No new geometry or successful-index assumption belongs in the final raw statement. The existing `RelativeTwistGeometry` itself still has substantial genuine insertion/quotient/incidence fields to produce; excision does not discharge them or identify the transported section with a future generalized geometric collar.

No compilation, old-module audit, whole-library search/rebuild, or foreign source edit was performed. `SOURCE_PINS.json` binds the named interfaces read, including the now-sealed C4 transition target/final/selected original consumer. The existing C4 target was initially read live; its observed bytes were checked against the sealed commit below. This is an executable proof plan with explicit missing leaves, not proof closure or an original Freedman semantic certification.
