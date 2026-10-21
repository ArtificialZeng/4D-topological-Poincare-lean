# Producer2: actual transit times from finite-time avoidance

AUTHOR-COMPILED CANDIDATE, using the existing true SourceData/Transit and
existing inverse-profile calibrated function. No original source, caller or
architecture was changed. Original full Freedman theorem remains incomplete.

## Exact usable interface

Namespace `Poincare4D.NativeAvoidingTransit`; import `NativeAvoidingTransit`.
The ambient model is the SAME arbitrary corner model
`I : ModelWithCorners ℝ (Fin n → ℝ) H`, on a Hausdorff smooth manifold M.
`T : NativeCancelTimeCalculus.Transit c`, `c : SourceData I f a b`.

```lean
chosen_times_of_finite_avoidance T A hunit hx_band havoid :
  T.τ₀ x = f x-a ∧ T.τ₁ x = b-f x

calibrated_eq_of_finite_avoidance T A hunit havoid :
  NativeRelativeCancelTransit.calibrated T x = f x
```

The exact assumptions are:

```lean
hunit : ∀ z, f z ∈ Icc a b → z ∉ A →
  dfV I f T.cancellationField z = -1
hx_band : f x ∈ Icc a b  -- only the times theorem
havoid : ∀ t ∈ Icc (-(b-a)) (b-a), T.cancellationFlow t x ∉ A
```

The actual chosen times are the existing `Classical.choose` τ₀ and τ₁;
they have not been replaced by invented time functions. The calibrated point
result needs no initial height-band premise; outside the open strip it uses
the existing exact outside-strip identity.

There is NO global antitone hypothesis, global Boundaryless instance,
interiority premise, successful-hit/time/stay certificate, or claimed
closedness/compactness of A. SourceData's original c.lt supplies b-a>0.
The original SourceData/Transit carries smooth f, actual integral curves,
trapping and actual first hits; these are the existing inputs requested by
the task, not newly assumed geometric success certificates.

## Noncircular proof

1. Before and at the actual first lower hit, its original strict-first-hit
   clause gives f≥a and the existing forward upper trapping gives f≤b.
2. Before and at the actual first upper hit, its original strict-first-hit
   clause gives f≤b and the existing backward lower trapping gives f≥a.
3. On a forward orbit segment whose height is in the strip and which avoids
   A, apply the existing true `f_eq_sub_of_integralCurve_on_set` to the actual
   field and curve. The height is exactly f(x)-t.
4. Backward integration rebases the SAME flow at Φ(-t,x) and integrates
   forward for t. Φ(u,Φ(-t,x))=Φ(-(t-u),x) transfers the original negative
   segment, strip membership and avoidance. No negative-field or inverse
   existence certificate is assumed.
5. If the actual τ₀ exceeded L=b-a, steps1+3 integrate over [0,L] and give
   f(Φ(L,x))=f(x)-L≤a, contradicting the first-hit strictness at L. Hence
   τ₀≤L. The corresponding backward argument gives f(Φ(-L,x))=f(x)+L≥b,
   contradicting first-upper-hit strictness, so τ₁≤L.
6. Now the originally supplied finite-window avoidance covers the entire
   intervals up to each actual hit. Integrating to those actual hits gives
   τ₀=f(x)-a and τ₁=b-f(x).
7. Apply C1's EXISTING `calibrated_eq_of_times` for inside-strip points; the
   existing `calibrated_of_notMem` handles the other points.

The helper integration hypotheses are explicit temporary segment facts
proved from Transit for the main consumer. They are not left as additional
raw hypotheses. No hit-time bound is used to prove itself.

## Exact raw consumers and limitations

Frozen `avoidingTransitTimesTarget` and
`avoidingTransitCalibrationTarget` were compiled before the main proof.
NativeAvoidingTransitConsumers prints/checks both raw target consumers and
the expanded pointwise calibrated-equality statement. It exposes the original
corner model and only the rate/finite-window conditions above.

Other authors still own the continuous compact-time tube construction, the
actual native interior bad set, its unit-rate complement and the actual
chosen native Transit constructor. This packet proves Producer2 only; it
neither asserts those native hypotheses without proof nor claims the final
open end neighborhood, global normalization, Whitney/DET or full theorem.
It is immediately usable as an author-compiled dependency for their assembly.

## Sources and reuse

- Shared task contract:
  `integration/coord/lead/tasks/CX-DESKTOP-NATIVE-END-NEIGHBORHOOD/TASK.md`
  (leader-reported commit4d2693d8f).
- Existing `NativeCancelTimeCalculus.SourceData`, `Transit`, τ₀/τ₁_spec,
  original forward/backward trapping and actual integral curves.
- Existing `DifferentialGeometry.Analysis.ODE.f_eq_sub_of_integralCurve_on_set`
  in reference Analysis/ODE/Flow/IntegralCurveTransport.lean:226 onward:
  real scalar integration along a given actual manifold integral curve.
- Existing C1 `NativeRelativeCancelTransit.calibrated_eq_of_times` and
  `calibrated_of_notMem`. No second scalar inverse was built.

## Actual validation

Run from this scope, in order:

```sh
python3 environment/build.py NativeAvoidingTransitTarget
python3 environment/build.py NativeAvoidingTransit
python3 environment/build.py NativeAvoidingTransitConsumers
python3 environment/build.py AuditAvoidingTransit
python3 environment/verify.py
```

Official pinned Lean4.35.0; dependencies read-only. Actual error attempts
are preserved (lexical <=s collision, explicit section-parameter/documentation
placement); no sorry/admit was used to close a proof. The accepted main
attempt003 compiles with zero warnings and printed std3 dependencies.
The generic accepted frozen Target002 renames unused premise binders with
underscores, preserving the same proposition rather than disabling a linter.
The all-owned gate uses one full provenance-based census, including private
and generated declarations, transitive axioms and safety status.

Only this exclusive scope received writes. No Git, new model, compiler-cache
rebuild outside this scope, account/provider change or other author edit.
Parent owns commits, formal shared handoff and milestone semantic review.
