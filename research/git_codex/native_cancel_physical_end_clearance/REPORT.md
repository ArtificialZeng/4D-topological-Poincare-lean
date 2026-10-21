# Actual physical-end trajectory and relative modification bridge

AUTHOR-COMPILED CANDIDATE. Original full Freedman theorem is not proved.
The existing raw modification theorem is unchanged and does not claim to fix
g on physical ends inside the strip.

## New proved results

Namespace `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds`:

1. `nativeGivenFlowPhysicalEndAgreementTarget_holds`: exact frozen raw target,
   original C/K/D/F and SAME supplied Φ; no extra end-clearance/preservation
   certificate, Good or successful-trajectory assumption.
2. `given_flow_eq_old_on_physical_ends`: for arbitrary actual field Parameters
   k, the same Φ equals old `F.flow` at every real time on both literal faces.
3. `given_flow_physical_ends_iff`: actual Φ preserves BOTH physical-end
   predicates, including the converse obtained using Φ's inverse flow.
4. `physical_end_mem_unitRegion`: an actual physical-end point in g's original
   closed height strip avoids every actual Euclidean Morse-chart ball. This
   reuses the genuine invariance-of-domain interiority producer.
5. `dfV_eq_neg_one_on_physical_ends`: the new field has actual g-rate −1 there.
6. `given_flow_height_exact_on_physical_end`: if a forward end trajectory's
   initial and final heights are in [a,b], g(Φ t x)=g(x)−t. The intermediate
   strip stay is proved from old-flow antitonicity, not supplied as a premise.
7. `bottom_hit_time_on_physical_end` and `top_hit_time_on_physical_end`: actual
   forward lower hit time is g(x)−a; actual backward upper hit time is b−g(x).
8. `transit_modified_height_on_physical_ends`: for an existing `Transit c` and
   literal identity `T.cancellationField=k.field`, its actual T.g on the ends
   is `endHeightProfile a b c.η₀ (g x)`. The Core's constructed T has that
   identity by rfl. This is a genuine direct consumer of the existing g
   construction, not an assumed desired end-fixing certificate.

The exact raw consumer is in NativeCancelPhysicalEndsConsumer.lean. Its
printed type records all quantifiers on the original W, k and arbitrary Φ.
No architecture or existing mathematical source was changed.

## Existing geometry reused, not counted as new

Bounded inspected scopes: native_normal_chart_interior,
native_cancel_field_assembly, native_relative_critical_swap,
native_end_pair_boundary_preservation. Expansion followed concrete imports
NativeMiddleField and NativeCancelMiddleTube only.

- `NormalChartInterior.morseNormalChart_ball_interior`: every actual original
  Morse chart's entire Rprime ball is in the native manifold interior, proved
  by finite-dimensional invariance of domain. No Boundaryless assumption.
- `NativeCancelFieldAssembly.Parameters.carrier_interior` already proves the
  whole literal assembled carrier is interior; this is not a missing field.
- `Parameters.field_eq_old_on_ends` already proves pointwise field agreement.
- `NativeMiddleField.Parameters.carrier_interior` is genuinely proved from
  `CancelMiddleTube.closedFlowTube_interior`, and its physical-end disjointness
  follows the old F's actual end invariance. No desired clearance assumption
  is hidden in the raw MiddleField.Parameters structure.
- `RelativeGradientFlow.ends` is provided by the existing actual native
  complete-flow producer, with native tangency derived from OriginalMorseData.
- `CappedBoundary.boundary_eq_ends` identifies the literal bottom/top union
  with the native boundary. This is the exact boundary/interior test used.

The new trajectory proof makes the old end orbit an actual integral curve of
k.field by the already proved field agreement and F.ends, then invokes native
C1 uniqueness. It does not substitute a different flow or manifold.

## Important precise limitation discovered and formally checked

The EXISTING interpolation does NOT preserve unmodified total travel time:

```lean
existing_interpolation_unmodified_time_example :
  Interp.interpolation 10 1 7 3 = (17:ℝ)/5

existing_interpolation_not_identity_on_unmodified_time :
  (7:ℝ)+3=10 ∧ Interp.interpolation 10 1 7 3 ≠ 3
```

Both inputs exceed the collar cutoff; the interpolation's actual bridge is
1+(10−2)*3/10=17/5. Consequently, knowing τ₀=g−a and τ₁=b−g does NOT imply
that the particular existing T.g equals g on ends inside the strip. This
numeric fact does not contradict the raw modification target, which never
included such a clause. No refutation of Freedman's theorem is claimed.

The precise positive consumer is the proved common-profile identity:

```lean
T.g x = endHeightProfile a b c.η₀ (g x)
```

Possible next route, NOT proved here: construct a global increasing smooth
inverse of that common scalar profile and postcompose T.g with it. Existing
interpolationLineDeriv_neg suggests strict positivity of the scalar profile
on the interval; the profile is identity on collars/outside the interval.
A verified scalar inverse plus smooth composition/no-critical-point lemmas
would restore g exactly on both ends. Parent owns route choice and the
strengthened relative final. No such inverse or final conclusion is assumed.

## Reproduction and gates

From this scope run in order:

```sh
python3 environment/build.py NativeCancelPhysicalEndsTarget
python3 environment/build.py NativeCancelPhysicalEnds
python3 environment/build.py NativeCancelEndHeights
python3 environment/build.py NativeCancelInterpolationEndDefect
python3 environment/build.py NativeCancelEndProfile
python3 environment/build.py NativeCancelPhysicalEndsConsumer
python3 environment/build.py AuditCancelPhysicalEnds
python3 environment/verify.py
```

Official pinned Lean4.35.0; read-only dependency objects. All failed actual
attempts and initial warnings are preserved. Only the latest current-source
exit-zero warning-free attempts count. The all-owned audit uses ONE full
module-provenance scan with no namespace filter; it includes private/generated
names, checks transitive axioms, and rejects unsafe/partial/implementedBy.

No Git operation, new model, provider/account change, or writes outside the
exclusive worker scope occurred for this task. Parent owns Git Commit,
formal shared Handoff and independent semantic milestone review.
