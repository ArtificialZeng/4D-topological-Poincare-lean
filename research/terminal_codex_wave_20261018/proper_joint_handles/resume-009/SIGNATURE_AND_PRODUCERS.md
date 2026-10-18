# Exact same-W suspension integration contract

The consumer is the actual `ComparisonSuspension U T` from frozen008
`exists_native_comparison_suspension`, ultimately the same all-witness theorem
`exists_actual_joint_handles_and_native_comparison_suspensions`. `T` is the
frozen007 actual `InteriorRounding` for the original interior Morse chart. Its
`attachment` already maps the actual lower/handle adjunction to the rounded
sublevel. The desired next map is from that rounded sublevel to the ORIGINAL
upper sublevel, with separate original end membership iff and original deep
sublevel fixed. No regularity across the critical band is substituted.

Working space: literally `CappedCylinder (U : Set P) × ℝ`, original product
atlas, model `((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)`.
Both ends are `range bottom ×ˢ univ` and `range top ×ˢ univ`. The actual field
is frozen008 `C.Z = (χ • ((g-rounded-ε) • V), ρ * temporalCutoff)`; its
smoothness, actual compact support and original height tangency are proved.

Immediate nonvacuous theorem: for every original point `(x,s)`, construct an
open neighborhood O in the FULL W×R, T>0 and Ψ with Ψ z 0=z, joint native
smoothness on (-T,T)×O, and the actual integral-curve derivative for C.Z.
No flow, extension, confinement or ambient chart ball is an input. The
extension is derived from joint native smoothness using the real
`exists_contDiffOn_extension_across_halfSpace_boundary`. The actual product
normal coordinate is the original W normal coordinate; extra ℝ is horizontal.
Original native height tangency must imply zero coordinate-normal velocity.
This supplies halfspace invariance by actual Euclidean ODE uniqueness.

Reuse points read: frozen005 NativeHalfspaceCoordinates, NativeChartExtension,
NativeCoordinateCurves, NativeCoordinateTransport, CappedCoordinateTangency,
CappedAmbientExtension, AmbientHalfspaceInvariance, CappedAmbientLocalFlow,
CappedBoundaryLocalFlow, NativeInteriorLocalFlow, CappedUniformLocalFlow.
Generic NativeFlow uniqueness and NativeUniformTime continuation remain valid
for this actual product model after local curves are supplied; frozen006
continuous_compact_solution_family then gives arbitrary-time joint continuity.

Subsequent endpoint maps are Φ x = (flow (x,0) 1).1 and
Ψ y = (flow (y,1) (-1)).1. Time tracking requires the proved cutoff mechanics:
time velocity=1 only on active×[0,1], spatial velocity=0 off active and on
Deep×[-1,2]. It is not globally (Y,1). Inverse laws, sublevel transport, end
iff and deep fixing remain obligations until proved, then compose T.attachment.

Actual assumptions remain original h,p,c,hc (the same genuine compatible
puncture smoothing), all original witnesses/controls, true conditional isolated
interior band and original end regularity. No global distinct critical values,
no new smoothing, no Boundaryless W. Rounded sublevel nonemptiness is supplied
by T.rounded_nonempty (actual zero-handle point), not assumed. No nonempty
critical stratum or thin strip is fabricated.

008 dependency is author-frozen pending periodic_lift/resume-013 review.
Development may use its frozen objects; final accepted dependency gate must
check root acceptance. 005/006/007 accepted prerequisites are read-only.

## Implemented terminal contract

`SuspensionDynamics.roundedToOriginalUpper` constructs
`SublevelSpace (roundedFunction (roundingChart D) T.q) c ≃ₜ
 SublevelSpace g (c+T.q.ε)` from the constructed dynamics of the SAME C.Z.
Its value at x is `(flow (x,0) 1).1`; inverse at y is
`(flow (y,1) (-1)).1`. Separate end iff and both deep-fixing statements are
proved. `originalUpper_nonempty` transports the original actual handle witness.

`SuspensionDynamics.originalHandleAttachment` is literally
`T.attachment.trans roundedToOriginalUpper`, on the actual
`Handle.AdjunctionSpace k (5-k) (roundingAttaching (roundingChart D) T.q)`.
Its lower, handle and inverse formulas are proved; bottom and top preimages
are exactly the respective original lower copies, using T.protected_preimage.

`exists_actual_joint_handles_and_original_upper_attachments` invokes the
frozen008 original supplier once, retains every old witness/property including
all regular-slab products and simultaneous joint handles, and appends
`HasJointOriginalUpperAttachments`. That property obtains C from the already
proved original-band/end-regularity suspension supplier, integrates that C.Z,
and outputs the actual adjunction-to-original-upper homeomorphism plus separate
original end preimage formulas. It does not assume any flow or homeomorphism.
The original compatible-smoothing c/hc premise and Type-0 specialization remain.

The fresh gate now reuses frozen008 only after reading ROOT_ACCEPTED at
`../periodic_lift/resume-013/root-acceptance.json`; earlier development was
explicitly recorded as pending peer review. No reference sources are rebuilt.

Final loader choice: exact periodic_lift/resume-013/objects plus its accepted prior prefixes, following latest root STEERING. The earlier completed author-object gate is archived unchanged under author-object-gate; the final gate is rerun with identical mathematical sources.
