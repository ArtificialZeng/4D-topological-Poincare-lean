# Actual standard TOP relative halfhandle

Task CX-ACTUAL-STANDARD-RELATIVE-HALFHANDLE. Author: Codex. Status: five mathematical modules author compiled on official Lean4.35.0, ONE ALL100 std3/safety audit PASS, source frozen for root Git. No original scope, architecture, G/map/radius/label, Git or Engine was modified.

## Reference model and exact mathematical scope

Read reference `DifferentialGeometry.Topology.Handle.Defs`: `StandardHandle k l = ClosedCell k × ClosedCell l`, where cells use the Euclidean closed ball. We retain the explicitly permitted axial I rather than reparametrize it as the unit D1. The target `StandardRelativeHalfhandle = I × UpperBall` uses the GENUINE `EuclideanSpace ℝ (Fin4)` upper closed unit ball:

    UpperBall = {y | ‖y‖ ≤ 1 ∧ 0 ≤ y 0}.

Coordinate0 is the inward normal. The physical face is the ENTIRE equatorial closed disk `‖y‖≤1, y0=0` (D3), times axial I. Two full feet are labelled axial0 and axial1. This is an explicit ball/half-space model, not a new supplied certificate that an arbitrary space is standard. Nothing is claimed about a smooth compatible boundary or a smooth relative handle exchange.

## Explicit global radial norm-change, including zero

`radial L x = (‖x‖ / ‖L x‖) • L x` for ANY real continuous linear isomorphism L. `norm_radial` proves the exact output norm equals the input norm. `radial_smul` and `radial_inverse` prove the reverse radial map using L.symm is its actual inverse. `continuous_radial` proves continuity at every nonzero point by actual denominator nonvanishing; at zero it uses the exact norm identity and the metric epsilon-delta criterion. It does NOT apply division continuity at0. `radialHomeomorph L` bundles both true inverses and both continuities.

Specialize L to the SAME four coordinates, sup norm→Euclidean norm, via existing `EuclideanSpace.equiv`. `normChange4_apply` is the explicit positive radial-scaling coordinate formula. `normChange4_nonneg_iff` / `_zero_iff` prove coordinate signs/zero planes preserved, with zero treated separately. `cubeHalfBallHomeomorph` restricts the global homeomorphism from upper sup closed cube to the actual Euclidean upper closed ball; `cubeFlatFaceHomeomorph` identifies the ENTIRE flat faces.

A narrow source check found open-ball `Homeomorph.unitBall`, punctured polar `homeomorphSphereProd` and general convex `gaugeRescaleHomeomorph`; none directly supplied the specialized closed norm-change pair with the needed explicit coordinate formulas. Existing continuous-linear equivalence and norm/continuity infrastructure are reused; no old theorem is silently redefined.

## Original r and true inverse packing

`NormalPrism r` is the ACTUAL original closed sup3 normal cube of radius r times actual inward clock I. For r>0:

    pack r (v,c) = Fin.cons c (fun j => v j / r),
    unpack x = ((fun j => r * x j.succ), x0).

Actual closed-ball/I bounds prove both maps land in their required domains. `unpack_pack` and `pack_unpack` are exact two-sided inverse laws. Both maps are continuous. `prismCubeHomeomorph` therefore is a true homeomorphism of the full normal prism, preserving r in the inverse. No fibre at the side/roof is discarded. In particular NO square-root roof-height compression is used, which would collapse some side fibres.

`prismHalfBallHomeomorph` composes packing with radial norm-change and proves exact original clock0 iff standard plane0.

## Actual whole/base/feet relative pair

`actualStandardHomeomorph hr : WholeHalfHandleDomain r ≃ₜ StandardRelativeHalfhandle` is the actual reassociation `(I×cube3r)×I ≃ I×(cube3r×I)` followed by the preceding homeomorphism. Its axial coordinate is preserved POINTWISE. Its full normal formula is normChange4 applied to the actual packed coordinates with original radius r. Its physical-face iff is exact; both entire feet are unchanged as marked axial0/1 faces.

`actualPhysicalFaceHomeomorph`, `actualFootHomeomorph hr t` and `actualFootPhysicalHomeomorph hr t` are true restricted homeomorphisms for the whole physical face, every labelled whole axial face (in particular0/1), and each physical-foot intersection. The original ENTIRE base at clock0 is genuinely homeomorphic to that whole physical disk, through `baseIntoPhysicalSource` and `actualBaseToStandardPhysical`. Exact axial and radial formulas are supplied, including all closed normal edges.

## SAME actual G is consumed, not only a model definition

For ANY SAME actual DS141 F, `bottomStandardMap F i` and `topStandardMap F j` are precisely the original calibrated G precomposed with the TRUE inverse of this standardization at its original positive radius. They remain genuine closed embeddings by composition. `bottom/topStandardMap_actual` prove EVERY original whole point retains exactly its original G value.

The SAME retained supplier proves `bottom/topStandardMap_retained_iff`: standard image lies in original `retainedSet R m` iff standard axial coordinate is0 or1 — exactly the two full feet. The SAME calibrated physical iff proves `bottom/topStandardMap_physical_iff`: literal physical bottom/top range iff the full equatorial disk. For top, inward clock0 means literal W physical TOP, not literal W clock0. `bottom/topStandardMap_base` preserves every original complete base label and its actual original physical map value.

No new G/embedding/radius, desired normalization/standardness/physical/retained hypothesis, framing, smoothness or quotient certificate is supplied by the caller.

## Validation and remaining obligations

Five actual primary successes: RadialNormChange-002, UpperCubeEuclideanHalfBall-002, ActualHalfhandleCubePacking-002, ActualStandardRelativeHalfhandle-001, ActualStandardCalibratedHalfhandle-001. The first four final logs are empty. The last has eight unused-section-variable lint warnings and two unused-simp-argument warnings, no mathematical errors. No cosmetic repeated compilation or old-library rebuild.

ONE Audit-001 covers ALL100 owned declarations (10/20/28/23/19), including generated inverse, subtype, packing and homeomorphism machinery. Every transitive axiom set is contained in propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial and implementedBy are rejected. Twenty critical declarations have exact #print axioms output.

Pin: actual physical base adjunction 91191e15f867e7485aa6d036a18404fd7bc00aa2. This closes TOP standard relative-source normalization of the actual chosen G pair. It does NOT prove C∞ normalization, framing, corner rounding, relative smooth handle exchange/cancellation, cofinal globalpi0, DET, product recognition or the original Poincare theorem. Author compilation is not final semantic acceptance; root owns guarded Git and substantive milestone review. Exact host files are listed in host-files.txt.
