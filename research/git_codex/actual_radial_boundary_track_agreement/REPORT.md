# Actual original barrier-sphere flow/local-track agreement

Status: AUTHOR_COMPILED_ALL_OWNED_AUDITED. This is an actual seam theorem; independent milestone semantic acceptance and host integration remain separate.

## Exact output

Namespace `Poincare4D.ActualRadialBoundaryTrackAgreement`.

`joint_endpoint_eq_local_complement_on_barrier` takes the original JointFamily J, its actual q and index-two equality, 0<rho<handleRadius Dq, and the existing actual radial/exterior field F on `safeSlab Dq rho` with matching annulus `matchingAnnulus Dq rho`, together with its genuine complete flow Phi. For EVERY x on the literal incoming level whose ambient point is on `barrierSphereTrace Dq rho`, it proves

    Phi.flow x ((g(q)+h/2)-(g(q)-h))
      = (actualMorseComplementHomeomorph Dq (rho/2) x').val.val,

where h=handleHeight Dq and x' is the original x equipped with the proved genuine local-domain membership. The time is exactly 3h/2, with positive orientation from c-h to c+h/2. The SAME original chart Dq is used throughout. This identifies the restriction of the actual endpoint map with a preexisting local complement map. F and Phi are outputs of existing original-data suppliers, not new desired matching or flow certificates.

The helper `flow_eq_physicalChartTrack_on_barrier` proves agreement at EVERY physical time in Icc0 (3h/2). The physical track is the original `actualChartCrossingTrack` at normalized parameter t/(3h/2). It is explicitly

    chi(recombine(sqrt(||u||²-t)*direction(u),
                  sqrt(||v||²+t)*direction(v))).

`physicalChartTrack_zero` and `physicalChartTrack_endpoint` prove its initial and existing-complement endpoint formulas. `physicalChartTrack_value` proves the original height c-h+t. `physicalChartTrack_mem_barrier` proves that it stays on the same rb sphere and in the literal closed height slab.

## Important cutoff correction

The barrier radius obeys rb²=2h+rho². At height c-h, total-radius and original normal-form equations give ||v||²=rho²/2. The old incoming complement domain with cutoff rho requires rho²<||v||² and therefore contains NO such rb-sphere points. A theorem stated with that domain would be vacuous.

The final consumer instead uses the existing SAME-Dq complement map at cutoff rho/2: rho²/4<rho²/2. `barrierIncoming_mem_complement` proves the membership from the actual barrier geometry, rather than assuming it. Barrier, safe set and matching annulus keep their original parameter rho. The original energy window, chart, track and endpoint formula are unchanged. Future gluing must retain this local-cutoff distinction.

## Why no thicker matching collar is required

`physicalSplitTrack` has derivative exactly the existing `radialField`: the negative squared radius decreases at speed one and the positive squared radius increases at speed one. The recombined model derivative is exactly `modelRadialField`, and the actual native chart derivative is exactly `chartRadialField Dq`.

The explicit physical track has constant total radius rb and its height stays in the original literal slab. The already proved `barrierSphereTrace_subset_matching_safe` therefore puts EVERY point of this track, including both endpoints, in matchingAnnulus intersect safeSlab. The existing F.radial equation applies along this actual trace. `isMIntegralCurveOn_physicalChartTrack` consequently proves that the explicit local track is an integral curve of the SAME globally smooth field F.V on the CLOSED time interval. It assumes no equality of fields in an open radial collar and no desired trajectory agreement.

Native closed-interval ODE uniqueness then compares that curve with Phi. The existing boundaryless forward-uniqueness proof was reused with its sole global boundaryless use localized to actual interior points along the first curve (`NativeClosedIntervalUniqueness`). In the final original-J theorem these points lie in the actual original shell, and `joint_actualShell_native_interior` supplies interiority. There is no BoundarylessManifold assumption on the capped cobordism. Only along-track equality is needed; no additional thickness at the rb boundary of safeSlab is assumed.

This also covers the actual boundary sphere that the earlier protected-crossing statement, which starts strictly outside the CLOSED ball, did not cover.

## Provenance and validation

- Existing same-original-chart complement and track: proof 90dd70f66a796989c05ac6e8ce291b9befe79d04, original critical-surgery-complement scope. The map/track were imported unchanged.
- Existing actual closed-barrier dynamics/whole-belt crossing: 83512c382a1f2dc1dd508b1fa0085fe45d597997. Its environment was copied with a fresh exclusive objects bank prepended; environment path/hash are recorded.
- Existing same-chart radial-field, shell and actual barrier-trace suppliers were reused directly. No reference library or other author's source was rebuilt or edited.
- `NativeClosedIntervalUniqueness` reuses the library ForwardIntegralCurveUniqueness proof, replacing only its ambient boundaryless premise with the actual interior-point premise it uses.
- `trackRecombineL` is the literal existing library ModelField.recombineL coordinate formula, made self-contained to avoid rebuilding an unavailable reference object.

Official Lean4.35.0 successful receipts: NativeClosedIntervalUniqueness-001, PhysicalSplitTrack-005, ActualBoundaryTrack-003, ActualBoundaryTrackAgreement-003. All four logs are EMPTY. Audit-001 checks every owned declaration in all four modules, including generated/internal declarations: counts 5,21,25,6, total57. It rejects owned axioms, unsafe/partial declarations, implementedBy escape and transitive axioms outside propext/Classical.choice/Quot.sound. All pass; the actual original-J terminal prints precisely the standard three axioms.

## Retained limitations

The result consumes the existing actual F/Phi; constructing selected-window field inputs is root's separate lane. It does not prove the global complement inverse, diffeomorphism of full level complements, open-overlap maps or full critical-attachment compatibility. Boundary agreement at this rb sphere is the proved seam for that later assembly, not a proof of the whole assembly. No Whitney disk/move, cancellation, DET, proper product or original Poincare claim follows by inference.

Only this exclusive new scope was written. No Git/index operations, external Claude source changes or UI/session actions were performed.
