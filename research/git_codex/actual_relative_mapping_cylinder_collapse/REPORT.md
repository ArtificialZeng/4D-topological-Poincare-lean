# Relative mapping-cylinder collapse — author candidate

Task CX-ACTUAL-RELATIVE-MAPPING-CYLINDER-COLLAPSE. Freeze: 14e1eaa64251d7d798f3ee84730d1eca55c86238. Lean 4.35.0.

## Exact result
`Poincare4D.RelativeMappingCylinderCollapse.relativeMappingCylinderTarget_holds`
constructs a jointly continuous deformation of the original `MappingCylinder f`,
fixing its entire original target and all prescribed A-rays, with final image in
their union and a full pointwise cylinder formula. `relativeSDR D f` packages the
actual strong deformation retract. `D : NDRData B A` is an explicit geometric
input. The theorem does not assert that every subset has such data and does not
assume fiber constancy of f under the boundary motion.

The formula uses q=min(s*t/u(b),1) and height=max((1-s)*t,t-u(b)).
At u=0 the selected time need not be continuous; continuity follows from the
compact fixed-parameter theorem, because every selected time fixes the base point.
The original quotient seam stays fixed, so the formula descends without changing f.
An interval/zero resident checks that the input structure has an actual instance.

## Proof and evidence
Import RelativeCylinderRetract (or RelativeCylinderRaw for the literal consumer).
Target/RawType were frozen before implementation. Eight final source-bound
compilations are listed in VERIFICATION.json; all exit 0 with zero warnings.
AuditRelativeCylinder checks 74 owned declarations (private 0, generated 15),
full raw definitional equality, transitive standard-three axioms, and owned safety.
Earlier failed attempts remain. No unchanged library was recompiled for sealing.

Supplier: compact_fixed_parameter_selection, proof e536d8fbfeec766af944aa050e14fe7be450f110,
authored by Codex C. C also read the formula/seam argument; this is a bounded
collaborator check, not an independent audit of the whole dependency chain.

## Actual next consumer and limits
The actual_attaching_core_ndr producer supplies D for the original positive-boundary
core circle. actual_block_port_relative_collapse conjugates this theorem through
the SAME blockPresentation.realization. Their raw original endpoints must retain
only n/sign/k, with D constructed internally. The consumer already compiled during
this turn; its own SHA and final gate are separately recorded.

A single-port collapse does not fix the entire child negative face. Two-block
seam-compatible SDR, whole-Stage SDR, piecewise smooth geometry, controlled
reembedding, infinite Casson standardness, Whitney/DET, and Poincare remain open
formalization obligations. No full-project semantic acceptance is claimed.
