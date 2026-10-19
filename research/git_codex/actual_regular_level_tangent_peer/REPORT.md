# Independent actual regular-level tangent milestone review

**Verdict: PASS_EXACT_BOUNDED_MILESTONE.**

Independent reviewer: Codex native_spatial_field_peer. Author: Codex
progress_deepseek (not external DeepSeek). Exact author proof snapshot:
`e4f8183c5ce74198d15f2adf7a02ee34b2e34586`.
No author source was edited. This is not an audit of my own family-refinement
proofs and not a repeat audit of old geometric foundations.

## Exact object and hypotheses

`FullLevel U g c` is the literal `{w : CappedCylinder (U:Set P) // g w=c}`.
Every actual inclusion statement uses the SAME selected
`actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT`, obtained from the
already proved actual native/interior and both physical-end level charts.
The ambient native model is original `E4 × halfspace1`, not a falsely
boundaryless original W. Source tangent model is halfspace4's full vector
space E4; these are ordinary manifold tangent spaces, not inward tangent
cones.

Terminal assumptions are original P smoothness, original U/g and its C∞
proof, real c, original pointwise interior regularity, original bottom and
top RESTRICTION regularity, and the actual level point w. No desired
immersion, inverse, rank, dimension equality, or kernel equation is a
terminal premise. These are honest regular-level conditional results; they
do not alone choose a common regular level or prove level simple connectivity.

## Source-level interface table

All theorem names below have namespace
`Poincare4D.ActualRegularLevelTangent`.

| Interface | Status | Actual proof evidence |
| --- | --- | --- |
| Real local retraction along original level | PASS | `localRetraction_eventually_leftInverse`, AmbientLevelTangent:22–27. Existing actual forward agrees with chart on its real source; genuine partial-homeomorphism left inverse gives the local identity. |
| Smooth retraction within certified ambient domain | PASS | `localRetraction_smoothWithin`, AmbientLevelTangent:31–42. Target-chart openness is used only for inverse smoothness. Ambient domain is never declared open. |
| Actual continuous linear left inverse | PASS | `inclusion_derivative_leftInverse`, AmbientLevelTangent:46–76. Inclusion preimage of domain contains the source chart neighborhood. `mfderivWithin_comp_of_preimage_mem_nhdsWithin` uses this neighborhood and `uniqueMDiffWithinAt_univ` on the LEVEL source. No ambient-domain openness/UniqueMDiff is assumed. Differentiate the genuine eventual identity and cast the same model tangent. |
| Actual original level inclusion derivative injectivity | PASS | `actualFullLevel_inclusion_derivative_injective`, ActualLevelTangent:30–35, instantiates that constructed left inverse on the exact selected original atlas. |
| Native dg composed with d-inclusion is zero | PASS | `actualFullLevel_derivative_comp_inclusion`, ActualLevelTangent:39–53, differentiates the literal subtype equation g(w)=c by the actual smooth chain rule. |
| True range containment in native dg kernel | PASS | `actualFullLevel_inclusion_range_le_ker`, ActualLevelTangent:56–69, evaluates the proved zero composition. |
| Original native dg nonzero, INCLUDING BOTH physical ends | PASS | `actualFullLevel_native_derivative_ne_zero`, ActualLevelTangent:76–100. Interior uses original noncriticality. Native-boundary classification is exactly original ends; each original restricted derivative supplies the already-proved actual end tangent right inverse. A zero ambient dg contradicts dg∘R=id by evaluation at 1. No W/level π1 argument is used. |
| Exact tangent-image/kernel equality | PASS | `actualFullLevel_inclusion_range_eq_ker`, ActualLevelTangentIdentification:29–66. Explicit tangent dimensions 4/5/1; nonzero one-dimensional-target dg is onto; rank-nullity gives ker dimension4, injectivity gives image dimension4, then containment plus equal dimension gives equality. No rank assumption appears. |

Direct prerequisites were read where relevant: AmbientSmoothLevelChart
forward/domain/inverse fields and actual atlas construction, literal FullLevel
subtype, actual chart-selection producer, and true bottom/top tangent right
inverse bodies. Previously frozen foundations were reused without recompiled
23/324-source audits. Mathlib's chain-rule statement was checked directly:
MFDeriv/Basic.lean:1204–1214 requires only the source UniqueMDiff and preimage
neighborhood here; it does NOT add the forbidden ambient-domain-open premise.

## Independent actual Kernel and axiom evidence

The exact three mathematical sources were extracted with `git show` from the
proof SHA. `snapshot.json` stores exact source hashes. Every existing object
prefix containing these target modules was excluded, and a new empty peer
objects directory was used. The only excluded target prefix was the author's
`actual_regular_level_tangent/objects`.

One sequential fresh compile of AmbientLevelTangent, ActualLevelTangent,
ActualLevelTangentIdentification and Audit completed official Lean4.35 EXIT0,
ZERO warnings. All 12 owned declarations, including private/generated, passed
the complete standard-three-axiom audit. No owned axiom, unsafe, partial, or
implementedBy. #print axioms for the left inverse, actual injectivity and
actual range=kernel terminals are exactly propext/Classical.choice/Quot.sound.
See `verification.json`, `build/*-001.json/.txt`; exact #check types are in
the independent Audit output.

## Strict boundary

No defect or missing premise was found in these three bounded interfaces.
This source review is an independent model review, not a claim of human
expert semantic certification. These results do not establish framed sphere
normal bundles, common-level sphere-family separation, algebraic/geometric
duality, fundamental group conditions, Whitney disks/moves, DET, 2/3 handle
cancellation, a final product, or completed Poincare formalization. No project
architecture or completion percentages were modified.
