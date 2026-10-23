# Actual patched native band chart

Task CX-PATCHED-NATIVE-BAND-CHART, Codex local_stationary_chart.
This generic consumer turns the actual corner-patched band maps Fs/Fm into
native charts on the original X. The original full theorem remains incomplete.

## Frozen contract

X needs only TopologicalSpace and ChartedSpace (EuclideanHalfSpace 4).
Inputs are the actual ambient partial diffeomorphism Phi, fixed smooth
F:FourSpace->FourSpace, open O containing movingZero, local diffeomorphism of F
at every closed-axis point, InjOn F movingZero and MapsTo F movingZero Phi.source.
There is no successful native-chart hypothesis or additional T2/manifold input.

The conclusion is a native PartialDiffeomorph D whose GLOBAL representative is
exactly Phi composed F. Its source contains the whole movingZero, is contained
in O, and MapsTo through F into Phi.source. For every p in D.source the output
retains Dp=Phi(Fp), Phi.symm(Dp)=Fp and Phi(Phi.symm(Dp))=Dp. Finally there is a
positive epsilon whose closed metric thickening of the entire movingZero lies
in D.source. Inverse identities are only asserted on that genuine source.

Target001 was compiled and frozen before Core, SHA256
8da4621f76ce28f06051bd0eecf22b99a44ef18ca43b420df53f0965c6cd348d.
Expanded Raw repeats this entire telescope. The Lean gate checks definitional
equality of frozen Target, actual producer and full Raw.

## Proof and reuse

The existing IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact takes
the original compact movingZero, the actual local equivalences and closed-axis
injectivity. It supplies an Euclidean partial diffeomorphism E with the SAME
whole representative F and with movingZero inside E.source.

The existing productModelChart converts E to the required product manifold
models without changing either representative. Composition with Phi gives an
actual native chart on its genuine composition source. We restrict this chart
through the existing targetWindow applied to its inverse, using the open set
O intersect F-preimage(Phi.source). Openness uses the given smooth F. All three
operations preserve the global forward representative Phi composed F.

The original MapsTo on movingZero proves that the whole axis survives the
composition and restriction. On the restricted source, actual Fp membership
in Phi.source gives both Phi inverse identities. The already proved compactness
of movingZero and the final open source give a uniform positive cthickening.
Neither the compact inverse-function theorem nor the model/source restriction
machinery is reproved or recompiled.

## API and evidence

Public import PatchedNativeBandMain (import-only barrel).
Namespace Poincare4D.ActualPatchedNativeBandChart.
Producer patchedNativeBandChartTarget_holds is in Core.
Raw theorem actual_patched_native_band_chart is in PatchedNativeBandRaw.

Output destructuring:
D, hfun, haxisD, hDO, hFsource, hidentities, epsilon, hepsilon, hthickening.

All own invocations use the recorded official Lean4.35 executable with the
240-second / 5-GiB watchdog and source/config snapshots. The owned audit includes
private/generated declarations and checks standard-three axioms, no owned axiom,
unsafe, partial or implementedBy declarations. Final counts and source/object
hashes are recorded in VERIFICATION.json. Main has no new declarations.
Five supplier files are pinned to exact author commits, including the original
compact IFT source in the stable differential-geometry checkout. No supplier
source edit or rebuild, and no independent semantic acceptance is claimed.

## Scope and caller obligations

This generic native-chart contract is complete. Root supplies actual injectivity
and Phi-source membership of the fixed patched Fs/Fm from the original geometry,
and chooses O to enforce the required original read domains. Root separately
owns source-local sheet formulas, subsequent whole-range cleaning and the final
original assembly. This packet does not prove full Whitney embedding, DET,
infinite Casson recognition or an actual same-W product.
