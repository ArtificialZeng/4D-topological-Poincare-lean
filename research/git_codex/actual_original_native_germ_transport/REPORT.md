# Original native transverse germ after a preserving modification

Author proof complete for contract `072f02600`; exact target frozen at `68954dcc4`. Import `OriginalNativeGermMain`, namespace `Poincare4D.ActualOriginalNativeGermTransport`.

`originalNativeGermTransportTarget_holds : originalNativeGermTransportTarget` supplies **one original source chart ψ**, then proves the required conclusions for **every** G preserving the complex-source germ of any literal-agreeing original extension F. The sole preservation premise is `G =ᶠ[𝓝 z0] F`, with the literal original `z0 = originalDiskGluing T w (originalHit T w)` coerced to ℂ. Neither F nor G is assumed globally continuous, smooth or immersed. `originalNativeGermTransport_raw` repeats the exact frozen proposition literally.

The chosen ψ retains all original source fields: `(1/8,7/36) ∈ ψ.source`, the exact original center, the full source interval inequalities, the exact `originalSourceCollar` formula with the original sign, and the strictly positive original `sourcePlaneDet`. For every permitted G, the output is the actual `diskChartedC3` of G restricted to the original expanded disk, its eventual equality to the same `nativeTrack`, its `MDifferentiableAt`, and the full original `NativeSheetTransverse` conclusion against the original torus patch. The original T, w, parent/child indices, marked chart, sign and crossing angles remain unchanged.

Direct use under the original native instances:

```lean
obtain ⟨ψ, hsource, hcenter, hformula, hdet, htransport⟩ :=
  originalNativeGermTransportTarget_holds T hT w F hF
obtain ⟨hgerm, hmd, htransverse⟩ := htransport G hGF
```

## Actual proof

The existing `ActualOriginalC3TransverseAssembly.originalDiskNativeTarget_holds` supplies the original descended map f, ψ and all of its exact source, orientation, native-germ and transverse data. Surjectivity of the original `diskGluing_quotient`, together with F's literal gluing equality and f's supplied equality, proves F agrees with f at every point of the original expanded disk. There is no replacement of the disk or crossing.

Set `q x = (ψ (e2Prod x) : ℂ)`. At `nativeCrossing`, q is continuous because ψ's parameter lies in its actual open source; q maps this point exactly to the original z0. The preservation premise therefore pulls back to `G ∘ q = F ∘ q` near `nativeCrossing`. The all-disk equality F=f converts this into eventual equality with the original `diskChartedC3 T w f ψ`.

Transitivity gives the exact same original nativeTrack germ. The existing `MDifferentiableAt.congr_of_eventuallyEq` gives differentiability, and the already-proved `native_transverse_congr_germ` transports the full transverse witness, including the actual same-point tangent transport. No desired native/germ/transverse conclusion is assumed; no global regularity of G is used.

This is the post-modification native tangent consumer for the original geometry in Freedman 1982 Lemma 4.2, p. 388. The original geometry is supplied by the actual existing original-disk/native-track theorems. This proof does not reprove the earlier open smooth-rank protected germ or construct another source atlas.

## Validation

Official pinned Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No dependency library was rebuilt. Target, Core, Main and Audit all passed their first official attempt, each receipt `001`, with zero warnings. There were no failed builds or watchdog kills.

The all-owned gate passes ALL11/private0/generated6/std3. The transitive producer/raw closure has 83,673 constants and zero unsafe constants, with 5 core-library `implemented_by` annotations recorded separately. No owned axiom, unsafe, partial or `implemented_by` declaration occurs. Maximum RSS was 4.470 GiB under the 5 GiB bound; the builder uses 8,000,000 heartbeats. The detailed counts and bounded source provenance are recorded in `VERIFICATION.json`. The gate includes private/generated declarations, checks the exact frozen producer type and literal raw consumer, checks transitive unsafe dependencies, and requires actual use of the original native producer, original quotient, original native readout/transversality and germ transport suppliers. `environment/verify.py` binds each final source to its immutable receipt/snapshot, checks object/log/config/wrapper hashes and official pins, and checks only six direct supplier source/commit/object hashes. A draft verifier had an outdated generated declaration-name string; this metadata-only check was corrected before its successful run, without any Lean source change. This is author verification, not independent semantic review or human acceptance.

## Remaining scope

A germ-preserving arbitrary G may change its other values. Accordingly this theorem does not claim global unique torus incidence for G, global immersion, or boundary-fixed disk regularization. Those are separate conclusions of the parent's actual controlled construction. No embedded Whitney disk, dual, DET or full topological Poincaré completion is claimed.
