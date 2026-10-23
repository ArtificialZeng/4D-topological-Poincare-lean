# CX-PATCHED-NATIVE-BAND-CHART handoff

Proof commit: `6fda28c3d062f31fd7799adfece948279dff6341`.
Author: Codex proof engineer <codex@local.invalid>.
The proof commit contains exactly the 31 paths in HOST_COMMIT_FILES.txt. This handoff is a separate one-file commit.

## Consumer API

Import `PatchedNativeBandMain`.
Namespace `Poincare4D.ActualPatchedNativeBandChart`.
Producer `patchedNativeBandChartTarget_holds`; frozen target `patchedNativeBandChartTarget`; expanded consumer `actual_patched_native_band_chart`.

For fixed X with topology and charted half-space structure, fixed native Phi, smooth F, and open O containing movingZero, the input is a local diffeomorphism at every closed-axis point, InjOn F movingZero, and MapsTo F movingZero Phi.source. No successful native chart premise is added.

The output is a PartialDiffeomorph D with global forward representative Phi composed F, movingZero contained in D.source, D.source contained in O, and MapsTo F D.source Phi.source. On that genuine source, D p = Phi (F p), Phi.symm (D p) = F p, and Phi (Phi.symm (D p)) = D p. A single positive epsilon gives the entire cthickening epsilon movingZero contained in D.source.

Destructure the result as `⟨D, hfun, haxisD, hDO, hFsource, hidentities, ε, hε, hthick⟩`.

The proof consumes the existing compact inverse-function theorem, productModelChart, and targetWindow. No supplier source was edited or rebuilt. Inverse identities use actual Phi.source membership; no identity is inferred outside a true chart domain.

## Recorded validation

Frozen Target SHA256: `8da4621f76ce28f06051bd0eecf22b99a44ef18ca43b420df53f0965c6cd348d`.
Target, Core, Main, Raw, and Audit each passed official bounded Lean 4.35 compilation at attempt 001, exit 0, with zero warnings. Exact expanded Raw proposition equals the frozen Target text; Target, producer, and Raw types are definitionally equal. The all-owned audit passed ALL 4 / private 0 / generated 1, standard-three-axiom and safety checks. Source, object, and receipt hashes are retained in VERIFICATION.json and build receipts.

These are author mechanical checks; independent semantic review remains pending. Root supplies the original patched Fs/Fm injectivity and native chart membership, then assembles the source-local cleaning consumer. This package proves the generic native chart producer only; it does not claim the complete embedded Whitney theorem or DET.
