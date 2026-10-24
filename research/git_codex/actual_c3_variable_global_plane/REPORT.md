# CX-RESUME-C3-VARIABLE-GLOBAL-PLANE

Status: AUTHOR COMPILED / all-owned std3 + safety PASS. Independent semantic acceptance is not claimed.

## Exact same-map result

Import `VariableGlobalPlaneMain`. The producer is `Poincare4D.ActualC3VariableGlobalPlane.variableGlobalPlaneTarget_holds`, with literal raw consumer `variableGlobalPlane_raw`. The target was frozen and compiled before its proof in766f28607.

For each original T,w with sign=true, obtain ONE f,ψ,G from root's `ActualC3VariableGlobal.variableGlobalTarget_holds` (proof53f3c63ca, frozen58ff40033). Preserve ALL original fields: whole original gluing identity, actual source marking, continuity, compact support ψ''K, all-time equality with f outside support, both original fixed ends, exact variable-width H local formula, and coordinate smooth immersive regularity on the entire active open band5/64<t<11/64.

Additionally, every x in readoutRect within that full band has an open ORIGINAL-complex-plane neighborhood V of ψx.val and a map j into the SAME native ieSet. V lies strictly between the original inner and outer radii. At each point of V, j is C∞ and manifold differentiable with injective mfderiv. The SAME global endpoint G(1,z) equals j(z.val) at every original disk point in V. No unrelated global witness is selected for the germ.

The concrete point `(11/128,1/8)` lies in the asserted region but strictly below the old plateau start6/64; `transition_point_mem` records this genuine extension into the former taper zone.

## Direct construction, not constant-width substitution

Use Claude428999f4d's general `planeChart`, obtained from the actual original collar inverse, with its `planeChart_symm_contDiffAt` and `planeChart_symm_fderiv_injective`. Set `g(y)=G(1,ψ y)`, `j=g ∘ e.symm`, `V=e''(e.source ∩ activeBand)`. The real chain rule composes root's rank and smoothness at e.symm z with the actual inverse derivative. Subtype extensionality from `ψ y.val = e y = z.val` proves exact endpoint agreement.

The existing `ActualC3GlobalPlaneGerm.collar_norm_bounds` (6f1c3a386) is reused for the strict annulus bounds only. None of the old fixed-width/convex-mixed endpoint producers is used. The transitive gate positively checks the new variable G/H/rank and general source-chart suppliers and mechanically excludes `planeRounding_core`, `originalPlaneRoundingTarget_holds`, `globalRoundingTarget_holds`, `globalPlaneGermTarget_holds` from the actual proof closure.

## Verification and provenance

Official Lean4.35.0 Target001/Core002/Main001/Audit001: exit0, zero warnings. Core001 failed only because simp did not rewrite a dependent mfderiv evaluation point; it is retained, not accepted evidence. The final proof invokes root's regularity directly at the actual inverse point. All17 owned declarations (private0/generated10) satisfy std3; no owned axiom/unsafe/partial/implementedBy. The producer closure83,559 has no unsafe constant and five inherited core implementedBy constants. Exact frozen type is checked by expression equality; literal raw consumer and print-axioms passed. Source/environment/olean/log hashes are bound in receipts, and final source bytes were checked.

Build: `python3 research/git_codex/actual_c3_variable_global_plane/environment/build.py <Module>`. Existing supplier objects are reused; no clean whole-project build is claimed.

## Remaining obligations

This is now an original-plane local immersion of the ACTUAL globally modified map throughout the whole active open band. It is not a proof at zero-width endpoints5/64 or11/64, the original time-zero seam, or on the whole disk. Framing, embedded Whitney disks, Casson standardness, DET, actual2/3 cancellation and the full original theorem remain unproved by this packet.
