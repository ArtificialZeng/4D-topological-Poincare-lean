# CX-RESUME-C3-VARIABLE-WIDTH-PHYSICAL

Status: author compiled, all-owned std3/safety PASS. Independent semantic acceptance is not claimed.

## Supplied exact target

Import `VariablePhysicalMain`; supplier `Poincare4D.ActualC3VariableWidthPhysical.variableWidthRoundingTarget_holds` has EXACT type `Poincare4D.ActualC3VariableWidth.variableWidthRoundingTarget`, frozen by root in324ef5a36. This author copied the literal raw signature and proved it definitionally equal before implementation (edaa6e98d). `variableWidthRounding_raw` is a literal consumer with no new hypothesis. `center_regular` supplies the concrete (1/8,1/8) witness.

The map is the original root definition H, not a newly chosen replacement: `H(s,(t,r)) = creaseMap (fun q => smoothMax(width s t,q)) (t,r)` with `width s t = s * eps * chi t`. It is jointly continuous, equals the original negativePhysical at time zero and outside the SAME existing compact support K at every time, and its scalar profile satisfies the original absolute bound. At EVERY `5/64 < t < 11/64`, with NO restriction on r, its time-one map is C∞, differentiable and has injective fderiv.

## Actual proof connection

Root e5bef233a `VariableWidthScalar` supplies joint scalar continuity, smoothness at positive width, exact max agreement and absolute bounds. Existing chi bounds give `0 ≤ width ≤ eps`; the TWO smoothTransition factors are strictly positive throughout the active band. Outside K, either chi vanishes or the radial displacement exceeds eps, so the original max profile is unchanged.

Set `profile s (a,q) = smoothMax(width s (1-8a),q)`. `H_eq_rank` identifies the exact H pointwise with the existing arbitrary-B map composed with the original affine coordinates `((1-t)/8,r-1/8)`. No new ambient coordinate change or success input is assumed. `profile_contDiffAt` follows by actual composition at positive width. `actualCrease_differentiable_injective` from80e6007d8 is consumed for the real rank proof; its 1/16<t<3/16 bounds follow from the requested active band. `rank_map_contDiffAt` just records local smoothness of the explicit radial/phase operations, without re-proving rank.

This uses VARIABLE WIDTH, not convex interpolation with max. Thus it removes the crease throughout the active time band, including points where chi is strictly between zero and one.

## Evidence

Official Lean4.35.0 receipts: Target001, Core002, Main001, Audit001 all exit0, zero warnings. Core001's failed syntax/coercion/phase-parenthesis attempt is preserved; it is not verification evidence. Gate checks ALL27 declarations (private0/generated8), std3, no owned axiom/unsafe/partial/implementedBy, exact root target type and exact frozen raw target type. Transitive closure29,380 contains the actual root scalar, original map agreement and arbitrary-B rank suppliers and no unsafe constants; five inherited core implementedBy constants are separately counted. No clean whole-project rebuild claimed.

Compile command: `python3 research/git_codex/actual_c3_variable_width_physical/environment/build.py <Module>` for the four modules above. Runtime uses the root scalar environment with only own objects prepended. Receipts bind source/environment/olean/log bytes.

## Honest remaining obligations

No actual native ieSet transport or global original-disk replacement is supplied here; root owns those consumers. No smoothness is asserted at the zero-width endpoints t=5/64 or11/64, or at the original time-zero seam. Whole-disk immersion, framing, embedded Whitney disks, Casson standardness, DET, actual2/3 cancellation and the original Poincare theorem remain unproved by this packet. A root plan to handle the original seam does not follow from this local statement.
