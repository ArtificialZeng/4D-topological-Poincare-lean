# Bounded original boundary-band assembly review

**Verdict: ASSEMBLY_SCOPE_PASS.** No concrete defect was found in the inspected assembly. This verifies the stated signed original boundary-band contract; it is not acceptance of an embedded Whitney disk, DET, or the final Poincare theorem.

## Reviewed bytes and compilation evidence

Reviewed scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_boundary_band_pair/`.

- `source/OriginalBoundaryBandTarget.lean`: SHA-256 `0cf37f7a1eb3ff2feb1fadd2a6b9263126b4b9a8a803f32ea928914428f28f0e`, matching the requested frozen Target001.
- `source/OriginalBoundaryBandCore.lean`: SHA-256 `aa06ebee5a8e8c660e8c22cd778e57f739ddb4fed0307f3f9e990a0b4c5889c9`.
- `build/OriginalBoundaryBandTarget-001.json` and `build/OriginalBoundaryBandCore-003.json`: actual official Lean 4.35 exit 0, zero warnings. The reviewer matched current source, source-before/after, archived snapshot, log, archived environment and current object hashes to those receipts.
- Core003's terminal `#print axioms Poincare4D.ActualOriginalBoundaryBandPair.originalBoundaryBandPairTarget_holds` reports exactly `propext`, `Classical.choice`, `Quot.sound`.
- The subsequent `OriginalBoundaryBandRaw-001` receipt was observed exit 0 and zero-warning. All-owned final gate was assigned to a separate author and was not yet observed as complete by this review. No full gate acceptance is inferred here from the terminal query.
- No repeated compilation, supplier rebuild, full library audit, external model call, foreign-source edit, stage, or commit was performed by this reviewer.

## Independence disclosure

The reviewer authored the uniform moving normal reflection proof `1d2c6c44f0099aac0ae535f7ed084a06b77cfae9` and the local circular smooth-germ extension supplier consumed by `a499c090b34c59124ae4be11e01c24956061e1ad`. The reviewer also previously contributed cleared-source/tangent/open-germ suppliers and earlier limited specifications. The reviewer did not author this root assembly. This is a distinct assembly-level semantic check, not a claim of independent validation of the full dependency chain.

## Original assumptions and retention

The new target is a **signed caller** of the existing unsigned `originalCleanColumnsPackage`. Its sole added original mathematical premise is explicit:

`actualCoorientedArcIndex O T Q S a gammaL 0 + actualCoorientedArcIndex O T Q S a gammaL 1 = 0`.

That index is the integer sign of the actual ordered tube-normal reading determinant, as defined in `actual_sphere_coorientation_index/source/ActualSphereCoorientation.lean:75`; it is not defined to be the desired corner-volume sign. The relation to the endpoint determinant is supplied by the existing actual producer. This is therefore an honest opposite-index hypothesis, not an unconditional upgrade of the unsigned theorem or a hidden success assumption.

A textual check removed exactly that displayed input and verified that the ENTIRE old proposition, including all old existential outputs up to stationary clean columns, is the unchanged prefix of the new proposition. The additional band outputs are then conjoined. The proof calls `originalCleanColumnsPackage` once and returns its SAME `V`, `Bnew`, `alpha`, `cleared`, ambient chart `Phi`, source chart `c`, open interval `J`, all replacement/regular-homotopy/normal-data/disjointness/fiber/germ statements, and the original complete source/ambient tube witnesses.

The old hypotheses `ProtectedGenericDisk`, `RichBoundaryGeometry`, `OpenTwoMatchedEdges`, `OpenWholeCollar`, sphere-sheet arc data, and original sphere identifications remain. This result does not itself produce those data from the bare Poincare assumptions.

## Actual interface check

| Interface | Verdict | Inspected reason |
| --- | --- | --- |
| SAME left source clock | PASS | `recover_original_left_clock` keeps the fixed original c. It uses the source germ at c.symm(t), the SAME open-interval shared identity, the exact original circle/diam formula, Bnew.left, and E's left-arc identity; injectivity is that of the actual original normal sphere slice. No preferred new chart or pointwise-to-open-germ inference occurs. |
| SAME moving chart/clean columns | PASS | `originalMovingCleanColumnsTarget_holds` receives Bnew and SAME Phi. It returns cM and actual moving clean columns on the whole CLOSED interval, derived from RichBoundaryGeometry and the original strong right chart. |
| Genuine three coordinate smooth domains | PASS | `originalThreeCoordinateDomainsTarget_holds` receives SAME Bnew/Phi/c/cM/cleared, the derived original clocks, and original source germs. Its core constructs Udelta as the actual ambient-target preimage, Uchi as cM.target intersect the actual target preimage, and obtains Usigma from the actual stationary open-domain producer. Both disk arcs lie in Udelta. It does not assume global smoothness of a partial inverse. |
| Stationary clean columns in SAME Phi | PASS | Root constructs actual Phi-target membership on the circular arc, obtains actual local smoothness of cleared composed with c.symm from the retained source germ, and transports the old native independent columns through the injective derivative of SAME Phi.symm. The two maps coincide at the actual basepoint. |
| Actual geometric endpoint signs | PASS | `originalSignedCornerCoordinateTarget_holds` consumes the actual original opposite indices, SAME two source clocks and SAME Phi. The inspected proof transports actual endpoint determinants and the source/ambient orientation factors, then uses the actual endpoint derivative clocks. It yields positivity of the PRODUCT of the two exact corner volumes, with no volume-sign premise. |
| Uniform normalization | PASS | ONE R is chosen as identity or conjugation, fixes EVERY real parameter, transports Uchi to its open preimage, preserves closed-arc moving clean columns, and makes both endpoint volumes positive. SAME disk delta and stationary sigma are unchanged. No different reflection at each endpoint. |
| Local circular pair consumer | PASS | Exact three actual open domains, both clean-column families and both derived positive volumes are supplied to `localCircularBandPairTarget_holds`. The output tuple is passed directly to the final target. |
| Full four-dimensional corner compatibility | PASS | The final equalities use `=ᶠ[𝓝 (boundaryAxis e)]` on FourSpace, not a neighborhood within an axis or face. They retain SAME radial E and `Fs ∘ inverseBoundary E`, at BOTH endpoints. |
| Old source and ambient witnesses | PASS | The final returned tuple reconstructs the SAME old chart package field by field and keeps all old clearing outputs, including actual whole-fiber identities, regular homotopy, old boundary germ, normalData, closed-map property, and the complete J identity. |

The source bytes inspected for the direct suppliers match these proof commits:

- actual three domains: `b92eb1aee75cd12e45768d9db476b93400fe9bd9`.
- moving clean columns: `ca6e06e6004b0887659fecf9cb5352a7d7a340fc`.
- actual signed corner coordinates: `05afdb887f0d1cee0edb1437ee231039b45532f9`.
- uniform reflection: `1d2c6c44f0099aac0ae535f7ed084a06b77cfae9`.
- local circular pair: `a499c090b34c59124ae4be11e01c24956061e1ad`.

The root target requires only the closed-interval cM identity, while the moving supplier internally offers a stronger full-real identity and inverse-variation formula. Those stronger new supplier outputs are not all exported here; none was an old required clearing output, so this does not weaken the frozen target. Future consumers needing them must retain that SAME cM construction rather than assume an arbitrary cM has the stronger formula.

## Exact limits of this result

The final bands are maps `Fm Fs : FourSpace -> FourSpace` in the SAME Phi coordinates. They are globally smooth auxiliary maps, have the exact original disk/sheet formulas on proved open read domains, are locally diffeomorphic along the whole closed axis, and satisfy genuine four-dimensional corner germs.

The target does **not** assert global injectivity of either band, does not export that all of their read-domain images lie inside Phi.source, and does not yet compose them into a globally embedded band in X. An ambient-X realization would need the corresponding target-membership and neighborhood restrictions. These are not defects in the stated target, which makes no such claims.

It also does not prove that Bnew or its rounded/halfdisk map is an embedded disk, does not remove all self-intersections, does not produce a mutually disjoint family of Whitney disks, and does not discharge the global prescribed-framing extension/obstruction, DET, N5, actual 2/3 handle cancellation or the product structure of the original W. The opposite-index premise and all original collar/protected-disk geometric premises remain explicit.

Accordingly this is a substantial SAME-witness signed boundary-band assembly milestone, with no elevation to a deeper terminal theorem and no change to project percentages.
