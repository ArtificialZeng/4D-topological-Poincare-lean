# Actual corner chart/frame derivative coherence

Status: AUTHOR_COMPILED. The three new mathematical modules and the all-owned Audit compile with official Lean 4.35.0. This is a concrete pointwise local geometry milestone; the original theorem remains incomplete.

The producer `exists_actual_coherent_framed_corner_charts` invokes the prior whole-image framed producer exactly once. It retains its same C, epsilon, H, hH, F, literal hF vectors, old patch germs, whole-open-square embedding, and old whole-image chart conclusions. It appends `HasCenteredFrameCoherentChart H (openSquare epsilon) F z` at every point z of that same original square. It does not shrink or reselect the patch or frame.

`HasCenteredFrameCoherentChart` gives one actual open partial homeomorphism Psi with H(z) in its source, Psi(H(z))=(z,0), (z,0) in its target, and smooth maps in both directions. Within its source, the zero-normal locus is exactly the range of H restricted to the WHOLE original open square. For each i in Fin 2 it also provides an actual equality hbase: Psi.symm(z,0)=H(z), and transports the inverse manifold derivative along that equality to obtain exactly F.vector z i. The tested vertical model vectors are literally ((0,0),(1,0)) and ((0,0),(0,1)); their conversion into the tangent space at (z,0) uses `NormedSpace.fromTangentSpace.symm`.

## Why the derivative identity is proved

The older abstract `HasActualPatchGermChart` witness omits the forward formula hJF. No compatibility of an arbitrary such witness, or an arbitrary previously retained pair chart, is assumed or asserted. The new fixed-center construction calls the existing `exists_thickening_chart` and retains its true global forward formula J=thickening(alpha,beta,z). It uses alpha(t)=(C.chart(A(t))).2 and beta(t)=(C.chart(B(t))).1 from the same actual curves. The existing nonzero coordinate-velocity facts derive from their true original slice memberships and nonzero actual manifold velocities.

`fixed_center_inverse_normal_derivatives` differentiates that exact forward formula. The two actual vertical columns of the fixed-center mixed-frame derivative are the existing `coordinateNormalVector` values. A genuine manifold chain rule for C.chart.symm composed with J then gives `actualNormalVector` at H(z). Both the normed source and target tangent identifications are retained. The inverse center equality follows from the actual chart inverse law and the prescribed H formula, before any tangent transport is performed. The theorem does not consume a desired inverse-derivative identity.

`exists_centered_frame_coherent_chart` upgrades that same coherent germ to a true whole-image chart. The existing embedding of H on the whole original square supplies an ambient open V whose preimage is exactly the local zero-axis parameter set. Restricting the ambient source to V preserves the inverse total function and its actual derivative. The output target contains the true center. The existing literal hF identity then identifies the derived vectors with the SAME retained F. The generic lemma consumes that produced vector identity, not chart-derivative compatibility as an input.

## Validation and frozen scope

| Module | Successful receipt | Owned declarations |
|---|---|---:|
| FixedCenterChartDerivative | FixedCenterChartDerivative-002 | 15 |
| CoherentCornerPairChart | CoherentCornerPairChart-001 | 4 |
| ActualCoherentCornerChart | ActualCoherentCornerChart-001 | 1 |
| Audit | Audit-001 | all 20 above |

All four selected receipts have exit code 0, identical before/after/current source hashes, and matching current log, object, and environment hashes. The first failed derivative-module attempt is preserved locally as diagnostic history and is not a selected success or a manifest file. The successful derivative-module log contains one unused-section-variable warning for the elementary transport simplification. The two higher mathematical modules have empty successful logs.

The audit enumerates declarations by owned module ID, including generated/private/internal declarations and generated names in imported namespaces. In particular, generated coordinate-velocity and mixedFrameMap equations and actualNormalVector.congr_simp are owned by the new derivative module and are included. It rejects owned axioms, unsafe declarations, partial declarations, implementedBy replacements, and all axioms outside propext, Classical.choice, and Quot.sound. All 20 declarations pass. This local audit is not a new whole-project or dependency audit.

The exact host manifest selects 17 files: the three mathematical sources, Audit, build.py, the frozen environment, four successful receipt/log pairs, REPORT, verification, and READY_FOR_COMMIT. Its 16 non-self files are SHA256-bound. Objects, caches, .gitignore, and failed-attempt diagnostics are excluded. No old mathematical source, Git/index/state, registry, or other agent scope was modified; imported foundations were not rebuilt.

## Dependencies and ownership

The immediate whole-image prerequisite is f3af051be6378ad3550c440541e8744c3d695b5e; root's actual fixed-center IFT/germ prerequisite is fc37a5177f67e4edc5edce8deef1ad92b37cf9c1; the explicit normal-frame prerequisite is 099bbc555aac7ccc148081bc5997326eaa5080ec. The pure mixed-frame argument is DeepSeek DS105 at 3e28724d4e345a25b35dae98701c265aeb51ce3c. DeepSeek DS106 owns the primary generic embedding argument retained by the whole-image prerequisite, with the prior Codex conversion repair and actual consumers. The new exact derivative-coherence proofs and original-data assembly here are Codex work. All prerequisite full host SHAs and source/environment hashes, including DS102, Codex53, DS101, DS104 and immersion0805, are pinned in verification.json and READY_FOR_COMMIT.json. The current environment preserves inherited descriptive metadata; the full committed prerequisite pins in those manifests are authoritative, including the already committed DS104 d4420df43580279a2a9910f42484578c8958cb29.

There is no DS108 import or dependency. The parent separately owns the later sphere-edge tangency assembly.

## Claim boundary

This proves centered coherent chart germs at every point of the same whole original patch. It does not choose a continuous or smooth family of chart germs over the center parameter. It does not produce a global tube, disk, filling, canonical Whitney boundary framing extension, Whitney move, DET, cancellation, product, or Poincare theorem. No claim of semantic acceptance or original-theorem completion is made.

Next: guarded host commit and substantive independent review of this exact frozen candidate. Any DS108 joint consumer belongs to the parent's separate scope.
