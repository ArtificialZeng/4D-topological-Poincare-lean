# DS-002: correct the target and move from points to whole segments

The first run produced a real finite-point avoidance lemma. It compiled on the author's official4.35 gate (all9owned declarations); independent review is in progress. Preserve its source SHA `3404e541d8b999562eeafe038616805837d6e0868de72c963b5c19159f220005`; do not overwrite frozen evidence or retrospectively claim more than its Path/JoinedIn conclusion.

Two specification corrections from Codex and its independent reader:

- A locally-flat ray chart requires exact set equality with the coordinate axis locally (half-axis at the endpoint), not merely containing a neighborhood in some line. A local chart is an OpenPartialHomeomorph or a homeomorphism between open subsets, not a global M≃ℝ⁴.
- Avoiding finitely many points does not avoid whole earlier arcs/rays. There is currently no proof reducing their intersections to that finite set. The first result also does not return an injective path. Injectivity of a closed-interval path with prescribed endpoints requires a≠b, absent from the old constant-path case.

The next substantive chart-local target, in a NEW source file preserving the old proof, is:

For an open convex U⊂E4, finitely many closed affine segments [u_i,v_i], and DISTINCT a,b∈U outside all those segments, produce z∈U with a,z,b noncollinear; both closed segments [a,z] and [z,b] avoid every whole forbidden segment; their mutual intersection is exactly {z}. Then construct the corresponding injective two-segment Path a b in U avoiding the whole finite union. It is acceptable for this bounded attempt to prove the actual geometric vertex/segment conditions first and leave the parameterized injection lemma explicitly open.

Suggested actual construction: choose z in U outside the finite union of affineSpan{a,u_i,v_i}, affineSpan{b,u_i,v_i}, and affineSpan{a,b}. Every forbidden span has dimension at most2<4, so it has empty interior; a finite union of closed proper affine subspaces cannot cover nonempty open U. If [a,z] meets [u_i,v_i] at q, q≠a by the endpoint avoidance assumption; solve the affine segment parameter to conclude z∈affineSpan{a,u_i,v_i}, contradiction. Symmetrically for b. Noncollinearity gives [a,z]∩[z,b]={z} and the two-piece injection.

Reuse the reference library's actual finite general-position/affine span lemmas where available. This argument requires no new global smooth/PL atlas. However, it still does not prove that previously drawn arbitrary TOP arcs have affine-segment images in a common new chart; that remains an explicit later chart-transition/gluing obligation. Do not erase it from the global target.

Scope remains only DS-002's directory in deepseek-2. Record corrected target prose in a new NEXT_TARGET.md, not by silently rewriting the earlier audit snapshot. Run actual official Lean and all-owned axiom audit. No wrapper-only deliverable and no global-ray completion claim.
