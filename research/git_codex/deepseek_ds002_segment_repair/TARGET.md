# DS002 whole-segment draft repair

Attribution: original 366-line DeepSeek DS002 draft; Codex ordinary Lean
repairs in this isolated directory; root/Codex geometric finite-affine-span
proof plan. Original DeepSeek worktree/source and Git remain unchanged.
The original exact bytes and SHA are retained in draft-snapshot.txt and
 draft-source-lock.json; all changes in DRAFT_DIFF.patch.

Actual target: Freedman4D.exists_vertex_avoiding_forbidden_segments in genuine
E4=EuclideanSpace ℝ(Fin4). Given an open convex U, finite u/v segment family,
distinct a,b∈U outside EVERY WHOLE forbidden segment, construct actual z∈U,
whole [a,z]⊂U and [z,b]⊂U, z off affine line(a,b), z off each required affine
span, both WHOLE legs avoiding each WHOLE forbidden segment, intersection
exactly {z}, and ¬Collinear ℝ {a,z,b}. No vertex/avoidance certificate input.

The draft already RETURNS both entire-leg U containments in its main theorem,
so no redundant containment wrapper is added. It deliberately does not yet
construct a parameterized injective Path, local-flat charts, global proper
rays, TOP chart-transition control, or normal tubes. No such claim is made.
This is a real next strengthening beyond the accepted finite-point path lemma,
not a completed DS002 global ray producer.

Minimal repairs planned: replace nonexistent Fin.exists_fin_three/four and
set-order normalizations by the real native Matrix.range_cons/range_empty
API; remove a ring call after field_simp has already closed its goal; update
a deprecated simp name if present. Preserve every mathematical hypothesis and
conclusion and the actual finite proper-affine-subspace vertex argument.
