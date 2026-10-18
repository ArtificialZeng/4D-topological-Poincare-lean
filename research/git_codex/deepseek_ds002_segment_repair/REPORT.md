# DS002 whole-segment draft repair — AUTHOR FINAL PASS

The copied DeepSeek draft has been repaired and independently fresh-compiled
within this Codex scope. Attribution remains **DeepSeek original mathematical
draft + Codex native Lean repairs + root/Codex geometric proof guidance**.
This is author repair evidence, not nonauthor/Claude/integration acceptance.
No DeepSeek worktree/source, old cache, shared math, or Git was modified.

Original draft SHA: `74828db212b3f3820971ed7635c84f2c9192546bdc52ea92f0d250025f0eaa26`.
Repaired source SHA: `2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a` (362 lines).
Fresh object SHA: `88a527134757f6126d1e7aeb3675ae1ab65cd40b175a92fc9e47c702b1b17e0d`.
`draft-snapshot.txt`, `draft-source-lock.json`, and `DRAFT_DIFF.patch` preserve
the exact original and every repair. All 11 declaration headers (10 theorem
statements plus E4 abbreviation), and imports, are byte-identical; the exact
comparison is in `statement-comparison.json`. No geometry hypothesis or output
was weakened or replaced by an input certificate.

## What is actually proved

`Freedman4D.exists_vertex_avoiding_forbidden_segments` constructs z in an
actual open convex subset of EuclideanSpace ℝ(Fin4), given DISTINCT original
endpoints a,b and a finite family of original closed affine segments avoiding
a,b. It returns both WHOLE new leg containments in U, avoidance of EVERY WHOLE
old segment, noncollinearity, the explicit affine-span exclusions, and exact
new-leg intersection `{z}`. The draft already returned the two entire-leg
containment fields, so no redundant containment corollary was needed.

This is a real improvement over the earlier finite-POINT path theorem: the
finite obstacles now include every point of each supplied affine segment.
The actual vertex is produced by excluding finite proper closed affine spans
of dimension≤3 in E4. Segment collisions then force membership in an excluded
span; a second common new-leg point forces collinearity. Full proof/limits:
PROOF_NOTES.md. It still does not construct the parameterized injective Path,
locally-flat charts, global proper rays, compatible TOP chart-stage geometry,
or normal tubes. No global DS002/S2 credit is claimed.

## Minimal repairs and tests

Three fragile/nonexistent finite-index existential simplifications were
replaced by the real native `Matrix.range_cons` / `Matrix.range_empty` set
identities. A `ring` invocation after `field_simp` had already closed the goal
was removed. One already-unused membership simp argument was removed. These
are the complete source changes; all statements and the actual geometric
argument remain the original draft's.

Calibration uses the NONDEGENERATE obstacle segment between 2e0+e1 and
2e0−e1 with original new endpoints0,e0 in ball0 4. The main theorem supplies
a real vertex with both leg containments, whole-segment avoidance, exact
intersection and noncollinearity. A second example instantiates Empty ι and
still produces a noncollinear vertex. The six named instance definitions/
proof terms passed strict standard-three-axiom and safety queries.

Official Lean4.35.0 final empty-prefix fresh1/all22:
**zero diagnostics**, standard three axioms only, no axiom/unsafe/partial/
implemented_by declarations. Actual census: 11 ordinary
nonprivate/noninternal constants (10 theorems and E4),
11 internal generated constants,
0 private-name constants. Complete native ownership census is
recorded, not a namespace-prefix approximation.

Actual loader 4854, with the new target taken only from
`evidence/objects/SegmentAvoidance.olean`; 4853 prior
physical source/main pairs exactly match the frozen inherited peer bank.
9748 selected source/object/control hashes fixed before/after.
No old dependency closure was rebuilt or newly reviewed; all historical
prerequisite acceptance limits remain unchanged. The original DeepSeek draft
hash was checked before and after. The first development compile's unused-simp
warning and the first calibration's already-closed-goal error remain preserved;
final development and formal source/reader passes are zero diagnostics.

Source/evidence are frozen pending nonauthor review and root's decision.
