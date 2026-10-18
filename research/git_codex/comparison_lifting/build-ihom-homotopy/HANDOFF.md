# Genuine internal-hom homotopy

Official Lean 4.35.0 complete source compile `attempt03` exited 0 with empty diagnostics. The public terminal axiom reader exited 0, with only `propext`, `Classical.choice`, `Quot.sound`. Source SHA256 `529920eb88b9fb3a2f826e52f06983d46e113d86285a55112b2fd85e0bb923e2`, 57 lines.

`LashofSimplicialHomotopy.mapInternalHom (K : SSet) (H : SSet.Homotopy f g)` constructs `SSet.Homotopy ((ihom K).map f) ((ihom K).map g)`. Its underlying map is the curry of the associator inverse, evaluation tensored with the interval identity, and the original H. Both endpoint identities are proved from the actual original H. No desired homotopy/equivalence is supplied as an additional hypothesis.

Use prefix `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/comparison_lifting/build-ihom-homotopy/objects` with official `lib/lean` first, as in RESULT.json. Five genuinely missing pinned reference modules were compiled here; their precise original-source/object pairs are recorded in `fresh-reference-source-object-pairs.json`. No shared cache was modified. No inherited all-owned audit was repeated. Existing main-to-groupoid source is separately frozen under build-homotopy; this scope does not duplicate the mapping-vertex/edge conversion being implemented by the other agent.

The initial missing-reference attempt and subsequent ordinary elaboration attempts are retained. This is author verification, not nonauthor or reciprocal acceptance. No Git operations.
