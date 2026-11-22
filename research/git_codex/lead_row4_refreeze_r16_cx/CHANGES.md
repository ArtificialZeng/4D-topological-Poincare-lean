# Row 4 revision 2 changes

The frozen baseline is integration’s `research/git_claude/lead_row4_design/source/R4DStatements.lean`.
The revision lives in `Poincare4D.Row4Revision2`. Unaffected statements and their supporting data are re-exported from the frozen module, so they refer to the original declarations.

| Declaration | Frozen contract | Revision 2 and reason |
|---|---|---|
| `SubTower` | Exact closed branch image and ambient `SmoothEmbedding4 into`, with a pinned geometric source. | Alias of `Row4Design.TopologicalSubTower`. Its fields are the original fields with the ambient `smooth` projection removed. The child still has `tower.smoothStage`, and all branch, embedding, spine and root-mark data remain. `B7A.not_subTowerTarget` refutes the conjunction of the original smoothness and range clauses. |
| `Graft` | `whole : Reembedding G (m+1)` and `whole.into.into '' upperPart whole.tree (m+1) = ⋃ a, (P a).into '' range (J a).into.into`. | Same `whole` type and `upper : CompressedUpper P J whole.into`. The new clause is `whole.into.into '' upperPart whole.tree (m+1) ⊆ ⋃ a, range ((upper.collars a).childMap (P a) (J a))`. It removes the forced inclusion of the uncompressed physical rim, which `Row4Design.not_nonempty_graft_of_root_seam` contradicts using `boundary_meet`. |
| `subTowerTarget`, `graftTarget`, `graftPi1Target`, `addendumSevenTarget` | Quantify over the original `SubTower` and, where applicable, `Graft`. | The bodies are verbatim. They now resolve those two names to the repaired types. In particular, the π₁, negligibility, agreement and seven-stage conclusions are identical. |

`ChildCollar` records the actual seam chart at depth zero, its port, the strip height strictly below the collar extent, and a scale strictly between zero and one. `ChildCollar.childMap` applies the existing `B7BBranch.pasted` map to the original inclusion composed with `J.into.into`, corestricted to the original branch. `CompressedUpper` packages this containment on the same `InternalTower` stored in `whole`. This formulation gives the topological clause its own witness before the unchanged smoothness of `whole` is supplied.

Theorem 4.2 strong, Theorem 4.4 strong, and all six Row 4 conclusions use their frozen declarations. The repaired assembly uses the original proof bodies.
