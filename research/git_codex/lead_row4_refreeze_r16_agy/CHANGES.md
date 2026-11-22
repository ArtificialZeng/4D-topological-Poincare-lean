# Revision R2 Changes to Frozen Row 4 Statements (`R4DStatements.lean` → `R4AStatements.lean`)

Frozen source preserved unchanged: `integration/research/git_claude/lead_row4_design/source/R4DStatements.lean`
(SHA-256 `25b5ce6751e65bd6fd5eebb92639abeb5d0872f78819d1c9ba9637317ee335a7`).
Revision R2 lives in `source/R4AStatements.lean` (frozen SHA-256
`0f394c3ae37a6595055fc59dc2631b2b1d9a099f7318f12333bcfb0015e66f3d`, recorded in `STATEMENT_FREEZE.sha256`)
under namespace `Poincare4D.Row4Design.R2`, importing only `R4DStatements`. Every one of the other 22 Row 4 target
`Prop` definitions is re-exported verbatim by `abbrev` (verified definitionally equal via `rfl` in `R4AAudit.lean`).

Only the **6 declarations** depending on `SubTower` or `Graft` change, implementing lead decisions D1 and D2.

---

## 1. D1: `SubTower` and `subTowerTarget`

### `SubTower`
- **Old (`R4DStatements.lean:209–222`):** 9 fields: `tree`, `tower`, `pin`, `into`, `embedding`, `range_eq`,
  `smooth : letI := tower.smoothStage.charts; letI := G.smoothStage.charts; SmoothEmbedding4 into`,
  `spine_eq`, `root_eq`.
- **New (`R4AStatements.lean`):** 8 fields: `tree`, `tower`, `pin`, `into`, `embedding`, `range_eq`,
  `spine_eq`, `root_eq` (exact same field types as `Row4Design.TopologicalSubTower`).
- **Why smallest:** `Poincare4D.B7A.not_subTowerTarget` (`lead_b7a_pinned_counterexample`) proves the single
  ambient `smooth` field is incompatible with `range_eq` at the depth-0 real rim (`not_smoothEmbedding4_of_exact_branch_range`,
  `not_injective_of_halfSpace_bounds`). Deleting ONLY `smooth` retains `tower.smoothStage` (needed by child
  reembeddings `Reembedding (P a).tower m`), `pin`, `embedding`, `range_eq`, `spine_eq`, and `root_eq`;
  block-interior smoothness stays as the separate proved theorem `actualSubTower_block_interior_smooth`
  (`B7A.into_block_interior_smooth`). Neither `theorem42Strong_of` nor `theorem44Strong_of` ever reads `SubTower.smooth`.

### `subTowerTarget`
- **Old (`R4DStatements.lean:224–226`):** `∀ Q m G, BlockPin G → ∀ a, Nonempty (Row4Design.SubTower G a)`.
- **New (`R4AStatements.lean`):** `∀ Q m G, BlockPin G → ∀ a, Nonempty (R2.SubTower G a)`.
- **Why smallest:** Identical quantifier structure; only the record type updates from `Row4Design.SubTower` to `R2.SubTower`.

---

## 2. D2: `Graft`, `graftTarget`, `graftPi1Target`, and `addendumSevenTarget`

### `Graft`
- **Old (`R4DStatements.lean:229–233`):**
  ```lean
  structure Graft ... where
    whole : Reembedding G (m+1)
    upper_eq : whole.into.into '' upperPart whole.tree (m+1) =
      ⋃ a, (P a).into '' range (J a).into.into
  ```
- **New (`R4AStatements.lean`):**
  ```lean
  structure Graft ... where
    whole : Reembedding G (m+1)
    collar : ∀ a, C(Stage (P a).tree m, Stage Q (m+1))
    collar_embedding : ∀ a, IsEmbedding (collar a)
    collar_range_sub : ∀ a, range (collar a) ⊆ range (P a).into
    collar_spine : ∀ a (j : Fin (m+1)) (x : Stage (P a).tree m),
      x ∈ lowerSpine (P a).tower.spines j → collar a x = (P a).into x
    collar_avoids_boundary : ∀ a,
      Disjoint (collar a '' range (J a).into.into) (physicalBoundary Q (m+1))
    upper_eq : whole.into.into '' upperPart whole.tree (m+1) =
      ⋃ a, collar a '' range (J a).into.into
  ```
- **Why smallest:** `Row4Design.not_nonempty_graft_of_root_seam` (`lead_b7b_exact_graft_boundary`) proves the
  uncompressed image `(P a).into '' range (J a).into.into` contains the depth-0 seam rim point `C.Γ (0, s.delta)`
  on `physicalBoundary Q (m+1)` outside `range (rootMark Q (m+1))`, contradicting `whole.into.boundary_meet`.
  Replacing `(P a).into` in `upper_eq` by a collar-compressed branch embedding `collar a` (so the compressed child
  embedding is `collar a ∘ (J a).into.into`, coupling `W` directly to `J a`) with:
  1. `collar_embedding` (child embedding property),
  2. `collar_range_sub` (upper containment `W.whole.into.into '' upperPart ... ⊆ ⋃ a, branchSet Q m a`),
  3. `collar_spine` (fixes all child lower spines pointwise, preserving spine agreement),
  4. `collar_avoids_boundary` (removes the depth-0 boundary collision directly),
  5. `upper_eq` (exact union of compressed child ranges)
  is the smallest geometric replacement realised verbatim by `B7Theorem42Actual.actualPlacement` (`B7BPastedBranch.canonical`
  + `B7AdjustedChild`), without importing `SeamCollar` or baking `π₁` conditions into `Graft`.

### `graftTarget`, `graftPi1Target`, `addendumSevenTarget`
- **Old (`R4DStatements.lean:236–249, 391–398`):** quantified over `Row4Design.SubTower` and `Row4Design.Graft`.
- **New (`R4AStatements.lean`):** identical types and conclusions, updating ONLY `SubTower` and `Graft` to `R2.SubTower` and `R2.Graft`.
- **Why smallest:** Zero change to conclusions (`AgreesUpTo`, `Negligible`, `BasedImageContainment`, `∃ R : Reembedding G 6, ...`);
  all assembly theorems `theorem42Strong_of`, `theorem44Strong_of`, `row4_of_leaves` preserve their exact original conclusions.
