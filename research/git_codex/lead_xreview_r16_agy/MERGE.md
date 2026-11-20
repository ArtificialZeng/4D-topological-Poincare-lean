# Canonical Merge Plan (Row 4 R2 & Retained Geometry R4)

## 1. Row 4 Revision 2 — Canonical: `R4X` (`lead_row4_refreeze_r16_cx`) **WITH 2 MANDATORY CHANGES**
- **Why `R4X` base (not `R4A`):** `R4XStatements.lean` aliases `Row4Design.TopologicalSubTower` directly (`:29-30`, zero B7 type duplication), exports all 43 unaffected `R4DStatements` declarations (`:20-26`), and ties `ChildCollar` to the actual `B7BBranch.pasted` compression (`:38-62`), whereas `R4A.Graft.collar` (`R4AStatements.lean:82-88`) is an arbitrary `IsEmbedding` lacking exterior-`π₁` provenance.
- **Mandatory edits to `R4XStatements.lean` before ratification:**
  1. Change `CompressedUpper.upper_subset` (`⊆`, `:69`) to **equality** `upper_eq` (`=`). Containment `⊆` makes `graftPi1Target` FALSE (`S¹ × D³` sub-handle counterexample in `REVIEW_ROW4.md` §2.1); `R4XInhabit.actualUpper_image` (`:73-76`) already proves `=`.
  2. Add spine protection (`CoreAxis` / fixing child lower spines pointwise, as in `R4AStatements.lean:85-86`) to `ChildCollar` (`:38-49`), required by `B7ExteriorComparison.compressedChild_localNegligible` (`B7ExteriorComparison.lean:53`).
  *(Lead watchpoint shared by both `R4X` and `R4A`: neither constrains the root block `T₁¹`; decide before dispatching universal `graftPi1Target`.)*
- **Port from `R4A` (`lead_row4_refreeze_r16_agy`):**
  - `actualSubTower_block_interior_smooth` (`R4AInhabit.lean:57-68`), `row4_of_remaining_leaves` (`:82-91`), concrete stage-3 host `unaryTower3` (`:230-237`), and explicit refutation-resolution theorems `refutation1_resolved` (`:72-79`) & `refutation2_resolved` (`:254-262`).

## 2. Retained Geometry R4 — Canonical: `RGX` (`lead_retained_geometry_r4_cx`) **ACCEPTED AS-IS**
- **Why `RGX` (not `RGA`):** `RGXStatements.lean` (80 lines, pure `PlacementSanityR3` import) avoids mixing legacy R1/R2 bridges and `ActualSBDefiningData` into the frozen contract; `RGXAudit.lean:109-148` mechanically verifies field-by-field R3↔R4 identity (`R3_FIELD_COMPARISON_PASS`); `RGXLocalCollar.lean` ports and proves `localCollarTargetR4_holds` (`:132-134`), which `RGA` omitted; and `RGXActual.lean` closes `retainedGeometryR4_explicit` unconditionally plus the `CertifiedOffLimitCompatibility` reduction in one file.
- **Port from `RGA` (`lead_retained_geometry_r4_agy`):**
  - Real consumer theorem instances `beta_geometry_iff_interiorConditions_r3`, `beta_recognition_of_compact_core_r3`, `jointAssociation_beta_common_instantiation_r4`, `sourcePlacementR4_retainedStage_openEmbedding_r2` (`RGAConsumerExamples.lean:35-91`).
  - Leaner R1 adapter (`FiniteSpinesAssembly.allNodeSpines` + `pullbackChartedSpace`, `RGAAdapters.lean:46-81`).
  - `RGACertifiedCompat.certOffChart_compat` (`:97`, proving geometric `ActualCertifiedStageCompat → CertifiedOffLimitCompatibility`), `RGASanity.regular_subset_intrinsic` (`:114`), and `RGAActualRetained.exists_actualSBDefiningData_with_retainedGeometryR4` (`:68-73`).

## 3. B2 R2 / PROMPT3 Action Item
- Accept R2 (`B2CStatementsR2.lean`) as an intermediate milestone only; **amend PROMPT3 R1–R2** before freezing R3 to require: (a) saturation inside `closure D.N` itself + `frontier Z.carrier ⊆ D.N`, (b) `S.f '' Crit S ⊆ (δ, 1 - δ)` band separation from the horizontal collars (so `hOld` and `B2CMarkedTrajectoryCutoff` hold), and (c) `EqOn C.strip.V S.V D.N` (see `REVIEW_B2R2.md` §2.3–2.4).
