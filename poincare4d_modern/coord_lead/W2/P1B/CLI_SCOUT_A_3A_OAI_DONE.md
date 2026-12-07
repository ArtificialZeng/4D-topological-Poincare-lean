# CLI_SCOUT_A_3A_OAI — DONE (Outcome B: Compiled Obstruction)

- **Authority**: Claude Lead Msg 22 §1–§2 (`16:56Z`), 45-min time-boxed Scout A.
- **Outcome**: **Outcome B (COMPILED OBSTRUCTION)** — upstream OAI tower-deepening machinery CANNOT close Pillar B `3A`, nor eliminate any remaining open piece of Prop. 18.1 `Step 1 / Step 2 / Step 3`.
- **Lean Module**: `Poincare4DModern/Core/OAI_SwarmReuseScout_A_01_TowerDeepeningObstruction4D.lean`
- **Compiled `.olean`**: `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmReuseScout_A_01_TowerDeepeningObstruction4D.olean`
- **Build Command**:
  ```zsh
  zsh ../tmp/lean_slot_exec.sh zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmReuseScout_A_01_TowerDeepeningObstruction4D.lean
  ```
- **Verification**: `exit 0`, **0 warnings**, **0 `sorry`**, **0 banned tokens**, all 12 theorems strictly `[propext, Classical.choice, Quot.sound]`.

---

## Executive Answers to Msg 22's Two Questions

### Question 1: Relative to smaller `U ⊆ T6.W` (avoiding obstacles), do our proved inessential-neighborhood lemmas give `Realizable T6.tower U` and `HasInessentialNeighborhood U T6.tower.support`?

1. **`TowerModel.Realizable T6.tower U` — YES (for outer collar, foreign `H5.U l`, and `OG.obstacleWExt`):**
   - Proved unconditionally in `scoutA_t6_exists_realizable_avoiding`: via `swarm_inward_neighborhood_avoiding`, every `T6 : P1BDirectRerootedSixLevel D H5.U k` admits an open `U ⊆ T6.W` satisfying `TowerModel.Realizable T6.tower U` while avoiding `T6.collar.collarMap '' outerCollarClosedHalf`, `OG.obstacleWExt`, and every foreign room `H5.U l` (`l ≠ k`).
   - *(Note on dual spheres: `U` can also avoid foreign `D.Q.dual l` (`l ≠ k`) and `D.Q.dual k` outside `D.Q.patch k`, but cannot avoid the unique transverse hit point of `D.Q.dual k` on Stage 1 `r₁.surface.interiorImage ⊆ T6.tower.interiorSupport ⊆ U`.)*

2. **`HasInessentialNeighborhood U T6.tower.support` — STRICT NO (two independent compiled obstructions):**
   - **Obstruction 1 — Logical Contradiction with `Realizable` (`scoutA_realizable_not_hasInessentialNeighborhood`, `scoutA_t6_realizable_not_hasInessentialNeighborhood`)**:
     For ANY `x : Tower` and ANY `U : Set complexTwoSpace`, `TowerModel.Realizable x U → ¬ HasInessentialNeighborhood U x.support`. By `OAIBridge.attachingBoundary_notMem_of_inward`, `InwardBoundary x.attachingBoundary U` forces `x.attachingBoundary.chart (1, 0) ∉ U`, whereas `HasInessentialNeighborhood U x.support` requires `x.support ⊆ A ⊆ U`.
     *(In `OAI/TowerModel/Realization.lean:162–172`, `CompressionCriterion` is applied only to trimmed child towers in `N i ⊆ U`, and `HasInessentialNeighborhood (N i) y.support` comes from truncating an already-embedded extra `.partiallyCapped` bottom stage via `Admissible.inessentialNeighborhood_truncate`, never from `Realizable` on the same `U`.)*
   - **Obstruction 2 — Genuine Topological / `π₁` Obstruction on `T6.W ⊇ T6.tower.support` (`scoutA_not_hasInessentialNeighborhood_of_circleRetract`, `scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract`, `scoutA_concrete_modelTower_not_hasInessentialNeighborhood`)**:
     Our proved lemmas `p1bStep3_tower_hasInessentialNeighborhood` and `p1bStep3_tower_inessential_with_caps` (`Step3_Stage0Prep4D.lean:219–279`) ONLY establish `InessentialIn W_pi1 U_in` inside the **enlarged 3-hop manifold room** `W_pi1 = T6.Φ '' T6.W ∪ ⋃ t, O_t t ⊆ M`, using the external immersed Level-7 caps `cap7 t` that **leave `T6.Φ '' T6.W` and `H5.U k`** and mutually intersect across `k ≠ l`. They NEVER establish `InessentialIn` inside `T6.W ⊆ ℂ²` (nor inside `T6.Φ '' T6.W`).
     Formally, `HasInessentialNeighborhood W T.support` forces every terminal circle `(T.terminalBoundary t).circle` to bound a `SpanningDisk` inside `W`, which is refuted whenever `W` admits a continuous map `proj : C(W, unitCircle)` with nonzero winding degree `n ≠ 0` on `(T.terminalBoundary t).circle`. This is witnessed unconditionally in `ℂ²` on `scoutA_modelOpen := {p | p.2 ≠ 0}` for both the Stage-6 model punctured torus + `.first` cap and an actual admissible OAI `Tower`.

---

### Question 2: Can `exists_realization_at_depth`, `AmbientTowerDomain.exists_tower_family`, or any other upstream OAI tower-deepening module yield `HasLevels Tower.cappingPattern` or close `3A` / any open piece of Prop. 18.1 `Step 1 / Step 2 / Step 3`?

**STRICT NO — four independent structural/compiled obstructions:**

1. **Key Architectural Clarification — Why the 5 `SurfaceSpine`/`TowerModel` Modules Look "Zero-Referenced" in `Poincare4DModern`:**
   - `CompressSurface.compress_surface`, `StripIsotopies.exists_collarCompression`, `TowerCompression.compress_tower_of_surface_and_collar`, `TowerModel.Realization.exists_realization_at_depth`, and `TowerModel.Existence.arbitraryDepth_of_compressionCriterion` are **NOT** unused tower builders!
   - They are **already wired downstream** inside `vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/CommonExterior/RootModel.lean:77` (`arbitraryDepth_of_compressionCriterion SurfaceSpine.compress_tower`) → `CommonExterior.fill_tower_disk` → `OAIBridge.exists_local_flat_disk_of_openEmbedding_tower` (`LocalTowerDisk`) → `Poincare4DModern/Core/OAITowerWhitneyBridge4D.lean:217`!
   - **Output-type mismatch**: `exists_realization_at_depth` outputs `StageRealization p U h.tower.support n` (a depth-`n` `IteratedCut` of solid tori on a *shallower* `CoreTower x l` for Freedman/Quinn shrinking), NOT a deeper `Tower` or `HasLevels Tower.cappingPattern`. It *consumes* an already-deep embedded tower in `ℂ²` to produce a flat topological disk; it cannot construct or separate Level-7 caps in `M`.

2. **Exact Level-Pattern Obstruction (`scoutA_hasLevels_unique_of_nonempty_terminal`, `scoutA_sixLevel_not_oai_deepening_patterns`)**:
   - Whenever `T.HasLevels p1bSixLevelBodyPattern` (`[.uncapped, .uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped]`, only **1** `.partiallyCapped` stage) and `Nonempty T.Terminal` (at least one Stage-6 handle / Stage-5 cap double point — the entire nontrivial regime of `3A`), `T.HasLevels` is uniquely `p1bSixLevelBodyPattern` and **provably fails** every OAI tower-deepening / disk-filling pattern:
     - `¬ T.HasLevels Tower.cappingPattern` (needs `[.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]`: **2** `.partiallyCapped`),
     - `¬ ∃ d, T.HasLevels (TowerModel.paddedPattern d)` (`SupportsTower` / `arbitraryDepth_of_compressionCriterion`: ends in **2** `.partiallyCapped`),
     - `¬ ∃ l n, TowerModel.RealizesDepth l n ∧ T.HasLevels (l ++ TowerModel.terminalPattern)` (`exists_realization_at_depth`: ends in **3** `.partiallyCapped`!),
     - `¬ ∃ ps, T.HasLevels (.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped]))` (`Tower.Admissible.extend_over_pair`: ends in **2** `.partiallyCapped`).

3. **The 1-vs-2 `.partiallyCapped` Pinch on OAI's Internal Deepener `PairedBoundaryData` / `CollaredTower.exists_admissibleCaps` (`scoutA_uncapped_not_admissibleCaps_pattern`, `scoutA_t6_paired_pinch`)**:
   - Even though Stage 1 of `T6.tower` inside `T6.W` DOES have `CollarPair` → `PairedBoundaryData`, OAI's `PairedFamilies.exists_paired_inessential_towers` (the engine inside `Admissible.extend_over_pair`) requires `CollaredTower.exists_admissibleCaps` (`NewCap.lean:124`), which needs BOTH `y.tower.HasLevels ((.uncapped :: l) ++ [.partiallyCapped])` AND `HasInessentialNeighborhood V y.tower.support` inside `V ⊆ T6.W`.
   - On any Stage-1 child `h₁ := dec.h₁ i₁` (`[.uncapped^4, .partiallyCapped]`):
     - **Truncating Stage 6** (`Admissible.inessentialNeighborhood_truncate`) succeeds in proving `HasInessentialNeighborhood V y.support`, **but** destroys the sole `.partiallyCapped` stage so `y` fails `(.uncapped :: l) ++ [.partiallyCapped]` (`scoutA_uncapped_not_admissibleCaps_pattern`).
     - **Keeping Stage 6** preserves `(.uncapped :: l) ++ [.partiallyCapped]`, **but** `HasInessentialNeighborhood V h₁.support` fails whenever a Stage-6 `.second` terminal circle admits a nonzero-winding `S¹`-retract in `V ⊆ T6.W`! (Geometrically, the immersed disks `exists_diskFamily` built from Stage 6 have double-point loops equal to Stage 6's uncapped `.second` circles, which remain essential in `T6.W` until Level-7 caps are placed inside the same chart — which IS `3A`!)

4. **`AmbientTowerDomain.exists_tower_family` Obstructions (`scoutA_ambientTowerDomain_not_of_circleRetract`, `scoutA_ambientTowerDomain_obstructions`)**:
   - **Compact-collar failure**: `OAIBridge.ambientTowerDomain_not_compact_collar` refutes any compact collar `(a i).support` (ruling out `T6.L`).
   - **Ambient simple-connectivity (`InessentialIn V V`) failure**: `AmbientTowerDomain.inessential` demands `InessentialIn V V`, which is refuted on ANY open `V ⊆ ℂ²` carrying a loop with a nonzero-winding `S¹`-retract (proved unconditionally on `scoutA_modelOpen = {p | p.2 ≠ 0}` and for any `V ⊆ T6.W` containing such a terminal circle of `T6.tower`).
   - **`admitsCornerTori` failure**: requires unboundedly many pairwise-disjoint embedded `TorusFillings` inside `V \ W` avoiding any compact `L ⊆ V`, with each torus's two coordinate circles individually nullhomotopic inside `V \ (W ∪ other tori)` — unavailable in a bounded regular neighborhood `T6.W ⊆ H5.U k` in an arbitrary 4-manifold `M`.

5. **Audit Against Every Remaining Open Piece of Prop. 18.1 `Step 1 / Step 2 / Step 3`**:
   - **`Step3_Close3A_03_Step1Assembly4D.lean`** (`P₁`, `P₂`, `P₃`): all operate on external `cap7_gp`, smooth height-4 gropes `SmoothModelGrope4D`, and immersed Stage-2/Stage-3 dual spheres in `M` (`W_pi1_clean`, mixed-chain radii `(3,10)` / `(7,24)`). None live in a single `ℂ²` chart with two `.partiallyCapped` stages or `InessentialIn V V`.
   - **`Step3_Sub1BCClose_05_Step2Assembly4D.lean`** (`P₁`, `P₂`): smooth approximation/general-position/balancing of `F_cont` in `M` (`(11,38)`) and Rodrigues framing splicing + paired `S_clean` clearing (`(12,40)`). Global twisting & assembly are already unconditionally closed in `05_Step2Assembly4D`.
   - **`Step3_P181S3_02_TopDownAssembly4D.lean`** (`P₂` only; `P₁` & `P₃` already closed): handle dual factory & Stage-3 clearing operator `clearStage3` in `M`. Global `Nat.rec` separation loop is already unconditionally closed in `02_TopDownAssembly4D`.
   - **`OAIBridge/NoncompactPasting.lean` (`pasteLocallyFinite`)**: topological homeomorphism pasting (already lifted to `SmoothDiffeo4D.pasteLocallyFinite` by Scout B for F3); does not replace smooth 4D dual-sphere tubing, balancing, or framing splicing in `3A`.

---

## Verbatim `#print axioms` Output

```text
'Poincare4DModern.Core.scoutA_t6_exists_realizable_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.scoutA_realizable_not_hasInessentialNeighborhood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_not_hasInessentialNeighborhood_of_circleRetract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_concrete_modelTower_not_hasInessentialNeighborhood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_hasLevels_unique_of_nonempty_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_sixLevel_not_oai_deepening_patterns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_uncapped_not_admissibleCaps_pattern' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_t6_paired_pinch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.scoutA_ambientTowerDomain_not_of_circleRetract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_ambientTowerDomain_obstructions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.scoutA_oai_towerDeepening_obstruction_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Recommendation to Lead
**Keep `3A` on the Prop. 18.1 `Step 1 / Step 2 / Step 3` lane** (where `Step 0` and `Step 3 P1, P3` are already closed and `Step 3 P2`, `Step 2 P1/P2`, `Step 1 P1/P2/P3` are isolated smooth 4D surgery pieces). Do NOT divert effort into trying to feed `T6 k` into OAI's `TowerModel` / `SurfaceSpine` / `CornerTori` tower-deepening machinery — it is already wired post-`3A` via `fill_tower_disk` (`OAITowerWhitneyBridge4D`), and applying it pre-`3A` hits compiled logical, topological (`π₁`), pattern (1 vs 2/3 `.partiallyCapped`), and `AmbientTowerDomain` obstructions.
