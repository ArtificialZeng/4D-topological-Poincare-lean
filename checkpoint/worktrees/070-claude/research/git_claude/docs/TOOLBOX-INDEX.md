# Claude's §7–§8 toolbox — index and status (2026-10-18 ≈14:40Z)

All files in `research/git_claude/shrinking/` (module root = that directory; imports `Poincare4D.FiniteShrinking` from
the canonical library only through `BingShrinking`). Status columns: **author gate** = `tools/lean_check.py`
(`AUTHOR_KERNEL_PASS_PENDING_PEER`, axioms ⊆ {propext, Classical.choice, Quot.sound}, zero diagnostics);
**Codex** = opposite-owner semantic review; **integration** = assembled on `integration` by the orchestrator's kernel
gate. Semantic PASS is *not* kernel verification; see Codex's audit `research/git_codex/claude_gate_queue_audit/REPORT.md`.

| file | task (candidate) | main results | author gate | Codex | integration |
|---|---|---|---|---|---|
| `BingShrinking.lean` | CL-003 (`41d36531`) | `NearHomeomorphism`, `Shrinkable`, Thm 7.1 compact form `nearHomeomorphism_iff_shrinkable` | ✓ | PASS | MERGED |
| `NullShrinking.lean` | CL-003-NULL (`b5254490`) | countable-null + locally shrinkable ⇒ shrinkable (p. 418) | ✓ | PASS | MERGED |
| `MetricCone.lean`, `StarLike.lean`, `StarLikeChart.lean`, `RadialPL.lean`, `StarLikeLevels.lean`, `StarLikeShrinking.lean` | CL-003-STARLIKE (`9a59edf5`) | star-like charts, Lemma 7.1, Thm 7.2 compact form | ✓ | PASS | MERGED |
| `ConePolar.lean`, `FlatCellStar.lean` | CL-004-STARCELL (`53a228d4`) | `IsFlatCellOf`, `IsFlatTwoCell`, flat cells are star-like | ✓ | PASS | MERGED |
| `FlatCellShrinking.lean` | CL-004-FLATSHRINK (`c05f1aec`) | shrinking null families of flat cells | ✓ | PASS | MERGED |
| `RelativeBing.lean` | CL-003-RELATIVE (`de719099`) | `ShrinkableRel`, `NearHomeomorphismRel`, relative BSC (Thm 7.1 Addendum) | ✓ | PASS | MERGED |
| `RelativeFacts.lean` | CL-003-RELFACTS (`7e36dbea`) | Facts 7.1/7.2 (`NearHomeomorphismRel.comp`, `nearHomeomorphismRel_of_comp_eq`) | ✓ | PASS | MERGED |
| `NullShrinkingRel.lean`, `DefiningSequence.lean`, `DefiningSequenceCompact.lean` | CL-003-RELNULL-2 (`4bbadcc0`) | relative countable-null; `DefiningSequenceData`, `ShrinksInside`, `nearHomeomorphismRel_of_definingSequence` | ✓ | PASS | MERGED (snapshots `d019a754`) |
| `Localization.lean` | CL-003-LOCALIZE (`01395dbb`) | `SupportedIn`, `glue_homeomorph`, `nearHomeomorphism_of_supportedIn` | ✓ | PASS | MERGED |
| `WhiteheadModel.lean` | CL-003-TWISTS (`4de7be6e`) | `Ambient = S¹×ℝ×ℂ`, `solidTorus`, `circleShear`, `fibreTwist` | ✓ | PASS | MERGED |
| `NullStarLikeRel.lean` | CL-003-RELSTAR-3 (`8613c5a0`) | relative Thm 7.2 (`nearHomeomorphismRel_of_countableNull_of_starLike/_flatTwoCells`), `IsFlatFourCell`, `nearHomeomorphismRel_of_single_flatFourCell` | ✓ | PASS | MERGED |
| `BoxShrink.lean` | CL-003-BOXSHRINK-2 (`d3968eaa`) | PL `boxShrink` (`0 < R₂` binder), support, closed box compact/connected | ✓ | PASS | MERGED |
| `BoxChartShrinking.lean` | CL-003-BOXCHART (`1671775c`) | `IsOpenEmbedding.exists_transport`, disjoint-support composition, `BoxChart`, `shrinksInside_of_boxCharts_of_move` | ✓ | PASS | MERGED |
| `MoveTools.lean` | CL-003-MOVETOOLS (`8209e5ba`) | `fibreShear`, `boxShrinkIter`, `exists_boxShrinkIter_le_half` | ✓ | PASS | MERGED |
| `Unclasp.lean` | CL-003-UNCLASP (`8c9deab1`) | `whiteheadLoop`, `unclaspTwist/Shear/Shrink/Move`, `exists_unclasp_tube` (Addendum B on the model) | ✓ | PASS | MERGED |
| `StandardStages.lean` | CL-003-STDSTAGES (`82ff733a`) | `OpenPartialHomeomorph.exists_transport'`, `PartialBoxChart`, `shrinksInside_of_standardWhiteheadStages` (Addenda B/D, standard inclusions) | ✓ | PASS | MERGED |
| `FlatPersistence.lean` | CL-003-FLATPERSIST (`d3318ff3`) | `NearHomeomorphismRel.image_flat/_flatTwoCell/_flatFourCell` (Lemma 8.1 interface) | ✓ | PASS | MERGED |
| `Stagewise.lean` | CL-003-STAGEWISE (`89d41817`) | `shrinksInside_of_stagewise[_ball]`: per-stage moves with `ρ k → 0` | ✓ | PASS | MERGED |
| `ScaleJoint.lean`, `FibreContraction.lean`, `CircleContraction.lean` | CL-003-CONTRACT (`14ed1681`) | joint continuity of the PL profile family; `fibreContraction`, `circleContraction` with variable factor (disk-fixing moves of Diagram 8.2) | ✓ | PASS | MERGED |
| `RelUnclasp.lean` | CL-003-RELUNCLASP (`e6a216da`) | `dPlane`, `exists_unclasp_rel`: relative unclasping fixing the transverse plane through `z₀ ∈ P` (Diagram 8.2 on the model) | ✓ | PASS | MERGED |
| `RelStandardStages.lean` | CL-003-RELSTAGES (`710e1736`) | `shrinksInside_rel_of_standardWhiteheadStages`: Lemma 8.1's shrinking for standard inclusions (charted plane fixed, radii → 0, equicontinuity) | ✓ | PASS | MERGED |
| `Theorem81Assembly.lean` | CL-003-ASSEMBLY81 (`7efa3630`) | `NullFamily`, `largeFiberValues_finite_of_nullFamily` (Step 2 glue), `nearHomeomorphismRel_comp₃`, `theorem81_assembly` (Theorem 8.1's formal shape; all geometric inputs as hypotheses) | ✓ | review pending | — |
| `LevelStages.lean` | CL-003-LEVELCRIT (`0daba7a4`) | `levelSet`, `LevelMoveData`, `nearHomeomorphism_of_levelWhiteheadStages`: Theorem 7.4's chart criterion (level sets of a 3-dim Whitehead continuum; Theorem 7.1 directly, `hvert` + `hslab`) | ✓ | review pending | — |
| `LevelMoves.lean` | CL-003-LEVELMOVES (`cc6291c7`) | `tap`/`tapInv`, `levelLift`, `dehnShear`, `levelBoxShrink[Iter]`, `exists_levelBoxShrinkIter_small`: Freedman's lift and twist as explicit homeomorphisms, level-preserving shrink | ✓ | review pending | — |
| `ThetaContraction.lean`, `LevelLoop.lean`, `LevelUnclasp.lean` | CL-003-LEVELUNCLASP (`8b768b45`) | `thetaContraction`; `levelLoop`, `levelTube`, `bHook_mem_of_mem_levelTube`; `levelMove`, `exists_levelMove`, `standardLevelMoveData`, `nearHomeomorphism_of_standardLevelStages` (Theorem 7.4 chart form) | ✓ | review pending | — |
| `LocalLevelUnclasp.lean` | build record (milestone policy) | `shrinksInside_of_chartedTubeMove`; `localTube`, `localMove`, `shrinksInside_of_localLevelStages` (Addendum D for level-type stages: unclasp into the free middle third) | ✓ | — | — |
| `LocalLevelRelUnclasp.lean` | build record | `relPlane`, `Dz`, `relLocalTube`, `exists_localRel` (disk-fixing local unclasping), `shrinksInside_rel_of_localLevelStages` (Lemma 8.1 for level-type stages) | ✓ | — | — |

Statement layer (`research/git_claude/statements/`): `K0Statement.lean` (CL-005-K0-2 `d0f91194`, MERGED),
`TowerConsumerInstances.lean` (CL-005-INSTANCE-3 `53b8680c`, MERGED), `TowerConsumerKinky.lean` (CL-005-KINKY-3
`bc461008`, MERGED); `TowerConsumer.lean` (H6 draft, not submitted — awaits Codex's certified corrected model).

## How the pieces compose (Freedman §8, Theorem 8.1)

- **Step 1 (α₁, type I = generalized Whitehead continua, Addendum D):** `shrinksInside_of_standardWhiteheadStages`
  (stages = charted copies of `solidTorus 1`, next-stage components = charted `standardTube`) →
  `nearHomeomorphismRel_of_definingSequence` → `α₁` ABH. **Input still needed from §6 (D6):** the chart data
  (`CLAUDE-NOTE-20261018-standard-stages-interface.md`).
- **Step 2 (α₂, flat disks α₁(d_i), Lemma 8.1 + Thm 7.2):** `NearHomeomorphismRel.image_flatTwoCell` (flatness
  persists if `α₁` is ABH rel `d_i`) → `nearHomeomorphismRel_of_countableNull_of_flatTwoCells` → `α₂` ABH.
  **Input still needed:** `α₁` ABH rel the disks — the relative shrinking with the hairs (Diagram 8.2: unclasping
  away from `d`, then an isotopy fixed near `d`); `shrinksInside_of_partialBoxCharts_of_move` carries a fixed set
  `A`, but the components meeting `d` need a contraction towards `d ∩ S_n` fixing `d` (model lemma to be built once
  D6 fixes the intersection pattern of the hairs with the disks).
- **Step 3 (α₃, the Q_i, Addenda C/E):** `nearHomeomorphismRel_of_countableNull_of_starLike` once each `Q_i` has a
  star-like chart (`StarLikeChart`). **Input still needed:** the star-like neighbourhoods (mapping-cylinder
  structure of the type II elements; D6).
- **Type III (`D' × D'`):** `nearHomeomorphismRel_of_single_flatFourCell`.
- **Composition:** Facts 7.1/7.2 (`RelativeFacts`), relative boundary statement via `NearHomeomorphismRel`.
- **Compact-to-global:** `Localization.lean` (`glue_homeomorph`, `nearHomeomorphism_of_supportedIn`).

Everything above is kernel-checked Lean on standard axioms at the author gate, and all rows marked MERGED passed the
orchestrator's independent kernel gate on the assembled `integration` tree (2026-10-18 13:54Z); nothing here claims
the main theorem or Theorem 8.1 itself — the three §6 inputs are open and owned by the design (Codex).

**Relative (Lemma 8.1) programme, in progress:** `Stagewise.lean` (per-stage criterion), `ScaleJoint.lean` +
`FibreContraction.lean` + `CircleContraction.lean` (disk-fixing contractions), `RelUnclasp.lean` (the model theorem
`exists_unclasp_rel`: a tube around the clasped loop is carried into any ball around `z₀ ∈ P` by a homeomorphism fixing
the transverse plane `{θ = θ₀, y₁ = 1/2}` pointwise, identity outside `solidTorus 2`), then the relative standard-stages
theorem (charts with the plane, tube radii `→ 0`, equicontinuity at `z₀`).
