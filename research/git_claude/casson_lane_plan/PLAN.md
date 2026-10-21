# LEAD-011: consumer-first plan for Casson-handle standardness

Author: Claude proof engineer (LEAD-011). Leader: Claude. Date: 2026-10-22.
Worktree: `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`.

This is a bounded plan, not a proof of the open nodes. Freedman (1982) §§2–9 is followed
(printed pp. 393–397 read from `core_casson_target/evidence/freedman_pages/pages36-41.txt`).
Theorem numbers 2.1, 8.1, 8.3 and 9.1 follow the frozen target's docstring and
`core_casson_target/FREEDMAN_5_1.md`. The public PDF could not be fetched in this session
(socket closed twice), so the printed statements of 2.1 and 8.1–8.3 were **not** re-read.
Each node that depends on them carries a source-check flag (`[src?]`).

Sizes: XS < 50 lines, S < 300, M < 1 000, L < 3 000, XL = more than one leaf.
Status values:
- DONE: compiled, with an all-owned std3 gate.
- PARTIAL: real producers exist, but they do not reach the node's Prop.
- OPEN: no producer.
- RISK: the node's truth or meaning is not yet settled.

## 0. Top interface (frozen by LEAD-010)

The DET plan (`codex-3/research/git_codex/det_lane_plan/PLAN.md`, section CH; recorded in
`ASSIGNMENTS.md` as ACCEPTED-AUTHOR `6985f7782`) consumes exactly the existing Prop below. This lane
accepts it unchanged as its terminal.

```lean
Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard : Prop :=
  ∀ T : Tree, NoTerminalVertices T → CandidatePairStandard T
-- CandidatePairStandard T :=
--   ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
--     h '' range (attachingMap T) = range (standardAttachingMap T)
```

- Source: `research/core_casson_target/CandidateTargets.lean:75–90`.
- Consumer: DET node **D** (flat embedded disks with geometric duals). No earlier DET leaf consumes it.
- The setwise pair is all that CH promises. DET owns two things separately:
  - the actual-to-candidate tower comparison `ActualZeroFramedCassonTowerRealizations`;
  - the collar/boundary-framing matching.
  This lane does not claim either.

## 1. Dependency graph (arrows point to consumers)

```text
FR  framing/model consistency of the candidate [RISK]  ──(soundness of CH)──┐
                                                                            v
DES  actual design + gaps⁺ in CH(T)  [OPEN, XL]                             CH  [OPEN]
  ├─> QH  CH/{gaps⁺} ≃ₜ H/{gaps⁺} rel collar  [PARTIAL, L]                   ^
  │      └─> EDW  H/{gaps⁺} ≃ₜ H rel collar (Edwards 8.1/8.3)  [PARTIAL, XL] │
  │             └─> B-MAP  β′ = Θ∘ρ∘q : CH → H, pair + collar  [OPEN, M]    │
  ├─> B-PROP  β proper on interiors; W embedded/saturated  [OPEN, M]        │
  └─> B-NULL / B-ND  countable-null, nowhere-dense singular set  [OPEN, M]   │
B-JX  int CH(T) ≅ ℝ⁴ (Thm 2.1 [src?])  [OPEN, L–XL]   (or O1 instead)       │
B-JH  H ∖ ∂⁻H ≅ S⁴ ∖ pt  [OPEN, S]                                          │
  all of B-* ──> BETA-ASM  ⇒ CompactifiedBetaData T  [OPEN, M]              │
                    └─> BETA  ∀ T, NoTerminalVertices T → Nonempty (…)      │
                           └─> P0  cassonPairReduction  [DONE 652999694] ──> A0 ──┘
```

## 2. Nodes

### A0: final assembly (XS, dispatchable now as a Core theorem)

```lean
def CompactifiedBetaProducer : Prop :=
  ∀ T : Tree, NoTerminalVertices T → Nonempty (CassonPairReductionTargets.CompactifiedBetaData T)
theorem cassonHandle_standard_of_beta (hB : CompactifiedBetaProducer) :
    CoreCassonTarget.candidate_cassonHandle_standard :=
  fun T hT => CassonPairReduction.cassonPairReduction T (hB T hT).some
```

- Producer: P0.
- Consumer: CH.
- Status: OPEN, trivial given P0. It is a conditional result with the named hypothesis
  `CompactifiedBetaProducer`, and it is **not** completion.

### P0: the §9 relative pair reduction (DONE)

`Poincare4D.CassonPairReduction.cassonPairReduction : cassonPairReductionTarget`
- Location: `research/git_claude/casson_pair_reduction/source/CassonPairReduction.lean`.
- Commits: target frozen at `c1fbf9c86` (sha256 `b55c7f69…`); proof at `652999694`.
- Receipts:
  - `build/CassonPairReduction-002.json` (exit 0);
  - `build/AuditCassonPairReduction-001.json` (ALL_OWNED_STD3_SAFETY_PASS over 83 declarations, and EXACT_ORIGINAL_RAW_CONSUMER_PASS).
- Consumes `CountableSphereShrinking.exists_homeomorph_fixing_closed_of_finite_largeFiberValues`
  (parallel_codex/countable_sphere_shrinking, std3, peer-reviewed).
- Proof shape:
  1. Shrink f rel `C = f({nX} ∪ jX(W ∖ ∂⁻))`. C is closed (compact image) and regular, because fibres over C are singletons by saturation and injectivity on W. This gives an interior homeomorphism Φ that agrees with β on W.
  2. Glue β near ∂⁻ with Φ off ∂⁻. This is point-set only.
- Consumer: A0.
- Related earlier work (not used): `pair_recognition/PairRecognition.lean:261 exists_homeomorph_pair`
  (`00a3f838`, CL-002) is the same §6 assembly on abstract (X, A). There, the ℝ⁴ recognitions and the
  flat/ND hypotheses are inputs.

### BETA: producing the frozen data

Prop: `CompactifiedBetaProducer` (above).
- Consumer: A0.
- Status: OPEN, size XL in aggregate.
- Proposed split: `BetaPairData T` holds the ten fields `β … attach_subset_interior_image` of
  `CompactifiedBetaData`, verbatim.

### BETA-ASM: compactification assembly (M, dispatchable now as a Core theorem)

```lean
theorem compactifiedBetaData_of
    (B : BetaPairData T)
    (hprop : ∀ K : Set (HInterior T), IsCompact K → IsCompact (βInt B ⁻¹' K))  -- B-PROP
    (eX : CHInterior T ≃ₜ EuclideanSpace ℝ (Fin 4))                             -- B-JX
    (hnull : ∀ δ > 0, (LargeFiberValues (fMap B eX) δ).Finite)                   -- B-NULL
    (hND : IsNowhereDense (SingularValues (fMap B eX))) :                        -- B-ND
    Nonempty (CompactifiedBetaData T)
```

Here:
- `βInt B : CHInterior T → HInterior T` is β restricted, which is well defined by `pair`;
- `fMap B eX` is the one-point extension `jH ∘ βInt ∘ jX⁻¹`, with `nX ↦ nH`;
- `jX` is stereographic projection composed with `eX`, and `jH` comes from B-JH.

The leaf proves `continuous_f` from `hprop`, using the one-point compactification uniqueness:
continuity at nX is equivalent to properness. It also proves `f_nX` and `f_jX`.

- Producers: B-JH, plus point-set topology.
- Consumer: BETA.
- The null/ND hypotheses are stated for the constructed `fMap`. Nullity is independent of the
  compatible metric on a compact space, so DES can discharge it.

### B-JH: standard side compactification (S, unconditional, dispatchable now)

```lean
theorem exists_standardInteriorCompactification (T : Tree) :
    ∃ nH : DiagramSphere, Nonempty (HInterior T ≃ₜ {p : DiagramSphere // p ≠ nH})
```

- Proof idea: `HInterior T ≃ₜ ball × ball ≃ₜ ℝ² × ℝ² ≃ₜ EuclideanSpace ℝ (Fin 4)`, then the inverse of
  Mathlib's `stereographic'` on `sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`.
- Producer: Mathlib only.
- Consumer: BETA-ASM.
- Status: OPEN, and it is the cheapest real leaf.

### B-JX: the actual interior is ℝ⁴ (Thm 2.1 for CH [src?]; L–XL)

```lean
def ActualCHInteriorEuclidean (T : Tree) : Prop :=
  Nonempty (CassonPairReductionTargets.CHInterior T ≃ₜ EuclideanSpace ℝ (Fin 4))
```

Existing prerequisites (stable435) are not producers:
- `InfiniteBranchingInterior` `Interior.isManifold_zero` (int is a TOP 4-manifold);
- `WholeStageKill.simplyConnectedSpace_limit`;
- σ-compactness.

No ≃ₜ ℝ⁴ theorem exists for `Limit`, `Interior.Space` or `retainedSet`.
- Consumer: BETA-ASM.
- Status: OPEN.
- **Alternative O1 (recommended evaluation):** Bing's criterion does not need the domain to be
  known as S⁴. The generic tools already take arbitrary compact X:
  - `shrinking/BingShrinking.lean` `nearHomeomorphism_iff_shrinkable` (`41d36531c`);
  - `NullShrinking` `shrinkable_of_countableNull_of_locallyShrinkable` (`b52544905`, CL-003-NULL);
  - `NullShrinkingRel` (`ca4b3b9be`, CL-003-RELNULL-2).

  A countable-null relative theorem for `f : OnePoint (CHInterior T) → DiagramSphere` would
  output `(int CH)⁺ ≅ S⁴` instead of consuming it. Its fibres lie in the manifold part, so the
  needed local shrinkability is plausible. This would use a new sibling reduction, because the
  frozen data's `jX` field stays as is. Size L. It is still to be checked whether
  `RelativeSphereShrinking` uses the domain sphere structure.

### B-MAP: the map of pairs β′ = Θ ∘ ρ ∘ q (Freedman pp. 412–413; M once its inputs exist)

The map is a composite of three pieces:
- `q : CH(T) → CH(T)/{gaps⁺}`, the quotient by the DES decomposition;
- `ρ` from QH;
- `Θ` from EDW.

The leaf proves the ten `BetaPairData` fields.
- `pair` holds because the gaps⁺ avoid ∂⁻ and both ρ and Θ preserve the attaching region.
- `collar`, `isEmbedding_collar`, `saturated_collar` and `attach_subset_interior_image` hold because W ∩ gaps⁺ = ∅, q is injective off gaps⁺, and Θ is the identity on W.

Producers: DES, QH, EDW. Consumer: BETA-ASM. Status: OPEN.

### B-PROP: properness and usc (M)

- β is proper on interiors because q is the quotient by an upper semicontinuous decomposition into
  compacta of a locally compact Hausdorff space, and ρ and Θ are homeomorphisms.
- A generic lemma can be proved now. The existing shrinking `DesignProperQuotient`
  (`6a29c34a9`: `isClosedMap_designQuotMap`, `isClosedMap_of_modulus`) is the model-level analogue.
- Consumer: BETA-ASM. Status: OPEN.

### B-NULL / B-ND: countable null, nowhere-dense singular set (M given DES)

- The singular values are images of the nondegenerate gaps⁺.
- Nullity is the DES diameter decay: Theorem 5.1's construction puts the stage-k towers in balls of
  diameter < ε/(k+1) (p. 396–397).
- Nowhere density is argued by Freedman on p. 413 [src?].
- Model analogues: `DesignThreadDisks` `threadDisk_null` (`f4ed17e73`),
  `WhiteheadDiskNullity` (`2169e8b9d`).
- Consumer: BETA-ASM. Status: OPEN.

### DES: the actual design with gaps⁺ in CH(T) (XL)

Type sketch:

```lean
structure ActualDesign (T : Tree) where
  gaps : Set (Set (CH T))          -- gaps⁺, nondegenerate elements
  countable : gaps.Countable
  compact : ∀ g ∈ gaps, IsCompact g
  disjoint : gaps.PairwiseDisjoint id
  usc : UpperSemicontinuousDecomposition gaps
  null : ∀ δ > 0, {g ∈ gaps | δ ≤ diam g}.Finite   -- for a compatible metric
  avoids : ∃ W, IsProtectedCollar T W ∧ ∀ g ∈ gaps, Disjoint g W
```

Existing producers on the SAME actual LevelTree:
- L2-ACTUAL-FINITE-DEPTH-DESIGN: `depthDesignFamily_explicit`, `rootDepthDesign` at every finite depth
  (`5b240dd3`, `650cc720`, `a22f5fa4`, `f792ba63`; peer `eba61678`).
- L2-ACTUAL-DESIGN-EXTERIOR: `designExteriorHomeomorph`, `rootExteriorHomeomorph` (`59697c69`;
  peer `99c5266f`).
- L2-ACTUAL-4D-FIBER-COMPACTIFICATION: `openPieceHomeomorph`, `blockInteriorHomeomorph`,
  `quotientFiber_inclusion_nullhomotopic` (`54421ae9`, `0e2e3153`, `c2908c56`; DS167 `7714e757`).
- L2-ACTUAL-4D-BOUNDARY-QUOTIENT: `boundaryQuotientHomeomorph` (`6a85fe65`, `f5d4d18b`;
  DS168 `b487701d`).

Missing pieces:
1. **Six-stage control / Mitosis**: Thm 4.4 (6→7 stages), Thm 4.5 (6→13 stages), Thm 5.1 geometric
   control (12-stage, diameter decay).
   - There is no Lean statement of any of these yet (`DEEP_TARGET_AUDIT_20261017.md`).
   - The first failing obligation is the relative reembedding of a 13-stage tower inside a 6-stage
     tower, together with relative engulfing (`FREEDMAN_5_1.md`).
2. The infinite limit of the finite-depth family, with diameter decay.
3. The ambient extension across the residual sets.

- Consumers: QH, B-MAP, B-PROP, B-NULL/B-ND.
- Status: OPEN (PARTIAL inputs).

### QH: design quotient comparison CH/{gaps⁺} ≃ₜ H/{gaps⁺} rel attaching region and W (L)

- Producer: L2-ACTUAL-NONSHRINKING-DESIGN-QUOTIENT, which gives `designQuotientHomeomorph` and
  `rootQuotientHomeomorph` on the existing Regions quotients (`d21fb183`, `9b21bb59`; ACK `d997318c`,
  `a496a802`; review `326572d0`).
- Missing: identifying those Regions quotients with the quotient of the completed 4D CH(T) by the
  DES gaps⁺. The milestone explicitly disclaims this.
- Consumer: B-MAP. Status: PARTIAL.

### EDW: Edwards 8.1/8.3, the actual α shrinking (XL) [src?]

```lean
∃ Θ : StandardOpenHandle T ⧸ gapsSetoid' ≃ₜ StandardOpenHandle T,
  ∀ y ∈ W', Θ (π y) = y         -- rel the standard-side protected collar
```

Generic tools exist, all DONE and std3, on `agent/claude` under `research/git_claude/shrinking/`:

| Module | Commit | Note |
|---|---|---|
| BingShrinking | `41d36531c` | |
| NullShrinking | `b52544905` | CL-003-NULL |
| NullShrinkingRel | `ca4b3b9be` | CL-003-RELNULL-2, integration `d019a754` |
| DefiningSequence `nearHomeomorphismRel_of_definingSequence` | `ca4b3b9be` | |
| FlatCellShrinking | `c05f1aec8` | CL-004, Thm 7.2 compact form |
| NullStarLikeRel | `8613c5a0e` | |
| RelativeBing | `de7190996` | |
| BoxShrink | `d3968eaac` | CL-003-BOXSHRINK-2 |
| stable435 `RelativeSphereShrinking` and `CountableSphereShrinking` | | |

Model-level design shrinking also exists. These are `_uniformTree_model` and Whitehead-model
statements, not the actual gaps⁺:

| Module | Commit | Statement |
|---|---|---|
| DesignAmbientEquivalence | `6a29c34a9` | `nearHomeomorphism_designQuotMap_uniformTree_model` |
| DesignCompactCore | `71ba8030d` | |
| DesignDiskLemma81 | `1473870d0` | `lemma81_disk` |
| DesignCoreBoundary | `703fb0600` | `lemma81_root_disk` |
| DesignTwoStageShrinking | `9b578a8b9` | |
| DesignStep12Shrink | `bc7cf8c82` | |
| WhiteheadQuotient | `29d7dd61a` | `shrinkableRel_whQuotMap` |

Missing (per the handoff §6): the actual α decomposition, consisting of
- genuine Whitehead continua;
- diagonal blocks;
- threaded flat disks with control data;

on the SAME CH(T), together with transfer of the model results.
- Consumer: B-MAP. Status: PARTIAL.

### FR: framing/model consistency of the candidate (RISK; M–L)

`CandidateTargets` itself warns about this. It glues children with the raw `outerMark`, and the proved
diagnostic `raw_attachment_on_corrected_mark` shows a `markingTwist` relative to the corrected mark.
`MODEL_AUDIT.md` notes that which mark is the Kirby zero framing is unproved for the infinite candidate.

Existing producers:
- L2-ACTUAL-ORIGINAL-FINITE-FRAMED-FILLING `actualFiniteFilledFramed` (proofs `592cb14b`, `adad090d`,
  `d3689ad2`; peers `85e3bdbf`, `6f2c14be`) settles the finite filled case;
- stable435 `FiniteMarkedPair.exists_actual_finite_marked_pair` exists as well.

Neither covers the infinite `retainedSet`. If the candidate's child marks are not zero-framed, then
`candidate_cassonHandle_standard` may be **false** for some T. In that case BETA is unproducible and the
XL work on DES/EDW would target the wrong space.
- Consumer: soundness of CH. DET's `ActualZeroFramedCassonTowerRealizations` also depends on it.
- Status: RISK.
- Recommendation: settle this before dispatching DES/EDW, either by proving that the candidate's marks
  equal the corrected (zero-framed) marks or by re-targeting CH to a corrected candidate.

## 3. Next dispatchable leaves (priority order)

1. **FR audit leaf (M).** A frozen Prop stating that the infinite candidate's child attaching maps
   agree with the corrected marking of the finite framed filling at every vertex. Prove it, or return
   the exact counter-premise. It gates every XL node.
2. **B-JH (S)**, unconditional: `exists_standardInteriorCompactification`.
3. **A0 + BETA-ASM (M)**, Core reductions with the named hypotheses B-PROP, B-JX, B-NULL and B-ND.
   These are conditional and are not completion.
4. **O1 evaluation (L).** A countable-null relative shrinking theorem with domain
   `OnePoint (CHInterior T)`. If it is feasible, it removes B-JX (Thm 2.1) from the critical path.
5. **DES type freeze (M), then Mitosis/Thm 4.4 statement (L)**, on the actual tower types.
6. **EDW actual α shrinking (XL)**, only after the DES type is frozen.

Not claimed by this lane: Thm 1.1 for actual Freedman Casson handles, DET/Whitney, 2/3
cancellation, the same-W product, or the original theorem.
