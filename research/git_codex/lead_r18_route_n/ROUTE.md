# LEAD-R18-ROUTE — Route Study: Is There a Shorter Path to `poincare_4d_topological`?

Epistemic tags used in every section: **(V)** verified in project files; **(M)** recalled from mathematical literature (chapter/part level only; no texts in repo); **(J)** engineering/mathematical judgement.

---

## 1. Verdict in Ten Lines

1. **Answer: (b) a different architecture of the same proof** — neither (a) a shorter non-Freedman proof nor (c) keeping the present 46-leaf R4 frame unchanged. **(J)**
2. **(M)** No shorter mathematical proof of the frozen topological 4D Poincaré conjecture is known: every known proof goes through 4D infinite towers (Casson handles or capped gropes/skyscrapers) plus decomposition-space shrinking.
3. **(V)** The project has strong reusable foundations (Rows 1–3, Row 9, H1, finite stages, local GPL, `A9G.anyTreeGeometryR2`), yet ~86 distinct open items remain (~46 master leaves + Rows 8/10/11 + 3 bridges) with high churn (27+ statements refuted/revised in R16–R17).
4. **(V)/(J)** Roughly 40–45% of open items are **architectural glue**: Diagram 10.6 transcription, raw-vs-corrected 6-stage mismatches, and H3/Row 10/Row 11 boundary-phase/calibrated-atlas coupling.
5. **(J)** Switching the core to gropes/skyscrapers (**Architecture B**) would *lengthen* remaining work by discarding half-built Row 5/8/10 Casson-tower code.
6. **(J)** Refactoring around a single frozen **Local Disc Embedding Theorem** interface (**Architecture A**) while keeping the Casson-tower core eliminates ~35–40 glue items and decouples Outer from Core into parallel tracks.
7. **(J)** In the lead's place: freeze Architecture A's interface (22 leaves below), finish the Casson-handle core (Rows 8 + 10 + 9) to prove it, and replace H2–H7's Diagram-10.6 chain with a clean proper h-cobordism outer layer.
8. **(J)** Honest horizon: Architecture A cuts remaining effort by ~30–40% and stops cross-lane churn, but **still requires ~3–5 months** (not 1 month) due to the serial Row 8 → Row 10 core.
9. **(V)** The human's one-month pause condition (`ROUND18.md §13`) remains unmet on *every* route.
10. **(J)** Before restarting, settle the two remaining design questions (§8: two-step smooth/topological handoff in proper h-cobordism; R18 F-task attack verdicts on Row 10 R4.5).

---

## 2. Shortcuts That Do Not Work, and Exact Points of Failure

1. **Through `poincare_high_dim_topological` (`5 ≤ n`)**:
   - *Direct specialization to `n = 4`* **(V)**: `fourdim-gap.md` and `highdim-audit.md` prove `5 ≤ n` is intrinsic: `ConnellFromNewman.lean` engulfs an `(n-3)`-skeleton and its dual 2-skeleton via codim-3 Newman engulfing (`p + 3 ≤ n`), needing `2 + 3 ≤ n`. At `n = 4`, `p ≤ 1` cannot engulf the dual 2-skeleton.
   - *Suspension `ΣM`* **(M)/(J)**: First, `ΣM` is not given to be a topological 5-manifold at the two cone points (a Euclidean chart at the apex requires local recognition of `cone(M)`). Second, even if `ΣM ≃ₜ S⁵` were proved, puncturing at the suspension points only yields `M × ℝ ≃ₜ S⁴ × ℝ` — cancelling `× ℝ` is as hard as the 5D h-cobordism theorem.
   - *Product `M × ℝ` (or `M × S¹`)* **(M)/(J)**: `(M \ {p}) × ℝ` IS a topological 5-manifold properly homotopy equivalent to `ℝ⁵` (accessible to 5D engulfing / Stallings), giving `M × ℝ ≃ₜ S⁴ × ℝ`. However, `× ℝ` does not cancel freely (even in 3D, Whitehead manifold `W × ℝ ≃ₜ ℝ⁴` while `W ≄ₜ ℝ³`); extracting `M ≃ₜ S⁴` from `M × ℝ ≃ₜ S⁴ × ℝ` embeds `M` between `S⁴ × {±R}`, producing a **compact 5D topological h-cobordism** between `M` and `S⁴`, which returns directly to 4D Whitney discs.
   - *Doubling a contractible 5-manifold `V` (`∂V = M`)* **(M)/(J)**: First, producing `V` for a merely *topological* `M` requires topological cobordism/surgery (not available before 4D topology). Second, even given `V`, `poincare_high_dim_topological` on `D(V) ≃ₕ S⁵` yields `D(V) ≃ₜ S⁵`, hence a bicollared embedding `M ↪ S⁵`. Generalized Schoenflies needs `M ≃ₜ S⁴` as *input*, not output; deleting an open 5-ball from `int(V)` again gives a **compact 5D h-cobordism** from `S⁴` to `M`.
2. **Weakening input to smooth homotopy 4-spheres + compact 5D h-cobordism**:
   - **(V)** `problem.md` gives only `[ChartedSpace ℝ⁴ M]`; a conditional smooth theorem is rejected.
   - **(M)/(J)** Closed topological 4-manifolds have the Kirby–Siebenmann smoothing obstruction `ks(M) ∈ H⁴(M; ℤ/2)`; vanishing on a homotopy 4-sphere is not available a priori (unlike `M \ {p}`, whose open smoothing uses `H⁴(M \ {p}) = 0`). Even for smooth `M`, Smale's compact h-cobordism theorem stops at `dim W ≥ 6` **(V: `hcobordism_strip` needs `6 ≤ n`)**, so a 5D compact h-cobordism still requires Freedman's 4D disc embedding — plus cobordism/signature/5D surgery to build the bounding contractible `V⁵`.
3. **Recognizing `ℝ⁴` or `S⁴` by engulfing, Brown's monotone union, or cell-like approximation**:
   - *Engulfing* **(V)/(M)**: Codimension-3 engulfing handles only 1-complexes in 4D (`highdim-audit.md`). Codimension-2 engulfing of 2-complexes fails because immersed 2-discs in 4D have unavoidable transverse double points (Whitney's trick fails).
   - *Brown's monotone union theorem* (`⋃ B_k ≃ₜ ℝ⁴`) **(M)/(J)**: Valid endpoint tool, but enclosing every compact 2-complex `K ⊂ M \ {p}` in an embedded open 4-ball IS 2-skeleton engulfing / 2-handle cancellation in 4D.
   - *Cell-like approximation (Edwards)* **(M)/(J)**: Edwards's theorem requires `n ≥ 5` and the Disjoint Discs Property (DDP), which fails in 4D (generic 2-discs intersect in points). In 4D, only *special* shrinkable decompositions shrink (Freedman's Theorem 9.1), and constructing a shrinkable cell-like map `S⁴ → M` IS Freedman's tower-design + shrinking proof.
4. **Other first-principles avenues** **(M)/(J)**:
   - *Ricci flow / Perelman*: solves 3D Poincaré; 4D smooth Poincaré remains open, and input has no smooth/metric structure.
   - *Gauge theory (Donaldson / Seiberg–Witten)*: requires smoothness; yields obstructions, not topological homeomorphisms.
   - *4D topological surgery (Wall)*: depends on Freedman's Disc Embedding Theorem as its geometric input (Freedman–Quinn, Ch. 11); cannot bypass it.
   - *Direct smooth 4D handle cancellation / Mazur swindle*: cancelling 1/2- and 2/3-handles smoothly is equivalent to open 4D smooth conjectures (Andrews–Curtis / smooth 4D Poincaré); swindles cannot fabricate an inverse to `M ≃ₕ S⁴`.

---

## 3. What Is Accepted and Reusable on ANY Route

All constants below are **(V)** verified in `CHECKPOINT.md`, `RESIDUALS.md`, `PROOF_DAG.md`, `H1AAssembly.lean`, `lead_r18_scout_*`; reusability is **(J)**.

| Asset (Ledger Row) | Exact Verified Constants / Modules **(V)** | Mathematical Content & Reusability **(J)** |
|---|---|---|
| Outer reductions & endpoints (Rows 1, 13) | `compactSpace_of_homotopyEquiv_sphere`; `PunctureContractibility`; `Endpoints.nonempty_homeomorph_sphere_of_euclidean_puncture`; `TwoOpenCells.nonempty_homeomorph_sphere_of_two_open_cells`; `TopChainTerminal.{ownProduct_of_blockCharts, terminal_of_ownProduct}`; `ProperExhaustionProduct.{properExhaustionProductTarget_holds, sameWBareProductOfExhaustionTarget_holds}`; `CompactBlockStage.actualBlockProductCore` | Compactness, contractibility, SC/SCI of `P = {p}ᶜ`; turns `P ≃ₜ ℝ⁴` or a proper exhaustion of compact product blocks on `W U` into `H9Target` (`Nonempty (M ≃ₜ Sphere4)`). **100% reusable on ANY route.** |
| Proper h-cobordism `W` (Row 2) | `ActualProperEquivalence.exists_proper_homotopy_equivalence_puncture`; `ActualWPackage.exists_actual_W_package`; `BoundaryEndAdapter` | Builds `U ≃ₜ ℝ⁴`, literal `W = CappedCylinder U`, proper homotopy equivalences at both ends, and unmarked-product end matching. **100% reusable on ANY punctured proper h-cobordism route.** |
| Smoothing of `M \ {p}` (Row 3) | `ActualMilnorConsumer.actualPunctureTangent_isTrivial`; `LashofCubeExtension.theoremCOpenEuclidean`; `OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition`; `CountableBufferedAttachments.actualCountableHomeomorph` | Compatible smooth 4-manifold atlas on `P = {p}ᶜ`, smooth `W U`, and countable buffered Morse decomposition (`OriginalRealization U`). **100% reusable on ANY route** (every known proof smooths `M \ {p}`). |
| Theorem 9.1 (Row 9) | Consumed by `R10F.R42.{sphereControl_of_residue, relativeStandard_of_sphere}` (`R10FFrameR45.lean`); 100% gated (`CHECKPOINT.md §1`) | 4D absolute/relative sphere shrinking for countable-null / nowhere-dense singular decompositions. **100% reusable** in Arch A; adaptable to Arch B. |
| H1 — 1-connected exhaustion (Closed R18 `u1`) | `H1A.{exists_anchored_h1Target, ownH1LeavesR22_holds, poincare_of_named_leaves_R4_h1_closed}`; `H1F.anchoredOriginalRealization`; `H1.neatLevelTarget_holds`; `H1I2`/`I3W`/`I4V`/`I5X` | Exhausts `W U` by neat regular 4-manifold frontiers with 1-connected / `H₁`-controlled ends and bands. **100% reusable** as the base of Arch A's outer layer. |
| General position (Row 6) | `H1.Handle.DGP.diskGeneralPosition_holds` (5D `W U`); `FiniteSelfTransversalityFinal`, `FiniteTripleExclusionFinal`, `ControlledTripleCore`, `ProtectedCrossingTripleCore` (smooth 4-manifolds); 5 local `ℂ × ℂ` `GPL.*Target_holds` | Relative 2-disk general position in 5D `W U`, generic/triple-free immersions in smooth 4-manifolds, and local Euclidean GPL ready to globalize via Bridge #3. **100% reusable on ANY 4D route.** |
| Finite Casson stages (Row 5) | `smoothStageTarget_holds_nov18`; `correctedCalibrationTarget_holds`; `spinesR3Target_holds`; `prefixComparisonTarget_holds`; `correctedUnionTarget_holds`; `actualSBDefiningData`; `retainedIntoOffLimit_smoothEmbedding`; `actual_retained_dense`; `ArbitraryFinite.finitePair` | Smooth models `PlacementContractR3.Stage T m` for arbitrary branching `LevelTree`, spines, infinite block union `≃ₜ Complement T`, `SBDefiningData T`, and off-limit smooth atlas. **Reusable on Arch A; mostly lost on Arch B.** |
| Row 8 geometry & Row 12 engines | `R2.r2_{secondMeridianNull, lowSpinePi1, torusOff, row3Output}Target_holds`; `Row34R31.subTowerTarget_holds`; `Row34R3.restrictTowerTarget_holds`; `A9Y.smoothStageWithSeamRead`; `A9G.{generalCollarGeometryR2, anyTreeGeometryR2}`; `Section10H6.cancellationProductTarget_holds`; `B2S.StandaloneR3b.{literal_b2s4, b2s5_holds, b2s7R3b_holds}` | General multi-port `Row3GeometryR32` inhabitant (`anyTreeGeometryR2`, R18 Task D) + seam-read stage supplier; topological 2/3 cancellation product (`H6CModelFinish`); 0/1 handle birth/isotopy/cancellation. **All reusable on Arch A** (`Row3GeometryR32` lost on Arch B). |

---

## 4. The Present Architecture, Measured

**(V)** After R18 `u1` closed H1 (3 leaves) and R18 Task D closed Row 8 `#8` (`A9G.anyTreeGeometryR2`), the open inventory is: **46 master leaves/groups** (`H2` 20 [A3 closed on R2 today, + new `H2CharacteristicHeightNorm`], `H3–H5` 20 groups [Export 4, H3 5→12 in R5F, H4 6, H5 5], `H6–H7` 6) + **Row 8** 19 open rows + **Row 10 R4.5** 8 own leaves (+ external `P`) + **Row 11** 10 leaves + **3 bridges** (`rawStageComparisonTarget`, `CorrectedRequestRead`, `globalDiskTransversalityTarget`) + 23 residual-audit GAPs / 6 ORPHAN clusters (`RESIDUALS.md`, `COUNTS.md`). Deduplicating H4/H5 against Rows 8/10/11 leaves **~86 distinct open items**.

**(J)** Sorting those ~86 distinct open items into three layers:

| Layer | Count (~share) | Breakdown of Open Items **(V)/(J)** |
|---|---|---|
| **OUTER** (proper h-cobordism handle theory, independent of how discs embed) | **~24 (~28%)** | H2 core (~14: `B1`, `2×B2` [5 sub-leaves], `C1`, `C2`, `rank`, `D1`, `D2`, `A4`, `B4`, `Whole-Z`, `C3`); H3 algebraic/transverse passing (4 of 12 R5F: `C3-Lift`, `C3-InitNeg`, `C3-SignFlip`, `C3-Slide`); Row 11 genuine Whitney moves (2 of 10: `Moved belt embedding`, `Moved belt pairing`); H6–H7 core (4 of 6: `Exchange` core, `Cover`, `Local finiteness`, `Seam/Itinerary`). *(Plus Bridge #3 GPL shared with Core.)* |
| **CORE** (infinite towers & standardness = proving DET) | **~23 (~27%)** | Bridge #3 (`GPL.Global.globalDiskTransversalityTarget`); H3 tower-builders (2 of 12 R5F: `H3aBSystem`, `H3dXTower`); Row 8 reembedding (14 of 19: `#9, #10`→`#6/#7/#11`, `#12`, `#14`, `#16, #17`, `#19–#25`); Row 10 R4.5 core (6 of 8: `U`, `J`, `O`, `M`, `SphereSource`, `B8`). |
| **GLUE** (tower internals leaked into Outer, raw/corrected splits, Diagram 10.6, audit mismatches) | **~39 (~45%)** | H2 Diagram 10.6 & opening-height glue (~6: `LabelsAdmissible` p. 444, `E2IncidenceR3`, `A2e`, `B3a/B3b` literal opening height, `E1Between`, new `H2CharacteristicHeightNorm`); Export 4 (`MIDDLE, FLOW, SUPPORT, ORBITS`); H3 R5F tower-collar/height glue (6 of 12: `H3aLevels`, `H3aKSystem`, `H3aXSystem`, `H3aBTowerSeam`, `H3dCollarClean`, `H3dWhitneyFraming`) + `CassonExtensionLeaf`; H4/Row 10/Row 8 boundary glue (Bridge #1 `rawStageComparisonTarget`, Bridge #2 `CorrectedRequestRead`, Row 10 `CF` & `Bind`, Row 8 `#26–#29`, H4 return/lift wrappers); **Row 11 calibrated-atlas & transport glue (8 of 10**: `Measured frames`, `B/X calibrated atlas`, `H4 Whitney framing`, `Disjoint rooms`, `Ambient extensions`, `Signed plus comparison`, `Minus transport`); H6–H7 Diagram-10.6 incidence glue (`Incidence` + `SideRetention`/`ExchangeChartRead`). *(Plus 6 ORPHAN clusters & 9 `(M)` mismatch GAPs in `RESIDUALS.md`.)* |

**Four worst couplings verified in the sources (V)**:
1. **Raw vs. Corrected 6-stage split**: `FiniteBranchingPlumbingTower.Stage Q 5` (H3 `ThreadingRequestR3`) vs `PlacementContractR3.Stage Q 5` (Row 8 `GeometricTower`, Row 10 `R10F.Corrected.Request`), creating Bridge #1 (`rawStageComparisonTarget`), Bridge #2 (`CorrectedRequestRead`), and `R5-G4/G5/G6`.
2. **4-lane existential framing/atlas chain**: `H3Y.H3dWhitneyFramingLeafR5F` (`SourceTowerFramingRead`, `defect = 0`) is existentially coupled to `H3aBTowerSeamLeafR5F` (`minusRequest`) and `H3dXTowerLeafR5F` (`Xt.frame`), transported via `R10F.R44.same_track_preserves_defect_zero` to `H345.R4.H4WhitneyFramingLeaf` and `R11F.RelativePhaseRead`, which forces 8 of 10 Row 11 leaves (`H4BoundaryPhaseReads`, `CalibratedAtlasInput`, `CanonicalRooms/Extensions`, exit-patch transport) just to extract a Whitney move from `CompactHandle Q r` + `TowerTube`.
3. **Diagram 10.6 & height-pinning back-pressure**: `H3Y.r5f_implies_h2CharacteristicHeightNorm` pushes a new constant-height obligation back onto H2's `BlueprintR21`, while H2 waits for manual transcription of Freedman 1982 p. 444 (`H2F.Diagram106Labels`, `E2IncidenceR3`), which leaks into H6–H7's `ExchangeIncidenceLeaf` and `MovingPieceIncidenceLeaf`.
4. **Row 8 `joinSupportR2` vs B5 `core_image`**: Non-compact collar support in `A9G.generalCollarGeometryR2` broke `R3CB5LowerGerm`'s literal `lowerSpine D 2` equality (Option (ii) is proved empty by `A9XSeamCurvature4`), forcing Option (i) (`E.spine`), while `R5-G1` (`RetainedGeometry` vs `RetainedGeometryR4`) split Row 5 from Row 10.

---

## 5. Architecture A — One Interface Theorem

**(M)** In Freedman–Quinn (1990, Ch. 5 & Ch. 7), the outer layer (5D h-cobordism / proper h-cobordism / 4D Poincaré) calls the 4D core through **one statement**: the **Disc Embedding Theorem (DET)**. In its **local** form on an arbitrary simply-connected smooth 4-manifold `V` (for instance, an open 1-connected subset of a middle level `N` of `W`), solving countably many disjoint compact Whitney-disc problems is immediate: apply DET independently inside pairwise disjoint open simply-connected regions `V_n ⊂ N` (`n : ℕ`), staying off a closed obstacle `K` (the remaining spheres away from the Whitney arcs).

**Lean-style statement sketch** (reusing **(V)** `IntersectionAmbient`, `ImmersedSurface`, `NormalCrossings`, `BasedSurface`, `FiniteIntersections`, `groupRingPairing`, `FourSpace`, `Plane`, `CylinderSphere`; marking missing types `(NEW)`):

```lean
-- (NEW) FramedDiskBoundary M K : smooth embedding ∂D² × D² ↪ M.Space \ K (boundary collar of Whitney disc)
-- (NEW) FlatFramedDiskEmbedding M b K : topological embedding e : D² × D² ↪ M.Space \ K
--       (open on int D² × int D²), agreeing with b on ∂D² × D²
-- (NEW) FramedImmersedSphere M g : ImmersedSurface M g × NormalCrossings × (normalEuler g = 0) × (selfIntersection μ g = 0)
theorem local_disc_embedding_simply_connected
    {V : Type} [TopologicalSpace V] [T2Space V] [SimplyConnectedSpace V]
    (M : IntersectionAmbient V) (D : GPL.Global.Geometry M) (base : V)
    (K : Set V) (hK : IsClosed K) {k : ℕ}
    (b : Fin k → FramedDiskBoundary M K) (hdisj_b : Pairwise (Disjoint on (fun i => range (b i).map)))
    (f : Fin k → C(ClosedDisk2, V)) (Sf : ∀ i, ImmersedSurface M (f i)) (Bf : ∀ i, BasedSurface (f i) base)
    (hf_bdry : ∀ i, ExtendsFramedBoundary (Sf i) (b i)) (hf_off : ∀ i, Disjoint (range (f i)) K)
    (g : Fin k → C(CylinderSphere, V)) (Sg : ∀ i, FramedImmersedSphere M (g i)) (Bg : ∀ i, BasedSurface (g i) base)
    (hg_off : ∀ i, Disjoint (range (g i)) K)
    (hdual : ∀ i j, groupRingPairing (intersections (Sf i) (Sg j).imm) (Bf i) (Bg j) = if i = j then 1 else 0)
    (hself : ∀ i j, i ≠ j → groupRingPairing (intersections (Sg i).imm (Sg j).imm) (Bg i) (Bg j) = 0) :
    ∃ e : ∀ i : Fin k, FlatFramedDiskEmbedding M (b i) K,
      Pairwise (Disjoint on (fun i => range (e i).map))
```

**(J) Missing types (4 small definitions)**: `FramedDiskBoundary` (smooth framed `∂D² × D² ↪ V`), `FlatFramedDiskEmbedding` (topologically flat framed `D² × D² ↪ V` — replaces `CompactHandle Q r` + `TowerTube` + `CalibratedAtlasInput`), `FramedImmersedSphere` (`normalEuler = 0` and vanishing self-intersection `μ = 0` on `S²`), and `CompactCobordismBand` (clean 5D band in `W U` without `Diagram106Labels`).

**(J) Two leaf lists under Architecture A**:
- **Deriving `W ≃ₜ P × I` FROM `DET` (8 outer leaves, `L15–L22` in §7)**: (1) `H1` → locally finite 1-connected compact bands `B_n` on `W U`; (2) compact-band 0/1 & 4/5 handle elimination (using `B2S4/5/7`); (3) alternating even/odd algebraic `ℤ`-basis split & finite 2/3 slides/births; (4) middle-level GPL + Whitney-disc framing (`e(ν)=0`) + framed dual spheres via Clifford tori/tubing; (5) topological Whitney move on `FlatFramedDiskEmbedding` (`D² × D²`, pure local 4D topology); (6) two-step even/odd DET + Whitney-move chunk cancellation; (7) compact topological 2/3 cancellation via existing `Section10H6.cancellationProductTarget_holds`; (8) product gluing via existing `ProperExhaustionProduct` + `TopChainTerminal`.
- **Proving `DET` FROM what exists (14 leaves, `L01–L14` in §7)**: (1) Bridge #3 `globalDiskTransversalityTarget`; (2) `DET` interface + 6-stage `PlacementContractR3.Stage Q 5` tower builder directly inside `V \ K`; (3) Row 8 reembedding (`#9/#10` → `#12` → `#14` [Option i] → `#16/#17` → `#19–#25` → `PlacementFamilyLeaf` on nonterminal trees); (4) Row 10 R4.5 core (`U`, `J`, `O+M`, `SphereSource`, `B8` + accepted Row 9 Thm 9.1) → `FlatFramedDiskEmbedding`.

**(J) Diff against the present architecture**:
- **Disappears (~39 glue items)**: Bridges #1 & #2 (`rawStageComparisonTarget`, `CorrectedRequestRead`); all Diagram 10.6 items (`LabelsAdmissible` p. 444, `E2`, `A2e`, `B3a/B3b` opening-height normalization, `H2CharacteristicHeightNorm`); Export's 4 checks; H3's 6 collar/height/seam leaves + `CassonExtensionLeaf`; H4's return/lift/framing-transport wrappers; **8 of 10 Row 11 leaves** (all calibrated atlases, measured frames, exit-patch flow checks); H6–H7's Diagram-10.6 incidence glue; Row 10 `CF`/`Bind` nontriviality; Row 8 `#26–#29` (nonterminal towers suffice).
- **Stays (~47 non-glue items, consolidated into 19 leaves)**: Bridge #3 GPL, Row 8 reembedding (`#9–#25`), Row 10 core (`U, J, O, M, SphereSource, B8`), H2's B1/B2/C1/C2 core, H3's algebraic passing & tower construction, topological Whitney move, `H6CModelFinish` + `TopChainTerminal`.
- **New (3 leaves replacing discarded glue)**: `L02` DET interface (`S`), `L17` clean alternating algebraic split without Diagram 10.6 (`X`), and `L20` two-step even/odd DET handoff (`X`). (`L03` replaces H3a/H3d's raw tower builder directly in `Stage Q 5`.)

---

## 6. Architecture B — Gropes and Skyscrapers (BKKPR 2021)

**(M)** In *The Disc Embedding Theorem* (Behrens–Kalmár–Kim–Powell–Ray, eds., 2021), the core proves the same DET interface via: (1) **capped surfaces & capped gropes** (immersed discs + duals → finite-height capped gropes, keeping all lower stages embedded); (2) **grope height raising & contraction** → **capped towers** of height ≥ 4; (3) **tower replication / embedding** (explicit contraction + push-off moves replacing Freedman 1982 §4's terse reembedding) → infinite **skyscrapers**; (4) **skyscraper standardness** (explicit Cantor-indexed design + Bing/decomposition shrinking, yielding `D² × D²` embeddings).

**(V)/(J) Mapping to existing project code**:
- *Reused*: Rows 1–3, Row 9 (Theorem 9.1, adaptable to BKKPR's shrinking step), H1, Row 6 GPL (+ Bridge #3), and the same Arch A outer layer.
- *Discarded*: Almost all of **Row 5** (12 accepted theorems on `PlacementContractR3.Stage Q m`, `SmoothStage`, `Spines`, `ActualSBDefiningData`, `OffLimitStage`), all of **Row 8** (`Row3GeometryR32`, `A9G.anyTreeGeometryR2`, `A9Y.smoothStageWithSeamRead`, 7 closed contract rows, B4–B9 frames), and most of **Row 10** (`R10F` R4.5, `proper_of_meeting`, `sep_of_meeting`, `Stage Q 5` arc/tree/disk engulfing).

**(J) Verdict on Architecture B**: **Do NOT switch the Lean core to gropes/skyscrapers.** On Day 0, BKKPR (2021) would be the better core; today, Casson towers are already half-built and gated (`Stage Q m`, `anyTreeGeometryR2`, R4.5 properness/separation). Replacing them would add ~6–10 fresh `L`/`X` leaves (defining embedded higher-genus gropes, symplectic curve bases, contraction, capped towers, skyscrapers, and a new shrinking frame) before recovering today's progress. Instead, use **Freedman–Quinn (1990)** and **BKKPR (2021)** as *mathematical references* for the Arch A interface/outer layer and for closing Row 10's `O, M, SphereSource, B8` without changing the Casson-tower datatypes.

---

## 7. Recommended Skeleton (Architecture A — 22 Leaves)

Size classes: **S** (<500 lines), **M** (500–2k), **L** (>2k), **X** (unsettled design). Literature refs are chapter/part level **(M)**; reuse is **(V)**.

| ID | Leaf & Statement Sketch | Source **(M)** | Reuses **(V)** | Size |
|---|---|---|---|---|
| **L01** | **Global 4D GPL** (`GPL.Global.globalDiskTransversalityTarget`): atlas induction on `IntersectionAmbient` | FQ Ch. 1 | Row 6 local GPL (5 thms) | **M** |
| **L02** | **DET Interface & Reduction**: define `FramedDiskBoundary`, `FlatFramedDiskEmbedding`, `FramedImmersedSphere`; reduce DET to 6-stage `Stage Q 5` + Row 10 | FQ Ch. 5 | `PlacementContractR3`, `R10F.R45` | **S** |
| **L03** | **6-Stage Tower Builder in `V \ K`**: immersed `(f_i, g_i)` → disjoint smooth `PlacementContractR3.Stage Q 5` (nonterminal `Q`) matching `b_i` | Freedman §3; FQ Ch. 3 | `L01`, Row 5 `SmoothStage`, Row 6 self-transv. | **L** |
| **L04** | **Row 8 A9 (`#9, #10` → `#6, #7, #11`)**: `CapInteriorSmoothingTargetR32` + `ParallelCapWhitneyPairingTargetR32` | Freedman §4 | `L01`, `A9G.anyTreeGeometryR2`, `A9XGluedCap4` | **M** |
| **L05** | **Row 8 B4 (`#12`)**: `B4WeakWhitneyStepTarget` over `Row3GeometryR32` → `MovedCores` (positive crossings) | Freedman §3 | `L01`, `L04`, `R3CB4Initial/ClearedStep/b` | **M** |
| **L06** | **Row 8 B5 (`#14`, Option i `E.spine`) → Thm 4.1**: `B5MarkedNeighbourhoodTarget` + exterior collar + smooth paste | Freedman §4 | `L05`, `anyTreeGeometryR2`, `R3CB5*` | **L** |
| **L07** | **Row 8 B7 (`#16, #17`) → Thm 4.2**: smooth `actualGraft` (`graftTarget`) + `actualRoofComparisonTarget`/`ActualRootWords` | Freedman §4 | `L06`, `subTowerTarget_holds`, `R3CB7ActualPi1` | **L** |
| **L08** | **Row 8 B8 (`#19–#21`)**: `embeddedShadowStrong`, `collarCorrectionTarget`, `collarChainStepTarget` | Freedman §4 | `L01`, `L07`, `R3CB8*` | **L** |
| **L09** | **Row 8 B9–B10 (`#22–#25`) → `PlacementFamilyLeaf`**: `triangularStage`, `addendumFive`, `graftSeven`, `addendumSeven` | Freedman §4 | `L08`, `restrictTowerTarget_holds`, `R3CB9*` | **L** |
| **L10** | **Row 10 `U`**: `ProtectedUpperChartLeaf P` (smooth contraction of `placedUpperSix` + 4D slit-disk engulfing) | Freedman §5 | `L09`, `R10FSpine/Arc/TreeStageR45` | **L** |
| **L11** | **Row 10 `J`**: `RepairedBallIterationLeafR45` (smooth shrinking iteration covering canonical collar; `CF` trivial on `Stage Q 5`) | Freedman §5 | `L09`, `L10`, `R10FSmoothSource/CollarLiftR45` | **M** |
| **L12** | **Row 10 `O` + `M`**: simultaneous Cantor design (`OrderedAssociation` + `MeetingChoice` on `DefinesActual`) | Freedman §§5–6; FQ Ch. 4; BKKPR Pt. III | `L11`, `R10FJointR45`, `proper/sep_of_meeting` | **X** |
| **L13** | **Row 10 `SphereSource`**: `SphereSourceLeaf` (`int(CH) ≃ₜ ℝ⁴` / `OnePoint B.Interior ≃ₜ S⁴`) | Freedman §2, §6; FQ Ch. 4 | `L12`, `R10F.R42` | **L** |
| **L14** | **Row 10 `B8` + DET Packaging**: `SphereResidualOn` → Row 9 Thm 9.1 → `FlatFramedDiskEmbedding` `D² × D² ↪ V \ K` | Freedman §§6–9; FQ Ch. 4 | `L12`, `L13`, Row 9 Thm 9.1, `R10FFrameR45` | **L** |
| **L15** | **Proper 1-Connected Band Decomposition of `W U`**: partition `W U` into compact smooth bands `B_n` with neat 1-conn. frontiers `N_n` | FQ Ch. 7; Freedman §10 | `H1A.exists_anchored_h1Target` | **M** |
| **L16** | **Compact-Band 0/1 & 4/5 Handle Elimination**: Morse function on collared compact `B_n` with only 2/3-handles | Milnor Ch. 7–8; FQ Ch. 7 | `L15`, `B2S.StandaloneR3b.{b2s4, b2s5, b2s7}` | **L** |
| **L17** | **Alternating Algebraic Split & Handle Slides**: split `C_3 → C_2` into even/odd free `ℤ`-summands via finite slides/births (no Diagram 10.6) | FQ Ch. 7; Siebenmann | `L16`, `H2F` `kernelBasis`/`columnReduction` | **X** |
| **L18** | **Middle-Level Whitney-Disc Prep & Framing**: GPL + immersed Whitney discs (`e(ν)=0`) + framed dual spheres (Clifford tori/tubing) | FQ Ch. 1–2, Ch. 7 | `L01`, `L17`, Row 6, Row 7 winding | **L** |
| **L19** | **Topological Whitney Move on `FlatFramedDiskEmbedding`**: local `D² × D²` ambient homeomorphism cancelling a ± pair | FQ Ch. 1, Ch. 7 | `L02` | **M** |
| **L20** | **Two-Step Even/Odd DET & Chunk Splitting**: apply DET + `L19` on disjoint even then odd chunks to reach `|A_j ∩ B_k| = δ_{jk}` | FQ Ch. 7; Freedman §10 | `L14`, `L17`, `L18`, `L19` | **X** |
| **L21** | **Compact Topological 2/3-Handle Cancellation**: produce `TriadProduct` on each geometrically cancelling chunk | Freedman §10; FQ Ch. 7 | `L20`, `Section10H6.cancellationProductTarget_holds` | **M** |
| **L22** | **Proper Product Gluing → `poincare_4d_topological`**: assemble `OwnRealizationBlockCharts` → `H9Target` | Freedman §10 | `L21`, `ProperExhaustionProduct`, `TopChainTerminal` | **S** |

- **Critical path** **(J)**: Outer (`L15–L19`) and `L03` run in parallel with the Row 8 → Row 10 core once `L02` is frozen. The serial bottleneck is **`L01 → L04 → L05 → L06 → L07 → L08 → L09 → L10 → L11 → L12 → L13 → L14 → L20 → L21 → L22`** (15 serial leaves: 2 `X`, 7 `L`, 5 `M`, 1 `S`).
- **Honest cost** **(V)/(J)**: **2 `S`, 7 `M`, 10 `L`, 3 `X`**. At today's measured pace (`ROUND18.md §12`: 700-line from-scratch leaf = 43–75 min; 1,300-line leaf = 131–208 min; 2.5k-line package = 224+ min; `X` leaves = several rounds + independent attacks/revisions):
  - Effort: `2×1` (`S`) + `7×(2–3)` (`M`) + `10×(4–8)` (`L`) + `3×(8–15)` (`X`) ≈ **80–150 worker sessions** (central ~110), including independent attacks and gates.
  - Calendar time: Even with 6–8 concurrent sessions, the 15-leaf serial Core chain needs **~60–90 serial session-slots** (3–5 h/slot with gating & reviews), i.e., **~3–5 months** (vs. **~6–10+ months** on the present R4 frame).

---

## 8. What Could Not Be Determined

1. **Smooth-vs-topological handoff in `L20` (Two-step proper h-cobordism)** **(M)/(J)**: After topological Whitney moves split off the even chunks, the separating 4-manifold is only locally flat (not smooth). Whether Freedman–Quinn (1990, Ch. 7) handles the odd chunks by (i) pre-building disjoint smooth towers/DET problems for both parities inside smooth `W` before moving, or (ii) applying 4D smoothing (Row 3's engine on stably parallelizable punctured middle levels) could not be checked without the book. *Settle by*: consulting Freedman–Quinn (1990, Ch. 7) or a 4-manifold expert before freezing `L17`/`L20`.
2. **Outcome of R18 live runs (Tasks E & F)** **(V)**: Off-limits during this study; their attack verdicts on Row 10 R4.5 (`O, M, SphereSource, B8`) determine whether `L12`/`L13` need a revision R4.6. *Settle by*: reading the gated R18 E/F reports at wind-down.
3. **Minimal framing/`π₁` hypotheses for `L03` (6-stage tower builder)** **(M)**: Whether `L03` needs `SimplyConnectedSpace V` vs. `π₁(V) → π₁(ambient)` trivial, and `normalEuler g = 0` vs. even Euler number (adjusted by tubing/twists). *Settle by*: checking Freedman–Quinn (1990, Ch. 3 & Ch. 5) or BKKPR (2021, Part I).
4. **Row 9 (Theorem 9.1) internal interface flexibility** **(V)**: Verified consumed via `R42.relativeStandard_of_sphere`, but Row 9's raw theorem signature was not inspected to check how tightly it couples to `R10F`'s `DiagramSphere`. *Settle by*: reading Row 9's top theorem and `R42.SphereResidualOn`.
5. **Exact difficulty of `L16` (compact-band 0/1 & 4/5 elimination) vs. `B2` R3b** **(V)/(J)**: `lead_r18_scout_h2` shows R3b's B2S1/B2S3/B2S8 obstructions stem from unmarked physical ends and noncompact exterior bands. Whether switching to clean collared compact smooth cobordisms (`L16`) resolves them cleanly or hits new Mathlib Morse gaps needs a targeted check of `B2CStatementsR3b.lean` and `lead_h2_b2_chain_r16/r3b_reviewed/local/HANDOFF.md`.
6. **Printed Diagram 10.6 (Freedman 1982, p. 444)** **(V)**: Unverified because no copy is in the repo; **irrelevant** if Architecture A is adopted, mandatory only if staying on R4/H2.
