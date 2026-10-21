# Casson boundary successor: do the first internal geometric construction

Status: selected-source analysis only; no Lean/Git/model changes or compilation. Latest Claude report supplied as `a0d8a7e52` was read from the actual worktree. Raw CH remains unproved. No progress weights are changed.

## 1. Accept the new boundary frontier; correct my earlier missed suppliers

`claude/research/git_claude/corrected_native_boundary/REPORT.md` records unconditional `parentBoundary` (`4ce0ec1ec`), `nodeBoundary` (`1108bbf4e`), and `blockUnionBoundary` (`a0d8a7e52`). Its CP123 author gate covers 42 declarations, std3/safety; this is author evidence, not a new independent kernel run here.

The earlier cap and nodeEmbedding laws were **already proved** in `research/git_claude/actual_4d_boundary_trace/{CapBoundaryTrace,NodeBoundaryTrace}.lean`. My first report overlooked them. Claude consumed them correctly; neither they nor DS205's wrapper should be reassigned.

Actual new API namespace: `Poincare4D.CorrectedNativeBoundary`. `correctedPhysicalBoundary T` is independently assembled from original node boundaries. `blockUnionBoundary T` identifies it with the literal root-bidisk boundary under the existing `InfiniteCorrected.homeomorph T`.

## 2. Corrected retained-space transport is now immediate bookkeeping, not the next hard geometry

In the selected current corrected sources there is no `correctedRetained`, `rootOpenAttach`, or corrected pair target definition. It is legitimate to add them separately, but their basic homeomorphism follows by restriction, not a new Casson theorem.

Let `r := T.kinkCount 0 (rootVertex T)`. Define `rootOpenMark` into the EXISTING `InfiniteCorrected.BlockUnion T` using `blockIn T 0 (rootVertex T) (correctedMark _ a)` with the open normal parameter included in the closed one. Define

```lean
correctedRetained T := (correctedPhysicalBoundary T)ᶜ ∪ Set.range (rootOpenMark T)
normalOpenComplement T := {x : ArbitraryTree.RootHandle T |
  ‖(x.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius ∧
  x ∉ (ArbitraryTree.actualRegions T).limitSet}
```

Then restrict `InfiniteCorrected.homeomorph T` (and flatten its nested subtypes) to obtain

```lean
correctedRetainedHomeomorph (T : LevelTree) :
  ↥(correctedRetained T) ≃ₜ ↥(normalOpenComplement T)
```

with the full root marking formula `a ↦ (⟨a.1, sphere_subset_closedBall a.1.property⟩,a.2)` in root coordinates. `blockUnionBoundary`, `homeomorph_root_outer`, and `rootOuter_not_mem_limit` give exactly the set membership equivalence. Closed-base radius is automatic; deleting all physical boundary except the root open attaching region deletes precisely normal-radius points. Do not replace normal-open by a closed normal disk.

The root residual is closed: it is `⋂ d, ⋃ v, region T d v`, finite unions of compact closed regions. Thus its complement is open in the root bidisk. The ambient root normal-open product has Euclidean/half-space charts, giving the expected charts by restriction. These are useful API completions, but do not justify scheduling another large “recognition/design” lane. No openness of the retained subset in the **whole compact handle** should be asserted: it contains part of the root boundary.

## 3. Existing quotient/shrinking work that the successor must not rebuild

- `ActualDepthDesign.depthDesignFamily`, `rootDepthDesign`: every finite depth, actual original `nodeEmbedding` cofaces; setwise earlier tubes with exact boundary markings and pointwise deepest tubes. Not a full ambient extension across residuals.
- `ActualDesignComplement.rootExteriorHomeomorph`: genuine boundary-sphere residual-complement homeomorphism, all escape-depth formulas and whole root attaching torus. Not a residual extension.
- `ActualResidualQuotient.rootQuotientHomeomorph` (`residual_quotient/ResidualQuotient.lean`): actual/standard **nonshrinking boundary** `Regions` quotients; same branch ends and root torus. `QuotientComparison.Comparison`-style data are already consumed by its generic `quotientHomeomorph`; do not create another quotient relation as a desired map's kernel.
- `ActualBoundaryTrace.boundaryQuotientMap`, `isClosedEmbedding_boundaryQuotientMap`, `standardBoundaryQuotientHomeomorph` in `actual_4d_boundary_trace/BoundaryQuotientEmbedding.lean`: the original boundary quotient is a closed subspace of the canonical **whole 4D** `actualRegions.Space`, with the exact 4D branch end and whole outer-mark formulas. `related_iff` already compares the actual relations; no new boundary-quotient embedding is needed.
- `BingShrinking.Whitehead.DesignTree.nearHomeomorphism_designQuotMap` (`shrinking/DesignAmbientEquivalence.lean:187`) is already unconditional for the defined model tree/chart. `exists_two_stage_shrink` (`DesignTwoStageShrinking.lean`) already supplies the model's first two quotient steps. `theorem81_assembly` has precise remaining actual `α₃` countable-null/star-like/relative inputs. It is not the actual Freedman map α without actual design realization.
- `ShrinkingEnds.Scheme`, `ControlledEndExtension.extensionHomeomorph` and `CassonGeometricControl.exists_controlled_compactification` are consumers of actual shrinking regions and complement matching. Their `shrinking` field is **not produced** for the existing original `actualRegions` by a name containing “controlled”.
- `actual_finite_framed_assembly/ActualWholeFiniteFramedHandle.lean` extends a boundary homeomorphism over the whole bidisk, but its `WholeHandleFramedStatement` still has formulas on child **cofaces**, not images of all child 4-handles. Do not infer whole-cap control or internal tower reembedding from Alexander extension alone.

## 4. First genuine hard task: a second-core meridian disk in the original 3-stage low-spine complement

Recommend a bounded implementation of the **nullhomotopy clause used in Freedman Lemma 4.1**, not another conditional Mitosis/β record. This is the first concrete internal-complement geometric producer in the printed §4 route to 4.4→4.5→5.1. It is still a substantial new proof, not a short consequence of the new boundary result.

Work on the EXISTING corrected `BlockUnion T`. Its **unfilled three-stage prefix** is the union of `range (blockIn T d v)` for `d < 3` (depths 0,1,2); this is a subtype with its existing subspace topology. It is not `Windows.Window T 2 0 rootVertex`: that latter is CAPPED and already a ball.

Independently define the original first-two-stage spine inside that prefix from:
1. literal `FiniteKinkCore.coreDisk (T.sign d v)` images, for depths 0 and 1;
2. the genuine attachment mapping cylinders from the chosen core-generator loops to the next core boundaries, using explicit attaching-tube coordinates and corrected seam equations.
Do not omit those cylinders, replace the spine by a new freely chosen retract, or define it using the desired disk image. `FiniteKinkRetraction.range_coreDisk` and `strongDeformationRetractActualCore` already give each original disk image and an actual deformation retraction; these are suppliers, not the complement calculation.

A concrete source-level cylinder proposal is available, so this is not permission to introduce an abstract spine certificate. For an edge `w : Vertex T (d+1)` and `z : sphere (0 : Plane) (T.kinkCount (d+1) w |> FiniteKinkPorts.outerRadius)`, use the actual path
```lean
(t,z) ↦ InfiniteCorrected.blockIn T d (T.children d w).1
  (FiniteKinkRetraction.homotopyFun (T.sign d (T.children d w).1)
    (t, CoreFramedTubeBridge.explicitAttachMap
      (T.sign d (T.children d w).1) (fun _ => T.kinkCount (d+1) w)
      (T.children d w).2 (z, GlobalPlumbingCore.normalZero)))
```
At time zero the corrected `Edge.seam` and `FiniteKinkCore.core_outerCircle` identify this with the CHILD core-boundary point; at time one the actual retraction lies in the PARENT `range coreDisk`. Use the `d=0` cylinders with the depth-0/depth-1 core images for the low spine. Prove these endpoint/image laws and verify this literal spine has the intended mapping-cylinder geometry; the mere existence of a deformation retraction does not prove complementary π₁ claims. The displayed source map uses existing declarations; the `|>` radius expression only abbreviates the existing numeric child radius.

For each second-stage vertex `v : Vertex T 1`, fix an actual regular point of its core in the existing outside chart and a small oriented normal meridian circle, staying inside the same three-stage prefix minus that low spine. Its chart, point and radius choices must be defined/verified independently of a filling. The user-facing theorem should quantify over the actual signed tree, not over a structure with a nullhomotopy or reembedding field.

**Suggested exact target shape**, after those concrete geometric definitions are frozen:

```lean
-- ThreeStageLowSpineComplement T, secondCoreMeridian T v are new geometric
-- DEFINITIONS to construct as above, not existing compiled declarations.
def lemma41_meridian_filling_target : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree),
    CoreCassonTarget.NoTerminalVertices T →
    ∀ v : FiniteBranchingPlumbingTower.Vertex T 1,
      ∃ F : C(Metric.closedBall (0 : ℂ) 1, ThreeStageLowSpineComplement T),
        ∀ z : Metric.sphere (0 : ℂ) 1,
          F ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ =
            secondCoreMeridian T v z
```

This is an **honest task signature proposal**, not a typechecked API claimed to exist today. The precise collar/radius definitions must first elaborate against the existing maps; no theorem should be “proved” with those definitions left opaque and an assumed filling. Acceptance requires the real disk, its whole boundary equation and image avoidance of the original spine, all signs and ramification, actual official435/std3/raw-consumer evidence. An explicit filling is stronger evidence than a bare named π₁ certificate and directly transports to the subsequent complement argument.

**Hard dependency:** zero-framed three-stage handlebody/unlink calculation in the *specified complement*. A proof that the whole tower is simply connected or a stage inclusion kills π₁ does not fill it. A disk in the entire prefix instead of its low-spine complement is the wrong output. There is no honest existing-type “one theorem application” for this in the selected current closure.

**Precise mathematical consumer:** p.388, proof of 4.1, uses Lemma4.1 to make distinguished-torus generator loops null in `T₃ \ C₁₋₂`, then Lemma4.2 surgeries a distinguished torus to an immersed algebraic dual **in that complement**, then Lemma3.1 performs the π₁ improvement. In 4.4, p.391, exactly the second-core meridian nullhomotopy is used after 4.3 and before Addendum3.2 adds the seventh stage. Thus this is a real upstream leaf; the complete Lean consumer (torus surgery/3.1/4.4) is still unimplemented and must be recorded as such, not as an existing call site.

## 5. What follows, and why no cheap shortcut is claimed

The printed route still needs actual relative 3/4/5-stage reembeddings, six→seven reembedding, mitosis, and the boundary-relative controlled engulfing of upper six-stage components into arbitrarily small disjoint 4-balls. Full 5.1 has actual first-FOUR-stage spine agreement; the 4.5 printed first-three-stage statement alone does not supply it. No new `ReembeddingInput` field may contain these conclusions.

Do **not** ask for an ambient homeomorphism fixing the entire root boundary while shrinking the *existing* cap regions to arbitrarily small balls: these cap regions meet that fixed boundary in whole, generally large coface tori. Freedman first changes the internal tower by reembedding; it is not shrinking the fixed original cap system by assertion. Likewise do not assume diameter decay for `actualRegions`, or require its branch continua to be points: the existing nonshrinking quotient architecture intentionally preserves them.

§§5–6 then require a genuinely embedded Cantor-labelled six-stage design, actual gaps and threaded disks in the same CH, not just `DesignTree`'s locally defined model. §8 requires type I/II/III decomposition geometry; its type-II hairy cells and final star-like quotient are not supplied by the already proved first two model steps. That is the honest large dependency behind β, not another administrative producer.

## 6. Raw/corrected gap and local source basis

The raw `CandidateTargets.CandidateCassonSpace`, `CandidatePairStandard` and existing `CassonPairReductionTargets.CompactifiedBetaData T` stay on raw `InfiniteBranchingPlumbingTower.Limit T`. The new corrected retained API does not supply their hypotheses. A raw/corrected comparison still needs real seam equations, root attaching and physical-boundary compatibility. No raw target is inferred false from the old tube's choice ambiguity. A separately frozen corrected pair target must remain visibly separate unless and until a real comparison is proved.

Primary source actually read: `research/sources/freedman1982.txt` §§4–8, selected lines 1212–1330 (4.1–4.4, Lemma4.1/4.2), 1472–1535 (4.4/4.5), 1552–1635 and 1673–1720 (model/control), 2010–2100 (design/gaps/threading), 2800–2915 (§7 addenda and §8 three types). Printed pages385–388,391–397,404–407,424–427 take precedence over damaged OCR. This report does not reclassify old historical audit prose as current evidence.

## 7. Selected source pins (read-only, not a rebuild gate)

- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/corrected_native_boundary/REPORT.md`: `a05a479dd98914727fa85f2dbb470c96ce10de038c14ed2d9116ff9f27f3d64e`
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/corrected_native_boundary/source/CorrectedNodeUnion.lean`: `a3272c9f01d42cd6e854e1ba9f3b236118b6764f5f5f5a343dd35fc3f8751faa`
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_boundary_trace/BoundaryQuotientEmbedding.lean`: `ec2ca54ef8bb2c979d28e3644ecec8e917e77283589dbc9e426c48d74307d698`
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/residual_quotient/ResidualQuotient.lean`: `0813ca1ea10effea8a65c1e133c982465a9c6a1622a3c3eaf270748c75d5c6ee`
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/DesignAmbientEquivalence.lean`: `6ac65c8d335cad3f79c07beb55bfb5eeb8337af44a778b9d1b3240fa1ba63d76`
- `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_finite_framed_assembly/source/ActualWholeFiniteFramedHandle.lean`: `ae57c417785fa518488822368fded6ad9ab20c67b8213160de8f5fa01e9b7a1a`
