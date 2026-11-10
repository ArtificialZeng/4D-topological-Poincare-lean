# LEAD-CX-H10 phase 1 — compact core, whole Ambient, and the missing handle completion

Status: **STATEMENTS ONLY; independent review required before proof.** This packet freezes (a) and two intermediate (c) statements. Item (b), the full standard-handle endpoint, is **DESIGN-OPEN** for the concrete reasons in §5. This uses the brief's fallback; no partial Ambient result is named Theorem 8.1. Nothing is proved in this phase. The original theorem remains INCOMPLETE.

The three modules are `IdealCompactAssemblyTarget`, `IdealAmbientRelationTarget`, and `IdealAmbientLocalizationTarget`. All new names are in `Poincare4D.IdealWholeModel`. Their final bytes are frozen in `TARGET_FREEZE.sha256`. Compilation establishes well-formed statements, not their truth. The accepted C′ scope is read-only and is neither imported nor needed.

## 1. What Theorem 8.1 actually says

**Space and map.** The source is the standard open **2-handle pair** (H=(D^2\times\mathring D^2,\partial D^2\times\mathring D^2)), retaining its attaching boundary. It is not the interior alone, a root boundary sphere, a 3-dimensional parameter torus, or `Ambient`. Section 6 constructs the map of pairs \(\alpha:H\to CH/\{\mathrm{gaps}^+\}\). The target is the intermediate decomposition space associated to a Casson handle with its embedded design, not `CH` itself. See [Freedman text, lines 2009–2076](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt:2009), printed pp. 404–406. In particular, the maps are already homeomorphisms near the attaching region (lines 2069–2072).

**Decomposition.** \(D(\alpha)\) consists of all point inverses, with singleton elements understood. The three nontrivial kinds are described at [lines 2855–2896](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt:2855), printed pp. 425–426:

- Type I: generalized Whitehead continua that are not amalgamated with a spanning disk or diagonal hole.
- Type II: the diagonal closed solid-torus block, its spanning flat disk, and the Whitehead continua attached to that disk or to its end faces, with the identifications described by the three-stage factorization. The disk alone and the closed hole alone are intermediate generators, not separately the final type II elements.
- Type III: the exceptional central product 4-cell \(D'\times D'\).

The same passage explicitly removes the type III cell, works in annular coordinates (D^2\times S^1\times(0,1)), proves shrinkability for the types I/II decomposition \(D(\alpha^-)\), and then **adds the attaching collar and restores the central cell**. These are separate operations (lines 2886–2896). Collapsing the central cell is not one of \(\alpha_1,\alpha_2,\alpha_3\) on the annular region.

**Approximation and relative control.** The printed theorem at [lines 3080–3091](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt:3080), p. 431, says that this \(\alpha\) is approximable by homeomorphisms. Its following note records the relative-boundary form and the recovery of relative control by Corollary 7.1. For a noncompact source, ABH uses **arbitrary positive continuous majorants**, not just one constant error: [§7, lines 2354–2379](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt:2354). Source and target majorants are equivalent for proper surjections of locally compact metric spaces. On a compact source, constants suffice (line 2374). Corollary 7.1 gives agreement with the quotient map over a closed set where it is already a homeomorphism: [lines 2681–2692](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt:2681).

For downstream gluing, the useful relative statement fixes a **specified neighborhood/collar of the attaching region**, using the pre-existing identification there. If (h:H\to H/D(\alpha)), the well-typed equation is (h(x)=\alpha(x)) on that collar. Equivalently, for (g=h^{-1}), (g(\alpha(x))=x). The equation (h(x)=x) is meaningless until source and target collar coordinates are identified. Boundary agreement alone must not silently be upgraded to agreement on a neighborhood.

The OCR at lines 2886–2894 corrupts several primes, bars and target labels. This packet uses its explicit type-I/II versus type-III reduction and the theorem's stated target; it does not extract numeric gluing radii or a marked handle chart from the OCR.

## 2. What the accepted compact-core statement covers

The literal frame is

\[
\mathrm{Ambient}=\mathrm{Real.Angle}\times\mathbb R\times\mathbb C,\quad
K=\{-1\le t\le2,\ \|w\|\le3\},\quad
U=\{-1<t<2,\ \|w\|<3\}.
\]

See [IdealStepTwoTarget.lean:55–79](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwoTarget.lean:55). The stages, disks and closed holes lie in `coreU`. These bounds are a technical compact support frame, not the attaching boundary of a handle. Stage cells are **padded** Cantor cells: [IdealStagesTarget.lean:45–64](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_one/source/IdealStagesTarget.lean:45). One cannot simply replace their height domain by `(0,1)` or delete padding without a saturation/cofinality argument.

`IsStepOneMap` crushes exactly the all-stage same-piece classes and singletons: [IdealStepOneTarget.lean:44–62](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_one/source/IdealStepOneTarget.lean:44). `IsDiskQuotient` then crushes the images of the disks: [IdealStepTwoTarget.lean:61–67](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwoTarget.lean:61). `IsHoleQuotient` crushes the subsequent hole images: [IdealHolesTarget.lean:42–73](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealHolesTarget.lean:42). Thus their composite is the correct **ideal annular type-I/II analogue**, including the amalgamation through disks and hole faces. The direct identification of its raw fibres with the generated relation is now isolated as (c1), rather than silently assumed.

The existing [IdealAssemblyTarget.lean:44–57](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealAssemblyTarget.lean:44) and its producer [IdealAssembly.lean:70–134](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealAssembly.lean:70) yield both the relative approximation of `α₃` and the composite **on `↥coreK`**, conditional on the hole charts. The relative set is any closed `A ⊆ coreK` missing some stage, all disks and all holes. It includes the technical collar `coreK \ coreU`. Step 3 supplies the charts with exactly the required quantifiers: [IdealStepThreeTarget.lean:79–87](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealStepThreeTarget.lean:79).

| Region/element | Existing compact-core coverage | Still required |
|---|---|---|
| Ideal Wh classes / type I analogue | `α₁` quotient law and Step 1 approximation, restricted to the core | Raw generated-relation comparison (c1); later identification with the design in a handle |
| Ideal type II analogue | Successive disk and hole quotient laws; conditional approximation of the composite | (c1); Step 3 remains an explicit hypothesis in this packet |
| Type III central 4-cell | None: no cell is defined by `P`, `θ`, `coreK` or `coreU` | A literal cell, its position, disjointness, flatness and the completion/gluing map |
| Near the attaching circle/region | Only an artificial frame collar is fixed | A marked attaching-region identification; preservation of its actual collar |
| Heights outside `[-1,2]` | Not in the source of the core composite | (c1) shows singleton exterior; (c2) supplies quotient topology/properness and extension of approximants |
| Complex directions outside `‖w‖ ≤ 3` | Not in the source of the core composite | Same localization (c2); not an exhaustion of new design elements |
| Frontier of the artificial frame | Core relative statement can fix it | Gluing to the whole `Ambient`; this does not attach the missing disk that kills the circle direction |

**Nullity is not available in the original model metric for the raw disks.** Each disk can wind around a long thin tube. The usable nullity is that of their images after Step 1. This is explicit in [lead plan §4b, lines 145–148](/Users/zeng/Lean4D-worktrees/integration/coord/lead/LEAD_PLAN-20261110.md:145) and the [Step 2 report, “I6b-1”](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/REPORT.md:56). No new target assumes raw disk nullity, nor imports it from the end-quotient adapter.

## 3. The exact adapter relation, and its limit

The adapter's distinctions are explicit at [adapter SPEC.md:80–130](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/SPEC.md:80):

1. `Parameters = Real.Angle × closedBall (0 : ℂ) 2`, mapped by `toPair` onto the **3-dimensional** `stageT` in `Real.Angle × ℂ`. The standard tubes are the literal `range (stdPath T d w)`; the actual tubes are `range (actPath T d w)`.
2. In the root `BoundarySphere (rootN T)`, standard tubes are the literal `range (standardPoint T d w)`, obtained through the same `rootCoface T`. This is the source/target vocabulary of the existing root end-quotient comparison.
3. `Ambient` adds an independent real height coordinate. It is not either of these spaces and is not the whole 2-handle.

The frozen adapter uses the original `T : FiniteBranchingPlumbingTower.LevelTree`, its actual `kinkCount`, `sign`, `children`, and `Vertex T d`. `vertexPath` appends the original port on the **right**, so paths are outermost-first. Its exact path design is

```
treeDesign T e = range (vertexPath T (e.length + 1)).
```

See [IdealTreeAdapterTarget.lean:26–36,70–78](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/source/IdealTreeAdapterTarget.lean:26). The `+1` excludes the empty path. `idealTube T d w = toPair ⁻¹' (pathMap (vertexPath T d w) '' stageT)`; root ideal tubes are its images under that same coface ([lines 41–64](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/source/IdealTreeAdapterTarget.lean:41)). The root quotient target is standard→ideal and concerns **end classes**, not `D(α)` ([IdealDecompositionAdapterTarget.lean:21–39](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/source/IdealDecompositionAdapterTarget.lean:21)). It remains an unproved target under review in this phase; no supplier is claimed for it.

Using one `T` at all heights is a special path design: it repeats that tree over every Cantor cell of a fixed length. It does not encode all branch-dependent path designs. Freedman's design uses branch-dependent trees `S(Q)`; see [lead plan §4b:124](/Users/zeng/Lean4D-worktrees/integration/coord/lead/LEAD_PLAN-20261110.md:124) and [adapter SPEC.md:115–121](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/SPEC.md:115). No existing theorem selects one universal `T` that converts an arbitrary §5 design into this special case.

A future 4D bridge must match **heightwise** same-piece relations, padded endpoint/cofinal indexing, the placed disks and the holes, and the actual attaching markings. The adapter explicitly excludes this claim at [SPEC.md:165–175](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/SPEC.md:165). Even a homeomorphism of the two end quotients does not imply shrinkability of either quotient map.

At a coordinate level, `Real.Angle` is the circular coordinate of the annular normal factor, the real height must be reparametrized into a radial interval, and the complex coordinate supplies a disk frame. Such a chart can describe an annular **region** of a handle. No such marked chart into the literal standard handle is supplied by I2; no equality or homeomorphism between all of `Ambient` and that handle is asserted here.

## 4. Which endpoint later consumers need

There are two distinct deliverables for a future whole-handle theorem:

- **Geometric use:** a homeomorphism (H/D(\alpha)\cong H) with (g(\alpha x)=x) on a specified attaching collar. This is enough for the α-side homeomorphism of pairs used in the §6 reduction. The separate β argument, its properness and the design/gap identification are still needed. The paper uses this identification in [lines 2297–2309](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt:2297).
- **Theorem 8.1 itself:** the stronger relative majorant approximation statement for the **specified quotient map**. Retain this when closing the α side: a bare existence of some homeomorphism between its spaces loses the specified map and cannot substitute for ABH in shrinking/composition consumers.

The repository inventory, distinguishing literal consumers from prospective uses:

| Existing name | Actual scope / how it would be used |
|---|---|
| `IdealDesign.idealAssembly_holds` | Proved compact-core consumer of the star-like hole charts; [IdealAssembly.lean:71](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealAssembly.lean:71). It will yield (a) after Step 3 is supplied. |
| `BingShrinking.glue_homeomorph`, `nearHomeomorphism_of_nearHomeomorphismRel_subtype` | Proved generic compact-to-global tools; [Localization.lean:29–47,123–149](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/Localization.lean:29). They require the actual closed quotient and a supported compact piece. Those facts are new obligations in (c), not free consequences of uniform approximation. |
| `nearHomeomorphismRel_comp₃`, `theorem81_assembly` | Proved compact three-step bookkeeping, not a literal whole-handle producer; [Theorem81Assembly.lean:87–121](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/Theorem81Assembly.lean:87). |
| `nearHomeomorphismRel_of_single_flatFourCell` | Proved generic tool for a **given** quotient with one actual flat-cell fibre; it needs compact source/range in its current signature; [NullStarLikeRel.lean:116–141](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/NullStarLikeRel.lean:116). It does not provide the cell, its position or its quotient map. A noncompact handle use needs localization. |
| `ActualDesignDecomposition.decompositionHomeomorph_holds`, `rootDecomposition_holds` | Proved comparison of the 3D/root **end quotients**; see [DesignDecompositionTarget.lean:60–93](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_design_decomposition/source/DesignDecompositionTarget.lean:60). They are prospective inputs to the 4D comparison, not consumers of this α endpoint. |
| `Whitehead.DesignTree.nearHomeomorphism_designQuotMap`, `nearHomeomorphism_step12_model` | Older model results; the latter explicitly has no diagonal solid tori/Step 3 ([DesignStep12Shrink.lean:18–23](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/DesignStep12Shrink.lean:18)). They do not already prove this ideal path-design α theorem. |
| `CoreCassonTarget.candidate_cassonHandle_standard` | An unproved statement on a candidate actual retained limit and `StandardOpenHandle T`, with a setwise attaching-region conclusion; [CandidateTargets.lean:53–89](/Users/zeng/Lean4D-worktrees/integration/research/core_casson_target/CandidateTargets.lean:53). It is not a producer or a literal consumer of `idealAssemblyTarget`, and still carries the model/framing warning in that file. |
| `Section10Skeleton.H4Target` and `MissingDefinitions.flat_framed_return` | An open higher consumer of actual standardness/reembedding with flat framed handles and their return to the original levels; [Section10SkeletonTarget.lean:34–38](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/source/Section10SkeletonTarget.lean:34), [Section10Geometry.lean:283–287](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/source/Section10Geometry.lean:283). It does not consume an Ambient quotient homeomorphism directly. |

No literal repository consumer was located that takes a fully defined ideal `D(α)` on a standard open handle and derives the actual Casson handle's standardness. The full α quotient on that handle, its identification with `CH/{gaps⁺}`, the β-side bridge, and the reembedding/marked comparison are missing. The bounded source inventory above must not be read as a claim that there are no other side-branch conditional statements anywhere on the machine.

## 5. Why (b) is not frozen here

This is a **missing definition/identification boundary**, not a claim that a whole-handle theorem is false or merely long.

1. `P`, `θ`, and their existing definitions determine no subset representing type III, no attaching map and no gluing of the annular chart to the rest of `H`. `coreK` cannot fill this role: it is a circle times a compact 3-dimensional frame, rather than the exceptional product 4-cell. Defining it to be the type III element would change the decomposition.
2. One cannot repair this by naming `Ambient` the handle. `Ambient ≃ S¹ × ℝ³` has a circle deformation retract. The open 2-handle is contractible and has a retained attaching boundary; they are not homeomorphic. Even the annular region alone lacks the collar/cell operations in the paper's preliminary reduction.
3. The candidate literal handle in `CandidateTargets.lean:65–69` is indexed by the root of the actual `LevelTree`. The reviewed adapter's frozen bridge uses that tree only in 3D/root tubes and does not furnish an annular 4D chart or a branch-dependent family for `S(Q)`. Inventing such a chart/cell with arbitrary labels here would not establish that the desired decomposition is the paper's one.
4. A record assuming “there is a full relation whose quotient is the handle”, a homeomorphism to `CH/{gaps⁺}`, or a shrinkable cellular completion would assume the intended conclusion in disguise. Those assumptions are not introduced.

To freeze (b) next, the lead/reviewer must first select literal data: the standard-handle pair and marked collar, the central cell, the annular embedding and its indexed ideal design, and the formulas agreeing on overlaps. Then one can define the full generated relation including exactly that cell, state relative majorant approximation for its quotient, and separately state the actual `CH/{gaps⁺}` identification. The existing single-flat-cell shrinking lemma is a candidate tool **after** these geometric identifications, not their supplier.

Accordingly there is **no `IdealWholeHandleTarget`** and no purported full `D(α)` definition in the frozen files. This is the brief's allowed fallback. The following targets record precisely the part that can be specified without that missing geometric choice.

## 6. Frozen statements and hypothesis suppliers

### (a) `idealCompactAssemblyTarget`

[IdealCompactAssemblyTarget.lean:19–32](source/IdealCompactAssemblyTarget.lean) is exactly `idealStepThreeTarget →` the existing compact-core conclusion, with both relative approximation conclusions and all original quantifiers; only the local `hstar` hypothesis is removed. It is a plain corollary shape, still **unproved here**. The body after the prefix is textually copied from the existing target with that one hypothesis deleted; the final validation records this comparison.

### (c1) `idealAmbientRelationTarget`

[IdealAmbientRelationTarget.lean:19–65](source/IdealAmbientRelationTarget.lean) defines the Wh/disk/hole generators, their **equivalence closure**, the classes/decomposition, the canonical topological `Quot` and its projection, and a quotient-map specification. The target asserts that nontrivial generated classes lie in `coreU` and that the core composite's fibre relation is exactly the restriction of this relation. It does not need Step 3 or the disk-separation condition; these are algebra/support obligations.

The equivalence closure cannot be replaced by a bare disjunction: disks meet their own holes and some Wh classes. This closure is intended to include exactly the hairs of type II; comparison to the formal composite is a **conclusion to prove**, not a definition of the relation using the answer.

### (c2) `idealAmbientLocalizationTarget`

[IdealAmbientLocalizationTarget.lean:18–40](source/IdealAmbientLocalizationTarget.lean) states, under explicit Step 3:

- existence of a metric realization of the whole Ambient quotient;
- a homeomorphism from `Ambient` to its **canonical topological** quotient agreeing with the canonical projection off `coreU`;
- for every metric realization with the genuine quotient topology and exact fibre relation, properness of its quotient map and relative **source-majorant** approximation, fixing `A ∪ coreUᶜ`, for every closed `A` missing a stage, all disks and all holes.

This handles the unbounded height/complex directions of `Ambient` by compact support. It **does not** add type III or an attaching collar, and is not renamed (b). `IsAmbientMinusQuotient` requires `Topology.IsQuotientMap`, not merely a continuous surjection: outside a compact source those conditions differ. It assumes neither properness, closedness, local compactness of the quotient, metrizability of the canonical quotient, nor approximation. These are conclusions/new proof obligations. Quotient existence is asserted, so the universal clause is not made vacuous.

| Hypothesis / data | Existing supplier, or honest status |
|---|---|
| `idealStepThreeTarget` in (a),(c2) | Explicit unproved hypothesis, as required. E′ and C′ do not alone produce it; M and the Step 3 assembly remain outside this phase. |
| `IsPathDesign P`, no empty paths | Structural model input. The uniform instances are supplied by `idealPathDesign_holds`; for the actual-tree special case the supplier would be the still-unproved adapter `treePathDesignTarget`. Arbitrary geometric `S(Q)` realization is not claimed. |
| Disk family and `IsDiskSep` together | `idealDiskSep_holds`, family clause, with a positive tolerance, e.g. half each gap width: [IdealDiskSepTarget.lean:48–55](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_disk_sep/source/IdealDiskSepTarget.lean:48), producer [IdealDiskSep.lean:445](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_disk_sep/source/IdealDiskSep.lean:445). The targets remain universal in every admissible family. |
| `ρ e < gap width` | Choose half the positive width; positive endpoint separation is existing Cantor-gap geometry. This is not a shrinking hypothesis. |
| `π`, `IsStepOneMap` | `idealStepOne_holds`: [IdealStepOne.lean:112](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_one/source/IdealStepOne.lean:112). |
| `α₂`, `IsDiskQuotient` | [IdealStepTwo.lean:196–199](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwo.lean:196), `exists_diskQuotient`; no Step 3 needed. |
| `α₃`, `IsHoleQuotient` | `idealHoles_holds`, existence clause; [IdealHolesTarget.lean:65–73](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealHolesTarget.lean:65), producer [IdealHoles.lean:230](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealHoles.lean:230). |
| Closed relative `A`, stage/disk/hole avoidance | Application's relative-set data. The artificial collar is supplied by `idealCore_holds` and `idealHoles_holds`; these hypotheses are inherited verbatim in (a), not added endpoint assumptions. |
| `IsAmbientMinusQuotient P θ q` in (c2) | Standard definition of the chosen quotient with its actual topology/fibres. Existence is part of (c2)'s conclusion; no proved supplier is falsely claimed yet. |
| Continuous positive majorant `η` | Arbitrary test function in the conclusion's quantifiers, not a geometric success input. Compact support allows a positive minimum on `coreK`. |

## 7. Review boundary

STOP after statements, specification and DAG. No proof module, `*_holds` theorem, new axiom or admitted statement was created. Independent review should first check the relation closure, the noncompact/relative quantifiers and quotient topology, and the explicit refusal to identify Ambient or I2's end quotients with the whole handle. `HANDOFF.md` records the final receipts, hashes, all compile failures and the three review priorities.
