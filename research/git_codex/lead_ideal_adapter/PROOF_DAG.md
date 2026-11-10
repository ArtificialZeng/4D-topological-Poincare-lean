# Proposed proof DAG — not executed

Phase 1 has no proofs of any node below. Edges point from supplier to consumer. After independent target review,
the lead may allocate proof work. None is dispatched by this packet.

```mermaid
flowchart TD
  C[Explicit child constants and core bounds] --> L[Continuous real lifts and cutoffs]
  L --> A[oneStepAdapterTarget]
  T[LevelTree ports and path recurrences] --> P[treePathDesignTarget]
  A --> N[Node self-homeomorphisms of Parameters]
  P --> I[Indexed ideal tube topology]
  N --> X[Finite maps with supported increments]
  I --> X
  X --> B[treeTubeAdapterTarget on Parameters]
  B --> R[Root coface lift and root IsTubeData]
  R --> S[S3 decompositionHomeomorph_holds]
  S --> H[decompositionAdapterTarget with relative clause]
  O[rootDecomposition_holds original to standard] --> J[Later original to ideal end-quotient composition]
  H --> J
```

## A. The supported one-step adapter

Existing suppliers:

* `ActualDesignOpenCharts.childPhase`, `continuous_childPhase`, `childC_ne`, `angleH`, `angleH_apply`, `rotH`,
  `affH`, `childHomeo`, `stepChart`, `stepChart_toPair`, `stepChart_source`.
* `IdealDesign.idealStep_apply`, `idealStep_sub_le`, `norm_core_le`, `childC_pos`, `idealStep_mem_source`,
  `idealStep_mapsTo` in `ideal_clean_trace/source/IdealStep.lean`.
* `ActualTypeIIHatchMeridian.childA_eq`, `childC_eq` (consumed by the preceding proofs), and the definitions of
  `FiniteKinkPorts.outerRadius` and `FiniteKinkGeneratorTubes.blockCenter`.

New work, in order:

1. Derive the disjoint outer hosting disks and a uniform-in-port parent-boundary collar at each finite valence.
   The constants are in SPEC §2; no uniform-in-valence angle estimate is needed. Handle `n = 0` separately.
2. Lift each continuous `correctionPhase sign k : ℂ → Circle` to a real function on `ℂ`.
   A concrete Mathlib route is `Complex.exists_continuousOn_eqOn_exp_comp` on `U = univ`, for the nonzero complex
   coercion of this circle-valued function (`Mathlib.Analysis.Complex.BranchLogRoot`). Its imaginary part supplies
   the angle lift. Alternatively use `IsCoveringMap.existsUnique_continuousMap_lifts` from
   `Mathlib.Topology.Homotopy.Lifting` with the circle cover. These are proposed routes, not pre-elaborated helper
   lemmas here. Establish the exp/angleH conversion explicitly; do not use a discontinuous principal-arg formula.
3. Define radial continuous cutoffs equal to one on radius `2*c_n`, zero beyond radius `9*c_n/4`. Finite-sum the
   products with the real lifts. Disjoint support gives the exact phase on every childCore. The numeric radius gap
   is positive and no new topological extension hypothesis is needed.
4. Construct Ψ from this lift and the inverse shear `−ℓ`, or use `rotH` and show its additive formula. Cross-section
   preservation proves the frame image, and the cutoff gives both off-block and collar identities.
5. Cancel the affine coordinate, use `idealStep_sub_le` and the phase prescription to show the exact factor law
   on `stageT`. For source equality unfold `OpenPartialHomeomorph.trans_source`: the different trailing charts are
   all global. This closes I2(a) after review.

## P. The LevelTree/path bridge and tube topology

Existing suppliers:

* `LevelTree.children` is an equivalence with the sigma type of parents and ports; `Vertex T d` is finite;
  `rootVertex_unique`; `ActualDepthDesign.ancestor` and `stdPath_succ`.
* `IdealDesign.stepMap`, `pathMap`, `relIdeal`; `idealPathTrace_holds` and its image/nesting/continuity/injectivity
  lemmas; `IsPathDesign.disjoint_tubes`, `.ancestor`, `.strict_nest`, `.isRelDesign_relBelow` and
  `idealPathDesign_holds` in `ideal_disk_heights/source/IdealPathDesign.lean`.
* `ActualDesignOpenCharts.toPair`, `toPair_mk`, `stepChart_toPair`, `openStage_props`.

New work:

1. Prove that `idealStep sign k` uses only `sign k`; use list append/composition to identify `vertexPath` with the
   tree recurrence. Prove path lengths and injectivity (a differing ancestor or port produces the first differing
   step). This also supplies `IsPathDesign.anti` with equal valence and different port, not merely unequal signs.
2. Establish the finite range and nonempty-extension properties of `treeDesign`, with depth `|e|+1`. Export the
   no-empty-path clause. Extinct levels need no nonemptiness claim. This closes `treePathDesignTarget`.
3. Identify the preimage definition `idealTube` with the image of a continuous injective map of `Parameters`.
   Its compactness, disjointness and nesting follow from the path facts and `toPair`. A restriction of the ideal
   composite open chart, or the existing `ActualDepthDesign.isOpen_image_interiorP` for a continuous injection,
   gives the frontier control needed for pasting. Do not infer compactness from arbitrary preimages of compact
   sets in a noncompact space; here `Parameters` is compact and the ideal tube is closed.

## B. Finite families and indexed IsTubeData

Use the STANDARD → IDEAL orientation throughout. Restrict the inverse node shear of A to `Parameters`; its collar
identity permits closed-tube pasting. Inductively maintain the deepest POINTWISE identity in
`IsParameterAdapter.deepest`, as well as all shallower SETWISE tube identities.

At depth D paste this inverse shear in every IDEAL depth-D tube, identity off those tubes. Existing standard-tube
pasting in `depth_design/DepthPasting.lean` is a proof pattern, not a theorem parametrized by a new node map:
`Pieces`, `posE`, `valV`, `compat`, `sep`, `exists_increment`, `increment_off`, `increment_image_tube`,
`designMap_design`, `designMap_support`. Its reusable engine is `ActualBoundaryPsi.exists_glue` and
`ActualBoundaryPsi.glue_injective`, then `Continuous.homeoOfEquivCompactToT2`. The NEW ideal tube frontier facts and
collar identity supply the seams. Existing concrete `nodeP`/`designMap` compare actual to standard and cannot be
reused as though they already compare standard to ideal.

Set `G 0 = id`, `G (D+1) = increment D ∘ G D`. On a deepest standard tube use the induction identity and the inverse
factor law `Ψ⁻¹ ∘ stepChart = idealStep`. Shallower tube images remain unchanged setwise by nested/disjoint tube
control. This produces all ten `IsTubeData` fields, and the supported-increment law needed by `SupportedFamily`.
Global support lies inside `parameterSupport T`: the initial node correction is supported there and later ideal
depth-D tubes (D ≥ 1) lie in its first-generation cores. Check the D=0 image and deepest formulas explicitly.

This establishes the parameter clause of `treeTubeAdapterTarget`; the record itself must be CONSTRUCTED, not
assumed as an input to a tautological packaging theorem.

## R. Root lift

Use `ActualDepthDesign.exists_lift` (as used by `DesignComplement.rootMap`) to extend each parameter finite map
to the original root boundary sphere. Its hypothesis is pointwise identity on the parameter boundary, supplied by
the support collar. Reuse `continuous_rootCoface`, `injective_rootCoface` and the `standardPoint` definition.

Follow the actual arguments of `DesignComplement.rootMap_coface`, `rootMap_support`, `rootStdTubes_eq` and
`DesignDecompositionRoot.root_isTubeData`. Prove the new ideal analogue of the tube-image formula. Transport
compactness, disjointness, nesting and EVERY indexed image law, and prove support off `rootSupport` (the lift is
identity on the attaching piece and acts by the parameter map on the coface). The parameter D=0 identity and the
coface/attaching description give the root D=0 identity. This completes I2(b).

## C. S3 and the relative quotient conclusion

Instantiate `ActualDesignDecomposition.decompositionHomeomorph_holds` with the new ROOT supported family,
`parent T`, `rootStandardTube T`, `rootIdealTube T`, and the record's `.tubes` field. Rewrite its residual sets
using `.source_stages`/`.target_stages`. All four partner/exterior/path clauses are then exactly the frozen ones.

For the extra relative clause, points off `rootSupport` escape by depth 1: both depth-1 unions lie in that region.
Use `SupportedFamily.exteriorHomeomorph_apply` at depth 1 and the finite map's `.off_support`. This is a quotient
identity; it does not construct an ambient limit on the residual set. This completes I2(c).

Later, compose the resulting homeomorphism with `rootDecomposition_holds` (same standard middle quotient).
Four-dimensional α assembly, arbitrary branch-dependent designs, disks/holes, and shrinkability transport remain
separate obligations as specified in SPEC §6. No new target or proof for those obligations is supplied here.

## Verification to require in the future proof phase

After the independent statement review: each proved declaration must have exactly its frozen proposition type;
audit owned/private/generated declarations for safety and the three allowed standard axioms; provide literal S3
consumers on both ambients and a root composition consumer. The source snapshot/hash must match the reviewed
freeze (or obtain a revised target review). This packet's builds are only statement elaboration, not these proof
acceptance gates.
