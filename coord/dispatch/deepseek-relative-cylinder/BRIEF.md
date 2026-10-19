# DS036 — exact relative homotopy lifting against the actual fibration

Owner: existing DeepSeek author, agent/deepseek. DS0359e3f5899 is an author-compiled candidate and may be used immediately. No repeated proof/build of DS035, PointAmbientRepair, DS033, Theorem C or L5. The next missing input is exact relative cylinder lifting; it is not implied merely by saying that the map is a fibration without constructing its lift.

## Precise contract (one module)

Let X Y Z : SSet.{u}, A : X.Subcomplex, p:Y⟶Z with [HomotopicalAlgebra.Fibration p] in SSet.modelCategoryQuillen scope. Let f:A⟶Y, u:X⟶Y, g:X⟶Z, hu:u≫p=g, and an ACTUAL H:SSet.Homotopy f (A.ι≫u), with the exact equation

    H.h ≫ p = SemiCartesianMonoidalCategory.fst A Δ[1] ≫ A.ι ≫ g.

Produce

    ∃ v : X ⟶ Y, A.ι ≫ v = f ∧ v ≫ p = g ∧
      ∃ Ht : SSet.Homotopy v u,
        (A.ι ▷ (Δ[1] : SSet)) ≫ Ht.h = H.h ∧
        Ht.h ≫ p = SemiCartesianMonoidalCategory.fst X Δ[1] ≫ g.

All equations concern the original maps and the supplied whole homotopy, not homotopy classes or chosen substitute data. No supplied v, cylinder filler, desired RLP, full ModelCategory or new Kan assumption. A shorter strict-filler corollary may project v and its two equations after the full terminal. Handle empty A through the same statement; do not change to nonempty-only.

## Mathematical route and verified primary APIs

Glue H on A×Δ[1] to u on X×{1}. They agree on A×{1} by H.h₁. Their projection is the actual constant-base cylinder of g by hH and hu. The inclusion (A×Δ[1]) ∪ (X×{1}) → X×Δ[1] is anodyne (mono × endpoint-horn pushout-product). Lift it against p, and evaluate the actual lifted cylinder at0 and1. Retain its equation on ALL A×Δ[1]. A reversed homotopy is not needed; attach at time1.

Primary Mathlib pin56a00585, local path:
/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/.lake/packages/mathlib/Mathlib/AlgebraicTopology/SimplicialSet/

Read only these specific APIs as needed:
- AnodyneExtensions/Basic.lean: anodyneExtensions=(fibrations _).llp and anodyneExtensions.horn_ι.
- AnodyneExtensions/PushoutProduct.lean: anodyneExtensions_unionProd_ι, anodyneExtensions_pushoutObjObjι, fibration_pullbackObjObjπ.
- PushoutProduct.lean: Subcomplex.unionProd.pushoutObjObj, unionProd.isPushout; Monoidal.lean for the actual maps.
- Homotopy.lean and Horn.lean for endpoints and the one-dimensional horn. Check which endpoint the chosen horn represents; do not guess the orientation.

Alternative permitted implementation: use the existing internal-hom corner fibration and exact endpoint edge lift. The project has comparison_lifting/KanPathLifting.lean and MappingParameters.lean (homotopyEdgeEquiv); these are not the complete relative cylinder theorem. Use them if they shorten this exact contract, without independently rebuilding that comparison subtree. Literature is the standard anodyne pushout-product argument already proved in the pinned primary library; no new Freedman theorem is being assumed.

## Original consumer and remaining obligations

Y is the original regular disk germ SSet, Z the original point germ SSet, p its actual DS035 fibration, X a standard simplex, A its boundary. Codex e52efb04 constructs a literal geometric boundary homotopy stationary after restriction, plus a disk simplex G. Converting that geometric homotopy to this ACTUAL simplicial H with its endpoints/base equation is still a separate producer; do not silently assume it completed. Your theorem will then make the original boundary filler strict and supply the route to boundary RLP. No disk equivalence, S2, smoothing or Poincare completion is claimed by DS036 alone.

## Scope, compile, provenance and bounded handoff

Write only research/git_deepseek/DS-036-relative-cylinder/ (main RelativeCylinderLift.lean, namespace DS036; private objects/logs) and coord/handoffs/DS-036-RELATIVE-CYLINDER-HANDOFF.md. First acknowledge in Git; never edit Codex source. Reuse official435 tool and existing read-only environment from ac11fad2, with own object prefix and cwd. Record fully expanded command/environment, actual exit code, source SHA and final terminal axiom output. Keep new objects with a filename matching the module name, preferably in your own persistent objects directory rather than only /tmp. No old-loader/all-library rebuild or audit.

Budget:24 new compiles or30 actual elapsed minutes, whichever first. Record start/end UTC and compile durations, not an inferred elapsed time. If an API fails, inspect its exact local declaration and keep precise diagnostics. Stop at this exact contract or measured bound; preserve code and handoff. Do not alter/resume the old256-round Goal, change accounts/permissions, launch overlapping workers, or broaden to the geometry-to-simplicial bridge without a new assignment.
