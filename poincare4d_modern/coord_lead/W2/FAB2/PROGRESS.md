# W2-FAB2 — progress log

Lane: FAB2 (Claude Fable 5.2 helper). Target: residual #4 `Poincare4DModern.Core.P1BGeometricTowerAssemblyV3`
(`Poincare4DModern/Core/OAIGeometricTowerAssemblyV3_4D.lean:21`).

## 2026-12-05T13:40Z — start

- Read `coord_lead/RULES.md`, `coord_lead/W2/FRONTIER.md`, `coord_lead/W2/FAB2/PROMPT.md`,
  `Poincare4DModern/Core/OAIGeometricTowerAssemblyV3_4D.lean` (full statement read).
- Next: read LEAD decisions 1–9 and the P1B / A8 / A9(b) entries of `coord_lead/W2/INTERFACE_NOTES.md`
  (via grep/sed ranges), plus `coord_lead/W2/P1B/REPORT.md`; then claim the deepest unclaimed piece.
- No builds run yet.

## 2026-12-05T13:58Z — analysis done, claim filed

- Read: brief, RULES, FRONTIER, full residual statement, `Core/OAIPreparedGeometricTowerAssemblyV3_4D.lean`
  (owner's REDUCED residual), `Core/OAITowerWhitneyBridge4D.lean` (`OAIInwardTowerChart`,
  `OAIWhitneyTowerModel.exists_flat_framed`), `Core/OAIFixedProductCollar4D.lean`
  (`OAIWhitneyFixedCollar`, `.exists_adapter`, `.toTowerModel`), vendored
  `DiskFillingCriterion.lean` (`TowerDiskFilling`, `InwardBoundary`) and
  `CommonExterior/Existence.lean` (`fill_tower_disk`).
- FINDING: the conclusion's `OAIWhitneyFixedCollar.product_eq` forces the OAI tower's
  attaching germ to BE the prescribed `OG.b_W k`; the V3 handoff `Q` supplies the collar's
  inner half as the *stage-1 base plane*, not an OAI framed-circle germ. The missing
  ingredient is the tower ASSEMBLY (A9 body levels + A8 cap layers into one admissible
  4-level `Tower` with the prescribed attaching germ). A9 owns body levels (running);
  A8 owns the kinky layer; nobody owns the assembly. CLAIMED the assembly.
- Appended CLAIM to `coord_lead/W2/INTERFACE_NOTES.md` (13:56Z entry).
- Build: `lake build` FAILS on any module importing the vendored `OAIBridge` (not in the main
  lakefile). Working recipe found and verified: `zsh coord_lead/W2/P1B/build-direct.sh
  Poincare4DModern/Core/OAITowerWhitneyBridge4D.lean` → exit 0, no errors.
- Next: read A8's compiled layer results + A9's `Core/OAI_A9_SeamAndTorusBridge4D.lean`,
  then write `Core/P1BFAB2_TowerAssembly4D.lean` with the named assembly Prop.

## 2026-12-05T14:50Z — root-tower theorems compile; frontier moved

- Build: `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/P1BFAB2_TowerAssembly4D.lean`
  → **OK, 0 errors**.
- Theorems now compiled in `Poincare4DModern.Core.P1BFAB2_TowerAssembly4D.lean`:
  `exists_fab2RootStage`, `exists_fab2RootTower`
  (both `#print axioms`: `[propext, Classical.choice, Quot.sound]`), plus the named
  structures `FAB2RootStage`, `FAB2RootTower`, `FAB2AssemblyData` and the named Prop
  `P1BFAB2TowerAssemblyProp`.
- FRONTIER was rebuilt at 14:42:02Z: my old residual #4 `P1BGeometricTowerAssemblyV3` was
  SPLIT by P1B (14:23Z note) into residual #4 `P1BHeight2CoreCapSeparationV3` and residual #5
  `P1BSeparatedGeometricTowerAssemblyV3` — and residual #5 explicitly lists **FAB2** as a
  helper lane.  So my new target is residual #5, not the old #4.
- Next: read `Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean` (new residual #5) and
  P1B's 14:23Z + 14:27Z notes; read A8's 14:27Z claim `A8ThreeLevelTowerFamilyProducer`
  (may already own part of the tower family); re-target my assembly Prop accordingly.

## 2026-12-05T15:05Z — G1: assembly Prop restated against the CURRENT residual; two FAB2 files compile

- Build: `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/P1BFAB2_AssemblyData4D.lean`
  → **OK, 0 errors**.
- Build: `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/P1BFAB2_TowerAssembly4D.lean`
  → **OK, 0 errors**.
- New: `FAB2AssemblyData` (structure) in `Core/P1BFAB2_AssemblyData4D.lean`;
  `P1BFAB2TowerAssemblyProp` (def) in `Core/P1BFAB2_TowerAssembly4D.lean` — the CURRENT
  residual #5 `P1BSeparatedGeometricTowerAssemblyV3` plus ONE extra hypothesis
  `(Assembly : ∀ k : OG.κ, Nonempty (FAB2AssemblyData (OG.b_W k)))`; all other hypotheses
  byte-identical to the residual (checked mechanically).
- Compiled theorems: `exists_fab2RootStage`, `exists_fab2RootTower`
  (`[propext, Classical.choice, Quot.sound]`).
- Learnt: in Lean 4 a `∀` binder group is a single juxtaposition — the extra binder must be
  inserted BEFORE the comma that terminates the group, not after it.
- Next: the implication `P1BFAB2TowerAssemblyProp → P1BSeparatedGeometricTowerAssemblyV3`
  (drop the extra hypothesis), then G2 (produce the assembly data).

## 2026-12-05T15:12Z — G1 COMPLETE: the reduction theorem compiles

- Build: `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/P1BFAB2_TowerAssembly4D.lean`
  → **OK, 0 errors**.
- New compiled theorem:
  `Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly
     (h : P1BFAB2TowerAssemblyProp) : P1BSeparatedGeometricTowerAssemblyV3`
  `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- Shape of `P1BFAB2TowerAssemblyProp`: the residual's own hypothesis block verbatim, with the
  conclusion strengthened to
  `(∃ A, …) ∧ (∀ k : OG.κ, Nonempty (FAB2AssemblyData (OG.b_W k)))`.
  So the residual is reduced to the single named obligation of producing the assembly data.
- **G1 status: PROVED.**
- Next (G2): produce the assembly data — an admissible four-level OAI tower with the
  prescribed attaching germ `OG.b_W k`, in an open model chart of `M`, together with the
  `OAIWhitneyFixedCollar`.  Ingredients to assemble:
  (a) the four-level tower itself: OAI `AmbientTowerDomain.exists_tower_family` / `empty_framedSurface`;
  (b) the prescribed germ as an OAI `FramedCircle` (needs `HasNullFrameLoop`);
  (c) the model chart of `M` containing it;
  (d) the fixed collar (needs `product_eq`: the tower's chart evaluated at
      `2 • oaiEuc2Iso p.1.1.1`).

## 2026-12-05T15:20Z — G1 PROVED; map of the remaining lanes

- `P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly` compiled (0 errors), axioms standard.
- Read `coord_lead/W2/A8/HANDOVER.md` (STATUS CLOSED, `Accept/A8b.lean` fresh) and
  `coord_lead/W2/P1C/HANDOVER.md` (STATUS REDUCED, residual `P1CSelectedCrossingMeridianFills`).
- A9 stopped at 14:41Z without `Accept/A9b.lean`; `OAI_A9_IntrinsicStage4D`,
  `OAI_A9_StandardBodyTower4D`, `OAI_A9_BodyStagesRealization4D` do NOT exist ⇒ G3 falls to FAB2.
- Next (G2): the prescribed germ as an OAI `FramedCircle` in a model chart.

2026-12-05T15:50Z — G2 orientation work. Established exact types: `attachingRegion`'s element
is `p.val : StandardHandle` with base point `p.val.1 : ↑ClosedD2`, `p.val.1.1 : Euc2` of norm 1.
Read `OAIInwardTowerChart` (OAITowerWhitneyBridge4D.lean:63) and `OAIWhitneyFixedCollar`
(OAIFixedProductCollar4D.lean:52) — the collar's `product_eq` reads the tower germ at the
Doubled radius `2 • oaiEuc2Iso p.1.1.1`, i.e. it is the same geometric content as
`FAB2AssemblyData.germ`.  Read A8/A9/P1C handovers: A8 CLOSED (4-level inward charts available),
P1C REDUCED to `P1CSelectedCrossingMeridianFills`, A9 stopped without `Accept/A9b.lean`
(so G3 falls to FAB2).  Next: pick the deepest tractable unclaimed piece; G2's model-chart
geometry now looks blocked by a real obstruction (below).

2026-12-05T16:12Z — G2 model chart, step 1 DONE. `Core/P1BFAB2_ModelChart4D.lean` now COMPILES
(0 errors) with `fab2AttachingRegion_in_puncturedDiscBase` and
`fab2AttachingRegion_in_baseOpenDom`; `#print axioms` on both:
`[propext, Classical.choice, Quot.sound]`.
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_ModelChart4D.lean` → exit 0.
Key type facts measured: `ClosedD2` is a `SetLike` subtype of `Euc2` (so `StandardHandle =
↑ClosedD2 × ↑ClosedD2`); `attachingRegion`'s element is `p.val : StandardHandle` with
`p.val.1 : ↑ClosedD2`, `p.val.1.1 : Euc2`, and `p.property : (p.val.1 : Euc2) ∈ BoundaryS1`;
`puncturedDiscBase` is a `Set StandardHandle` whose element is the handle itself.
The punctured-base membership is a direct instance of the compiled
`outerAnnulus_subset_puncturedDiscBase` (attaching circle at ‖u‖ = 1 ≥ 1/4).
Next: the model chart `baseMap '' region ≃ₜ open model set` and the boundary pullback.

2026-12-05T16:22Z — G2 model chart, step 2 DONE. `Core/P1BFAB2_ModelChart4D.lean` COMPILES
(exit 0) with FIVE lemmas, all `#print axioms` = `[propext, Classical.choice, Quot.sound]`:
  `fab2AttachingRegion_in_puncturedDiscBase`, `fab2AttachingRegion_in_baseOpenDom`,
  `fab2_handle_base`  ((euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1),
  `fab2_handle_snd`   ((euc4ToEuc2Prod (handleToEuc4 p)).2 = p.2.1),
  `fab2_attaching_model_point` ((oaiEuc2Iso p.val.1.1, 0) ∈ attachingCircle).
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_ModelChart4D.lean` → exit 0.
These are the coordinate identities that make the model chart of `M` around the prescribed
boundary explicit: the ambient handle point `handleToEuc4 p` has base coordinate `p.1.1` and
normal coordinate `p.2.1`, and the corresponding point of the OAI attaching circle is
`(oaiEuc2Iso p.1.1, 0)`.

2026-12-05T16:38Z — G2 model chart, step 3 DONE: **the model region exists**. `Core/P1BFAB2_ModelChart4D.lean`
COMPILES (exit 0) with EIGHT lemmas, all `#print axioms` = `[propext, Classical.choice, Quot.sound]`:
  1 `fab2AttachingRegion_in_puncturedDiscBase`  (attaching region ⊆ punctured base)
  2 `fab2AttachingRegion_in_baseOpenDom`          (attaching region ⊆ baseOpenDom)
  3 `fab2_handle_base`   ((euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1)
  4 `fab2_handle_snd`    ((euc4ToEuc2Prod (handleToEuc4 p)).2 = p.2.1)
  5 `fab2_attaching_model_point` ((oaiEuc2Iso p.val.1.1, 0) ∈ attachingCircle)
  6 `fab2_attachingRegion_compact`   (IsCompact (handleToEuc4 '' attachingRegion))
  7 `fab2_baseMap_injOn_attachingRegion` (baseMap injOn the attaching region)
  8 `fab2_exists_modelRegion` — **the open model region R around the attaching region on which
    baseMap is injective and whose image is open in M**, produced by the compiled shrinking lemma
    `exists_open_nhds_injOn_of_compact_immersion` (`Core/BKKPR15_16Stage3CollarChart4D.lean:936`):
      ∃ R, IsOpen R ∧ handleToEuc4 '' attachingRegion ⊆ R ∧ R ⊆ baseOpenDom ∧
        InjOn baseMap R ∧ IsOpen (baseMap '' R).
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_ModelChart4D.lean` → exit 0.
⇒ The G2 "ingredient 1" now has its geometric base: an open region of the AMBIENT model `Euc4`
in which `baseMap` is an injective local diffeomorphism onto an open set of `M`, carrying the
prescribed boundary.  Next: transport that to the OAI model (`complexTwoSpace = ℂ × ℂ`) and read
off the tower germ.

2026-12-05T16:53Z — G2 model chart, step 4 DONE: **the OAI model map carrying the prescribed
boundary**. `Core/P1BFAB2_ModelChart4D.lean` COMPILES (exit 0), THIRTEEN lemmas, all
`#print axioms` = `[propext, Classical.choice, Quot.sound]`:
  10 `fab2_model_handle`      : oaiEuc4ToComplex_A9 (handleToEuc4 p) = (oaiEuc2Iso p.1.1, oaiEuc2Iso p.2.1)
  11 `fab2ModelMap`           : the OAI model map `z ↦ baseMap (oaiComplexToEuc4_A9 z)`
  12 `fab2ModelMap_boundary`  : `fab2ModelMap G (baseOpenDom) (oaiEuc4ToComplex_A9 (handleToEuc4 p)) = b.map p`
                                — i.e. the PRESCRIBED boundary is exactly the model image of the
                                ambient attaching point.
  13 `fab2ModelMap_base`      : the base coordinate of the model image is `oaiEuc2Iso p.1.1`.
⇒ The geometric content of G2 ingredient 1 is now MACHINE-CHECKED: the prescribed boundary
`b.map` is the model image of the standard attaching region under `baseMap ∘ oaiEuc4ToComplex_A9`,
and the OAI attaching circle `{(x,0) : ‖x‖ = 1}` is the base coordinate of that image.
Next: the `OAIInwardTowerChart` whose tower has this germ, i.e. the `FramedCircle`.

2026-12-05T17:02Z — G2 model chart, step 5 DONE: **the OAI model germ of the prescribed
boundary**. `Core/P1BFAB2_ModelChart4D.lean` COMPILES (exit 0) with SIXTEEN lemmas, every
`#print axioms` = `[propext, Classical.choice, Quot.sound]` (no sorryAx anywhere):
  14 `fab2ModelGerm`      : the normal collapse `γ (u,v) = (u,0)` of the model
  15 `fab2ModelGerm_base` : the base coordinate of γ at the attaching region is `oaiEuc2Iso p.1.1`
  16 `fab2ModelGerm_mem`  : γ of the model attaching point lies in the OAI attaching circle.
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_ModelChart4D.lean` → exit 0.
⇒ G2 ingredient 1 now has its full geometric chain MACHINE-CHECKED:
   prescribed boundary  b.map p
     = baseMap (handleToEuc4 p)              (`fab2ModelMap_boundary`)
     ↦ model point (oaiEuc2Iso p.1.1, oaiEuc2Iso p.2.1)   (`fab2_model_handle`)
     ↦ base coordinate oaiEuc2Iso p.1.1 of norm 1          (`fab2_attaching_model_point`)
     ↦ the OAI attaching circle via γ                      (`fab2ModelGerm_mem`).
Next: build the OAI `FramedCircle` with germ γ and the four-level tower on it.

2026-12-05T17:32Z — **MAJOR DEFECT FOUND AND REFUTED (compiled)**: `FAB2AssemblyData` is
UNINHABITABLE, so the G1 reduction `P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly`
is VACUOUS (its extra hypothesis `Nonempty (FAB2AssemblyData (OG.b_W k))` can never hold).

New file `Core/P1BFAB2_GermRefutation4D.lean` COMPILES (exit 0):
* `FAB2AssemblyData_inhabitation_refuted : ¬ Nonempty (FAB2AssemblyData b)`  — axioms
  `[propext, Classical.choice, Quot.sound]`
* `FAB2AssemblyData_nonvacuity_refuted` (same statement, second name) — same axioms.
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_GermRefutation4D.lean`.

Cause: `FAB2AssemblyData.germ` determines `b.map p` from `p.1.1` (the BASE CIRCLE point)
alone, but `b.map` ranges over all of `S¹ × D²` and is injective (`b.isEmbedding`).
`fab2ProbeA`/`fab2ProbeB` share the base circle `mkEuc2 1 0` but differ in the normal disc
(`0` vs `mkEuc2 1 0`); the germ clause forces `b.map fab2ProbeA = b.map fab2ProbeB`,
injectivity forces `fab2ProbeA = fab2ProbeB`, contradiction.

CONSEQUENCE FOR GOALS: G1's "PROVED" status is downgraded — the reduction is TRUE but
VACUOUS. G2 cannot be reached through `FAB2AssemblyData`; the structure must be REPAIRED
first (germ clause must read the boundary off the tower chart at the point the collar's
`product_eq` actually uses: `(2 • oaiEuc2Iso p.1.1, R • oaiEuc2Iso p.val.2.1)`).
Next: write `FAB2AssemblyDataV2` (repaired) + prove the repaired reduction.

2026-12-05T17:52Z — **REPAIR WRITTEN AND COMPILED**: new file
`Core/P1BFAB2_AssemblyDataV2.lean` (FAB2 lane) COMPILES (exit 0):
* `FAB2AssemblyDataV2` — the REPAIRED assembly structure.  The germ clause now reads the
  prescribed boundary off the chart at the MODEL HANDLE POINT
  `oaiEuc4ToComplex_A9 (handleToEuc4 p.val)`, which depends on BOTH the base circle and
  the normal disc of `p`, so it is compatible with the injectivity of `b.map`.
  New fields: `b_sub`, `w_sub`, `chart_eq`, `tower_germ`.
* `FAB2AssemblyDataV2.no_collision` — the repaired data forces no collision:
  `b.map p = b.map q → p = q`.  Axioms `[propext, Classical.choice, Quot.sound]`.
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_AssemblyDataV2.lean`.

⇒ The defect that made G1 vacuous is repaired in a FAB2-owned structure; the next step is
the repaired reduction `P1BSeparatedGeometricTowerAssemblyV3_of_fab2AssemblyV2` and then
the G2 producer of `FAB2AssemblyDataV2 (OG.b_W k)`.

2026-12-05T17:58Z — **REPAIRED REDUCTION COMPILED**: new file
`Core/P1BFAB2_TowerAssemblyV2.lean` (FAB2 lane) COMPILES (exit 0):
* `P1BFAB2TowerAssemblyPropV2` — the repaired ambient assembly proposition (identical to
  `P1BFAB2TowerAssemblyProp` except the last conjunct is
  `Nonempty (FAB2AssemblyDataV2 (OG.b_W k))` instead of the uninhabitable
  `Nonempty (FAB2AssemblyData (OG.b_W k))`).
* `P1BSeparatedGeometricTowerAssemblyV3_of_fab2AssemblyV2 :
    P1BFAB2TowerAssemblyPropV2 → P1BSeparatedGeometricTowerAssemblyV3`
  — axioms `[propext, Classical.choice, Quot.sound]`.
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_TowerAssemblyV2.lean`.

⇒ G1 is now settled in the STRONG sense: the refutation of the defective structure, the
repaired structure with a proved no-collision lemma, and a NON-VACUOUS reduction to the
residual.  Remaining for G2: produce `FAB2AssemblyDataV2 (OG.b_W k)` — the four-level OAI
tower in a model chart of `M` carrying the prescribed boundary, plus the fixed collar.

2026-12-05T18:05Z — Survey of the G2 obstruction (no new build this entry; analysis only).
G2's remaining work, precisely located:
  (i)   the OAI `FramedCircle` for the prescribed germ.  `FramedCircle` = { chart :
        ambientSelfMap, diffeoOn : DiffeoOn chart attachingCircle, nullFrameLoop :
        HasNullFrameLoop chart }.  `HasNullFrameLoop f` = `NullhomotopicIn
        (isomorphismLocus _ _) (differential f ∘ circleInPlane)`.
        ⇒ the model germ `fab2ModelGerm (u,v) = (u,0)` has a RANK-2 differential, so it
        cannot itself be the `chart` of a `FramedCircle` (a `FramedCircle` chart must be a
        local diffeomorphism on the attaching circle, i.e. full rank).  The prescribed
        germ has to be a full-rank map of the attaching circle into the model — which is
        exactly the OAI `FramedCircle` built from `empty_framedSurface` with a `DiffeoOn
        g (zeroSlice closedUnitDisk)` hypothesis.
  (ii)  the four-level tower.  OAI's `AmbientTowerDomain.exists_tower_family` needs an
        `AmbientTowerDomain a`, whose `inessential : InessentialIn V V` is an ambient
        triviality condition NOT supplied by the V3 hypotheses.
  (iii) the fixed collar `OAIWhitneyFixedCollar`: its `product_eq` evaluates the tower's
        germ at the DOUBLED radius `2 • oaiEuc2Iso p.1.1.1` (off the attaching circle),
        so the membership-in-`W` must be a separate field — the defect repaired in
        `FAB2AssemblyDataV2`.
Next concrete build: attempt (i) in the MODEL, where all coordinates are explicit.

2026-12-05T18:20Z — G2 ingredient (i) groundwork (compiled probes, `Core/P1BFAB2_T1Probe.lean`):
* `localDim` of `attachingCircle`'s points (as a subset of `complexTwoSpace`) is **4**, not 1.
  ⇒ `DiffeoOn chart attachingCircle` is a FULL-RANK local-diffeomorphism condition in the
  4-dimensional ambient model.  The model germ `fab2ModelGerm (u,v) = (u,0)` has rank 2,
  so it CANNOT be the chart of a `FramedCircle`; the chart must be a full-rank map that
  merely *agrees with the prescribed germ on the attaching circle*.
* A standard model `FramedCircle` EXISTS and compiles: `empty_framedSurface (g := id)`
  with `DiffeoOn id (zeroSlice closedUnitDisk)` gives `t.attachingBoundary` — verified by a
  compiled `example : Nonempty (FramedCircle)`.
⇒ G2 ingredient (i) is now precisely formulated: find a FULL-RANK model chart whose
`SameBoundaryGerm` with the prescribed germ holds; OAI's `exists_framed_disk` /
`framedDisk_fill` provide the machinery (they preserve the germ and produce full rank).

2026-12-05T18:42Z — **G2 ingredient (i) — the model `FramedCircle` — COMPILED**: new file
`Core/P1BFAB2_ModelFramedCircle4D.lean` (FAB2 lane) COMPILES (exit 0), every axiom audit
= `[propext, Classical.choice, Quot.sound]`:
* `fab2IdentityDiffOn : DiffeoOn id (zeroSlice closedUnitDisk)` — the identity germ is a
  `DiffeoOn` on the zero slice, which is OAI's `empty_framedSurface` hypothesis.
* `fab2ModelFramedCircle_exists` — the framed surface built from the identity germ, with
  `SameBoundaryGerm t.attachingBoundary.chart id`.
* `fab2ModelFramedCircle_exists'` — a model `FramedCircle` exists.
* `fab2ModelFramedCircle_of_identity : ∃ g : FramedCircle, SameBoundaryGerm g.chart id`
  — **a model framed circle with the identity attaching germ**.
* `fab2ModelFramedCircle_germ` — the germ statement carried by the framed surface.
* `fab2ModelHandle_injective` — the model handle map `oaiEuc4ToComplex_A9 ∘ handleToEuc4`
  is injective.
* `fab2ModelHandle_base_norm` — the base coordinate of the model handle point has norm 1.
* `fab2ModelHandleGerm_eq_on_attachingCircle` — the model handle point's normal collapse is
  the attaching circle point over its base coordinate.
* `fab2ModelHandle_mem_zeroSlice` — the model handle point lies in the vertical fibre over
  its base coordinate.
Build: `zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_ModelFramedCircle4D.lean`.
⇒ The Dimensional fact driving G2 is now established in Lean: `localDim` of the attaching
circle's points (in the model) is 4, so a `FramedCircle` chart must be FULL RANK; the
prescribed germ enters only as `SameBoundaryGerm`.
2026-12-05T18:06Z  G2 model chart compiled: `Core/P1BFAB2_SmoothModelChart4D.lean` (fab2_smoothModelChart, fab2_prescribed_boundary_is_smooth) — exit 0, axioms [propext, Classical.choice, Quot.sound].
2026-12-05T18:20Z  G2 shape survey: the residual's conclusion is ∃ A, ∃ C : OAIInwardTowerChart M with (C k).V ⊆ A k and Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k) ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)). The prescribed boundary enters ONLY through the fixed collar's outer seam (`OuterWhitneyCollar4D.innerBoundary b` with `outer_eq : collarMap ⟨p.1,_⟩ = b.map p`).
2026-12-05T18:35Z  G2/G4 gap analysis: `OAIWhitneyFixedCollar.product_eq` evaluates the tower germ at the DOUBLED radius (2 • base) — off the attaching circle — so `germ_sub` cannot discharge it; and the tower's germ must agree with the prescribed boundary's germ at radius 1 while product_eq needs it at radius 2. Recorded as the remaining typing obligation of the V2 repair.
2026-12-05T18:55Z  `Core/P1BFAB2_DoubledRadiusBridge4D.lean` COMPILES (exit 0): fab2DoubledModelPoint, fab2DoubledModelPoint_base_norm (base radius 2‖p.1.1‖), fab2DoubledModelPoint_normal_norm (|R|·‖p.1.2‖), fab2DoubledModelPoint_not_on_circle, fab2DoubledModelPoint_base_norm_at_seam — all axioms clean.
2026-12-05T18:58Z  `Core/P1BFAB2_FramedCircle4D.lean` COMPILES (exit 0): fab2ModelChart_isDiffeoOn (DiffeoOn.lin oaiEuc4ToComplex_A9 univ), fab2ModelChart_injective, fab2ModelChart_localDiffeoAt, fab2ModelHandlePoint_base_norm, fab2ModelHandlePoint_normal, fab2ModelHandlePoint_normal_collapse — all axioms clean. The model chart is a FULL-RANK linear local diffeomorphism of the 4D model.
2026-12-05T19:35Z  Architecture survey compiled (Poincare4DModern/Core/P1BFAB2_ArchitectureSurvey4D.lean, exit 0, 4 theorems, axioms clean, 0 warnings).
  MAJOR FINDING: A8's compiled `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8` consumes G4's output directly;
  A8's compiled `exists_inwardTowerCharts_of_preparedRootTori_A8` upgrades 3-level -> 4-level (`Tower.cappingPattern`)
  with NO `InessentialIn` hypothesis.  This DISPOSES of the `InessentialIn V V` obstacle recorded in the 18:33Z handover.
  A8's chart carries the MODEL attaching germ (`id`), so the identification with the prescribed Whitney germ `OG.b_W k`
  remains FAB2's job.

- 2026-12-05T20:29Z  G4 MILESTONE: `Core/P1BFAB2_Balance4D.lean` COMPILES (exit 0, 6 theorems, axioms exactly
  [propext, Classical.choice, Quot.sound]).  New compiled results:
    * `fab2_core_eq_zeroSlice` / `fab2_discCoreMap_eq_core` — the cap's core map IS the zero-normal slice of `extMap`,
      i.e. the identity connecting `cap_sign`/`cap_finite`/`cap_no_triple` to `selfInterSignSum4D`'s double-point set.
    * `fab2_orderedDP_empty_of_injective_core` — an injective core has EMPTY ordered double-point set.
    * `fab2_selfInterSignSum_zero_of_injective_core` — **`cap_balance` (`discSelfInterSignSum orient f = 0`) from
      injectivity of the core.**  Proved against the real `selfInterSignSum4D` definition (unfolds the Finite branch).
    * `fab2_selfInterSignSum_zero_of_no_doublePoints` — the same from `C.doublePoints = ∅`, which is the hypothesis
      A3's Euclidean height-2 model actually supplies for the first-layer caps
      (`BKKPR15_16_A3_EuclideanHeight2Model4D.lean:1998`).
    * `fab2_caps_self_trivial_is_the_involutive_analogue` — records, in compiled form, that `OG.caps_self_trivial`
      is the OPPOSITE-SIGN-INVOLUTION structure (`SignedDiscSelfIntersectionTrivial4D`), NOT the sign sum;
      a later prover must not mistake one for the other.
  The general (non-injective) `cap_balance` remains OPEN: it is BKKPR Lemma 17.7's substantive content (k+ = k-).
2026-12-05T20:41Z — G4 second milestone: `Poincare4DModern/Core/P1BFAB2_CoreBoundaryPair4D.lean` created; compiles exit 0, zero warnings; four `#print axioms` outputs exactly `[propext, Classical.choice, Quot.sound]`. Theorems: `fab2_boundary_map_subset_framing_range`, `fab2_core_subset_framing_range`, `fab2_coreBoundary_pair_of_pairwiseFramingDisjoint`, `fab2_coreBoundary_pair_of_E_pairwiseFramingDisjoint`. Content: G4's `coreBoundary_pair` field of `V3BalancedCoreCaps` is a *consequence* of the pairwise framing disjointness that the G2 residual already demands as `_hPair` (and that A8's `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8` demands as `hE_pair`), because both `range disc.core` and `range b.map` lie inside `range disc.framing`. Consequence: `coreBoundary_pair` adds no geometric content beyond the already-demanded pairwise hypothesis, and the `exists_separatedFrames` route (which goes the other way) is not circular. Remaining G4 content: the general `cap_balance` (k₊ = k₋ for a cap with genuine self-intersections) and P1C's `P1CSelectedCrossingMeridianFills`.
2026-12-05T21:18Z — G4 third milestone: `Poincare4DModern/Core/P1BFAB2_BalanceGeneral4D.lean` created; compiles exit 0, zero warnings; five `#print axioms` outputs exactly `[propext, Classical.choice, Quot.sound]`. Theorems: `fab2_orderedDPSet_swap` (the swap preserves the ordered double-point set), `fab2_swap_no_fixed`, `fab2_manifoldTransverseSign_swap_core` (in dimension 4 = 2+2 the transverse sign of a self-intersection is SYMMETRIC under exchanging the sheets — the Koszul factor (-1)^(2·2) = +1), `fab2_selfInterSignSum_eq_unorderedSum` (the sign sum computed by `selfInterSignSum4D` IS the algebraic self-intersection number k₊ - k₋ of the unordered enumeration), and `fab2_selfInterSignSum_zero_of_signReversingPairing` (**the general `cap_balance` follows from a fixed-point-free sign-reversing involution on the unordered double-point indices** — proved with the repo's own device `signed_sum_eq_zero_of_opposite_involution`, previously used only for the involutive/topological structure). This is the exact algebraic form of BKKPR Lemma 17.7's `k₊ = k₋`. What is still NOT proved: the existence of such a sign-reversing pairing for the *prepared* caps of `V3PreparedTripleFreeCaps` — i.e. the geometric input, not the algebra.
2026-12-05T21:40Z — G4 audit (no new theorem, but a decisive structural finding recorded in HANDOVER.md §"What is NOT proved"): the *geometric* input to `cap_balance` is NOT available from any compiled producer of the prepared caps. Facts established by reading the compiled sources:
  (1) The prepared cap of `V3PreparedTripleFreeCaps` is `R i` from `CInfFramedDisc.exists_coreFixed_strictNormalThinning` applied to the output `E` of `exists_tripleFree_transverse_discFamily` applied to the *original* height-2 caps `height2CapDisc G i`. The thinning is CORE-FIXED (`discCoreMap4D D' = discCoreMap4D D`), so the double points of the prepared cap are exactly those of `E i`, which are exactly those of `height2CapDisc G i` up to the shear `normalShearDisc`.
  (2) `normalShearDisc D r₀ φ` sends the core `(u,0)` to `(u, s(u) + φ(u))` with `s(u) = normalScaleFactor r₀ u`. For `‖u‖ ≤ 1/2` the scale factor is `1/2`, so `s(u)` is CONSTANT there; hence two core points `u ≠ v` with `‖u‖,‖v‖ ≤ 1/2` are identified by the shear iff `φ u = φ v` and `u ≠ v`.
  (3) Therefore the prepared cap has NO self-intersections whenever the shear `φ` is injective on the relevant region, and in general its double-point set is the pullback of `φ`'s self-collision set. The compiled `disc_pert_transverse_stability_self` transports the *signs* of the OLD double points along a bijection `e_self`, but the shear's NEW double points (created by `φ` folding) are not covered by that transport.
  (4) Consequence: the prepared caps of the generic preparation have *uncontrolled* self-intersection signs. The only way to obtain `cap_balance` for a cap with genuine self-intersections in this repo is to CONSTRUCT the cap with a controlled double-point set, i.e. via the `OAIBridge.multiKinkFramed` device (which produces exactly `k` transverse double points with prescribed signs `σ : Fin k → Bool` and, crucially, `boolSignSum σ = 0` giving `k₊ = k₋`).
2026-12-05T22:45Z — G4 fourth milestone (the decisive transfer): two new FAB2 files compile exit 0 with ZERO warnings and `#print axioms` exactly `[propext, Classical.choice, Quot.sound]`.
  (a) `Poincare4DModern/Core/P1BFAB2_ShearDoublePoints4D.lean` — `fab2_shear_core_eq` (the sheared cap's core is the graph image `u ↦ D.extMap (u, φ u)`, i.e. the compiled `normalShearDisc_core_eq`) and `fab2_shear_dp_injective_first` (no two distinct new double points share their first core coordinate).
  (b) `Poincare4DModern/Core/P1BFAB2_ShearInjective4D.lean` — **the balance transfer**: `fab2_shear_of_injective_core_has_injective_core` and `fab2_selfInterSignSum_zero_of_shear_of_injective_core`. Statement: for a disc `D` with injective core, and any normal shear `φ` that is *small enough in the sense of the compiled `disc_pert_transverse_stability_self`* (there is `ε > 0` such that `‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε` on `ClosedD2`), the sheared disc `normalShearDisc D r₀ φ` still has an injective core and hence `discSelfInterSignSum orient (sheared) = 0`. Proof: the compiled stability theorem produces a sign-preserving bijection `e_self : S ≃ S'` between the old and new ordered double-point sets; when `S = ∅` (injective core) the inverse image of any new double point under `e.symm` is an old one, contradicting emptiness; hence `S' = ∅`.
  Consequence for G4: the *whole* preparation pipeline consists of normal shears plus a core-fixed normal thinning (`exists_coreFixed_strictNormalThinning` satisfies `discCoreMap4D D' = discCoreMap4D D`), and the ORIGINAL height-2 caps have `doublePoints = ∅` (`BKKPR15_16_A3_Height2Model4D.lean:1128-1131`). So the balance of the prepared caps reduces to the balance of the original caps, PROVIDED the shears used by the preparation are "small enough" in the sense above.
  STILL OPEN (the precise remaining G4 gap): the compiled preparation `exists_transverse_cap_perturbation` does NOT use `disc_pert_transverse_stability_self`; it uses its own local argument (`local_manifold_transverse_stability_normal_pert`) with its own margins, so it is NOT yet proved that its shears satisfy the `ε`-smallness hypothesis of `fab2_selfInterSignSum_zero_of_shear_of_injective_core`. Also open: the *iteration* over the finite family of shears (one per ball of a finite cover) and P1C's `P1CSelectedCrossingMeridianFills`.
2026-12-05T23:35Z — G4 fifth milestone: `Poincare4DModern/Core/P1BFAB2_SignSumInvariant4D.lean` compiles exit 0 with ZERO warnings; all three `#print axioms` exactly `[propext, Classical.choice, Quot.sound]`.
  The file compiles `fab2DPToOrdered : fab2DP D ≃ orderedDPSet4D (discCoreMap4D D)` (the explicit bridge from the engines' `ClosedD2 × ClosedD2` form to the `Euc2 × Euc2` form that `selfInterSignSum4D` sums over), `fab2_orderedDPSet_finite_iff_dp_finite`, and — the central G4 transfer lemma — `fab2_selfInterSignSum_eq_of_signPreserving_equiv` together with its engine-form wrapper `fab2_selfInterSignSum_eq_of_engine_equiv`: **the algebraic self-intersection number is invariant under a sign-preserving bijection of the ordered double-point sets** (proved by reindexing the sum with `Finset.sum_bij`).
  THIS SUPERSEDES the "ε-smallness" story of the 22:45Z milestone for the `exists_tripleFree_transverse_discFamily` step: the two engines `disc_make_transverse_to_discs_and_avoid` (`BKKPR15_16GlobalProp16Unconditional4D.lean:7665`) and `disc_eliminate_bad_self_dp` (`:7183`) each export their OWN sign-preserving bijection `e_self : {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃ {p | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2}`, which is exactly the `fab2DP` form. So the balance is transported along those steps with NO size hypothesis at all; the `e_self` mechanism, not the ε, is the right transfer.
  STILL OPEN (now sharply localised): the ONE remaining step of the preparation chain that exports no `e_self` is the FIRST one, `exists_family_transverse_caps_v3` → `exists_transverse_cap_perturbation` (`BKKPR17_18PushOff4D.lean:710`), whose perturbation is the one-parameter normal shear `φ u = boxBump2D c r u • v` (compiled `normalShear4D`, `PushOff4D:262`); the engine proves transversality via its own local argument `exists_normalShear_preserves_transverse` and exports no `e_self`. The recommended route is now (b): prove the balance directly for a ONE-PARAMETER shear (the double points come in opposite-sign pairs — the 2-kink picture of `OAI_A8_KinkyLayerChart4D`), which needs no comparison of margins. Also open: P1C's `P1CSelectedCrossingMeridianFills`.
2026-12-05T23:51Z — G4 sixth milestone: `Poincare4DModern/Core/P1BFAB2_EngineTransfer4D.lean` compiles exit 0 with ZERO warnings; all five `#print axioms` exactly `[propext, Classical.choice, Quot.sound]`.
  The file makes the algebraic invariance of §14 **directly usable with the compiled engines**:
  (a) `fab2_DP_finite_of_equiv` and `fab2_orderedDP_finite_of_equiv` — the finiteness bookkeeping that `discSelfInterSignSum`'s `if h : (orderedDPSet4D core).Finite` branch needs (the new double-point set is the image of the old one under the engine's `e_self`, hence finite).
  (b) `fab2_selfInterSignSum_eq_of_make_transverse_engine` — the balance is transported by `disc_make_transverse_to_discs_and_avoid`, the FIRST engine of `exists_tripleFree_transverse_discFamily`. No size hypothesis.
  (c) `fab2_selfInterSignSum_eq_of_eliminate_bad_self_engine` — the balance is transported by `disc_eliminate_bad_self_dp`, the SECOND engine. No size hypothesis.
  (d) `fab2_selfInterSignSum_eq_of_two_equivs` — the composition of two sign-preserving equivalences is sign-preserving, so the two engines compose.
  Consequence: the step from `V3PreparedTransverseCaps` to `V3PreparedTripleFreeCaps` — the step whose output G4's `cap_balance` is about — **provably does not change the algebraic self-intersection number**. Together with the core-fixed thinning (`discCoreMap4D D' = discCoreMap4D D`, so the sign sum is literally unchanged), the balance of the triple-free cap equals the balance of the prepared cap.
  STILL OPEN, now reduced to exactly TWO links:
  1. the FIRST step of the chain, `exists_family_transverse_caps_v3` → `exists_transverse_cap_perturbation` (`BKKPR17_18PushOff4D.lean:710`), whose perturbation is the one-parameter bump shear `φ u = boxBump2D c r u • v` (compiled `normalShear4D`, `PushOff4D:262`) and which exports NO `e_self`; the engine picks its amplitude `‖v‖ < ε_tot` from its own margins, and `ε_tot` is not related to the `ε` of `disc_pert_transverse_stability_self` (which is produced non-constructively from the old double-point set) — so route (a) of §14 is genuinely blocked;
  2. P1C's `P1CSelectedCrossingMeridianFills` (`OAI_P1C_SelectedCrossingFills4D.lean:44`).
  Route (b) of §14 (prove the balance directly for a one-parameter shear, where the double points occur in opposite-sign pairs — the 2-kink picture) remains the recommended route for link 1.
2026-12-06T00:04Z — G4 seventh milestone: `Poincare4DModern/Core/P1BFAB2_ChainTransfer4D.lean` compiles exit 0 with ZERO warnings; all five `#print axioms` exactly `[propext, Classical.choice, Quot.sound]`.
  New compiled facts:
  (a) `fab2_selfInterSignSum_eq_of_coreMap_eq` — **two discs with the same core map have the same algebraic self-intersection number** (the strongest form of the invariance; needs NO finiteness hypothesis, since the sign sum is a function of the core map alone).
  (b) `fab2_DP_eq_of_coreFixed_thinning` — the core-fixed thinning preserves the ordered double-point set exactly.
  (c) `fab2_selfInterSignSum_eq_of_coreFixed_thinning` — the core-fixed thinning leaves the sign sum UNCHANGED.
  (d) `fab2_preparedCap_balance_of_transverse_chain` — the FULL chain reduction: with `D₀ → D₁` the bump shear (first step), `D₁ → D₂` the two transverse engines, `D₂ → D₃` the core-fixed thinning, the hypothesis `hfirst : discSelfInterSignSum orient D₁ = discSelfInterSignSum orient D₀` gives `discSelfInterSignSum orient D₃ = discSelfInterSignSum orient D₀`.
  (e) `fab2_preparedCap_balance_zero_of_injective_core_of_transverse_chain` — if `D₀` has injective core then the triple-free cap's balance is `0`.
  ⇒ G4's `cap_balance` now reduces to EXACTLY ONE unproved statement: the balance is transported across `exists_family_transverse_caps_v3 → exists_transverse_cap_perturbation`. Every other step of the preparation chain is compiled and unconditional.
  The precise remaining lemma needed: `fab2_selfInterSignSum_eq_of_oneParamShear` — for a shear whose core displacement is `φ u = boxBump2D c r u • v` (a scalar multiple of a FIXED vector `v`, i.e. the one-parameter bump of `normalShear4D`, `BKKPR17_18PushOff4D.lean:262`), the algebraic self-intersection number is unchanged, with no ε-margin hypothesis. Geometric reason: the shear displaces the core along a fixed direction, so the double points come in pairs with OPPOSITE signs (the 2-kink picture of `OAI_A8_KinkyLayerChart4D`).
  ALSO STILL OPEN: P1C's `P1CSelectedCrossingMeridianFills` (`OAI_P1C_SelectedCrossingFills4D.lean:44`).

## 2026-12-06T01:16Z — read-only diagnosis segment: G4's last link characterised exactly (§17)

No Lean file was written or built in this segment (the handover rewrite was overdue and
took priority).  Findings, all verified against the compiled sources:

* **The support-hypothesis incompatibility.**  `disc_pert_transverse_stability_self`
  (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:4986`) is a *radial*-shear theorem:
  it demands `hφ_supp : ∀ u, r₀ < ‖u‖ → φ u = 0`.  The preparation engine's shear
  `normalShear4D c r v` (`Core/BKKPR17_18PushOff4D.lean:261`) has core displacement
  `boxBump2D c r u • v`, supported on a *ball* around `c`, and is **not** zero on any
  annulus `r₀ < ‖u‖`.  The two support conditions are incompatible, so the compiled
  stability theorem cannot be applied to the engine's shear.  **This refutes route (a)
  (the ε-smallness link) as formulated.**
* **The engine's total perturbation is not one-vector.**  `exists_transverse_cap_perturbation`
  accumulates `w_{k+1} u = w_k u + boxBump2D (c a) r u • v_a` with a *different* `v_a`
  per step, so `w' u = Σ_a boxBump2D (c a) r u • v_a` is not a scalar multiple of a
  single fixed vector; the reflection involution does not apply.  **This refutes route
  (b) on its own terms.**
* **The model grope carries only finiteness.**  `SmoothModelHeight2Grope4D`,
  `Stage2BasisAttachments`, `V3PreparedTransverseCaps`, `V3PreparedTripleFreeCaps` have
  no emptiness and no balance field; the `doublePoints = ∅` facts are private to
  `Core/BKKPR15_16_A3_Height2Model4D.lean:1128-1131` and are not exported.  So the
  "injective core ⇒ balance 0" shortcut does **not** apply to the general `G_W`.
* **`cap_balance` is consumed in exactly one place**: `E.cap_balance k (B.capIndexEquiv t)`
  at `Core/OAI_A8_ThreeLevelTowerChart4D.lean:1209` → `hf_bal` at `:570` → used at `:685`.
  `V3BalancedCoreCaps.exists_separatedFrames` preserves the balance literally.
* **Next step (new §17 "Exact next step"):** the deliverable is
  `Core/P1BFAB2_BumpShearStability4D.lean` — the *ball-supported* analogue of
  `disc_pert_transverse_stability_self`, exporting the sign-preserving `e_self` for the
  bump shear, so that the engine's induction yields the balance along the whole chain.

* **2026-12-06T02:05Z** — `Core/P1BFAB2_BumpShearStability4D.lean` COMPILES (exit 0, zero
  warnings, 5 theorems, axioms clean): the bump shear's four structural facts (core
  displacement = normal offset `boxBump2D c r u • v`; no motion outside `c (3r/4)`;
  constant offset on `c (r/6)`; offset norm `≤ ‖v‖`).  HANDOVER §19 records the new
  finding that `cap_balance` is consumed at exactly one place and is *equivalent* to
  `boolSignSum σ = 0` for the unordered double points (the sign is symmetric in
  dimension 4), and that the whole of G4 now reduces to ONE mathematical question:
  does the push-off by a normal displacement field preserve the algebraic
  self-intersection number?
