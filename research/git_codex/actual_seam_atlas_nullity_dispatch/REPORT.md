# Next seam-atlas nullity task: executable geometric leaf

**Decision: dispatch the explicit depth-two contraction into the SAME `saSet T v`, preceded by its strict-interior lemma. Do not dispatch a promise that the original marked cut circle is already null in that footprint.** Both exact raw leaf definitions have actually compiled. The full marked-cut nullity statement is recorded separately as an OPEN interface; its feasibility in this footprint remains unproved.

This is target preparation, not a proof of these targets or a repeat audit of ALL473. No author source was changed, no model was called, no dependency was rebuilt, and no Git/index operation was performed. The parent must approve dispatch. Full original Freedman semantic certification: NOT_REVIEWED.

## Immutable input and same-space constraint

The completed atlas is the actual Claude packet: junction `e780433da`, seam atlas `7106263cd`, exact consumers and ALL473 gate `1e295f3f9`, report `bfb0190a0`. `SOURCE_PINS.json` records full commit IDs, selected current-vs-commit byte equality, and source/snapshot/object/log matches for `SeamAtlas-001` and `AuditSeamAtlas-002` (both exit 0). This does not rehash the dependency bank.

`SeamAtlas.lean` defines `saSet T v := lasSet T v ∪ jSet T v`, inside the original corrected `ThreeStageLowSpineComplement T`. It contains the depth-one block `v` interior off the low spine, interiors of its depth-two children, and their entire corrected incoming seam with **strict** normal radius `< normalRadius`. `saFamily`, `saMarkedChart`, and `seamAtlas_holds` use this one literal footprint. Arbitrarily choosing a larger existential W would lose the specific atlas/cap compatibility just proved.

## Why the old all-loop theorem is not an immediate consumer

`actual_torus_product_neighborhood/source/SurgeryInput.lean:31` proves `innerPi1Zero_holds` by moving to `childTor` and using the older torus nullity. That theorem's first-coordinate nullity uses its second-coordinate nullity. The latter is explicit in `actual_distinguished_torus_pi1/source/CoordinateLoops.lean:211`: `wLoop_null_base` invokes `lemma41_meridian_filling` of the actual second-core meridian.

`MeridianFillingTarget.lean:65` and `LongitudeNull.lean:50` expose actual depth-zero parent points; the latter's `longitudeAt` is literally `blockIn T 0 (parentOf T v) (...)`. Thus restricting the old homotopy's codomain to `saSet T v` requires new geometry. Its physical-boundary and corner passage is another distinct issue. Mere openness, compactness of a disk image, or full depth-one/two seam coverage does not prove the required restriction.

No counterexample to nullity in `saSet` is proved here. Nor is the topological expectation of meridian survival promoted to a theorem. The inspected proof chain gives **no established reason** that the original cut generator can be contracted in this footprint without the missing depth-zero region. The next author must not describe this as an administrative subtype cast or promise that a boundary push-in will remove depth-zero dependence.

## Frozen executable task

Import `SeamNullityTarget`; namespace `Poincare4D.ActualSeamAtlasNullityDispatch`. The full typed statements are in `source/SeamNullityTarget.lean`, frozen before its first compile.

1. Prove `pushOffInteriorTarget`: for every original finite signed plumbing (including `n=0`), every `x : FiniteKinkCore.SourceDisk n` and `w : GlobalPlumbingPushOff.NormalDisk`, the two genuine strict inequalities
   `‖x‖ < outerRadius n` and `‖w‖ < normalRadius`
   imply `FiniteNormalPushOff.jointPush sign (x,w) ∈ blockInterior sign`.
2. Prove `depthTwoContractionInSeamTarget`: for every original T, v, depth-two u with `(T.children 1 u).1 = v`, the **specified** map `depthTwoRadial T u` stays in `saSet T v` at every time. Produce its continuous subtype-valued `F`, with exact pointwise formula, original `depthTwoLoop` at time zero, and one constant endpoint at time one.

There is no supplied homotopy, image-in-W premise, desired atlas, nullity, or avoidance certificate. `NoTerminalVertices` is not needed for this local leaf: it is valid for every actual child. It remains visible in the separately recorded original marked-cut goal. No rank or smoothness of a nullhomotopy is requested.

The fixed formula is

```lean
def depthTwoRadial (T : LevelTree) (u : Vertex T 2) (p : I × loopCircle) : BlockUnion T :=
  blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
    (shrinkSource _ p.1
      ⟨((depthTwoMark T u p.2).1 : Plane),
        sphere_subset_closedBall (depthTwoMark T u p.2).1.2⟩,
     shrinkNormal p.1 (depthTwoMark T u p.2).2))
```

This is exactly the old `ChildTorus.lean:642` contraction, now with a new, genuinely stronger codomain obligation. Its pointwise equation prevents replacing the original contraction or longitude by a successful abstract loop.

## Proof route using existing exact APIs

- `FiniteNormalPushOff.lean:104,108` gives the actual outside/hole formulas of `pushOff`; `jointPush sign (x,w)` is definitionally that map. Split with `FiniteKinkCore.closedPiece_cover`.
- `BlockAtlas.lean:329` `localInclusion_interior_iff` tests whether either literal realization coordinate has norm `< normalRadius`. `GlobalPlumbingPushOff.localSheet_realization` (line 30) and `ThreeStageSmoothAtlas.norm_planeTwist` handle BOTH signs and both sheets. The normal component supplies the strict bound even at a port interface.
- `BlockAtlas.lean:345` `outsideInclusion_interior_iff` is exactly the two strict inequalities for an outside representative. No physical-boundary collar theorem is needed for this leaf.
- `ChildTorus.lean:625` `depthTwoMark` uses the actual `markingTwist`; `FiniteCorrectedOuterMark.markingTwist_norm` preserves the full normal norm. It is `meridianRadius = normalRadius/2`, not the rim. For positive time, source radius is `(1-t)*outerRadius < outerRadius`; normal radius is at most `meridianRadius < normalRadius`, including time one.
- At time zero, `FiniteNormalPushOff.pushOff_outerCircle` identifies the map with `outerMark (depthTwoMark ...)`, definitionally the original `correctedMark` applied before the twist. Apply `SeamAtlas.seam_mem_saSet` to the full seam. This step must retain the full nonzero normal parameter; central-loop equality is insufficient.
- At positive time, apply the first leaf, then the already proved child-interior inclusion into `saSet`. `ChildTorus.depth2_mem` (line 372) proves the actual low-spine complement membership for every depth-two block point.
- Reuse `continuous_shrinkSource`, `continuous_shrinkNormal`, `continuous_depthTwoMark`, and `jointPush.continuous` to construct the subtype-continuous F. The original `depthTwoLoop_null` proof already has its exact continuity and endpoint calculations. Do not rebuild it abstractly or assume that its chosen existential witness has the stronger range property.

This supplies the actual child-longitude nullity used in the `child_lineLoop_null` chain. Transporting the remaining face-torus paths into the interior and contracting the original marked cut generator are still separate obligations. In particular the old `childTor` is on the physical boundary; its transfer into an interior chart must itself be controlled.

## Native immersed-cap interface: actually checked

`NativeCapCompatibility-002` exited 0. It verifies by `rfl`:

- `ManifoldRelativeImmersion.JFour = 𝓡∂ 4`;
- `ManifoldRelativeImmersion.ICoord = 𝓘(ℝ, ℂ × ℂ)`;
- `NativeImmersedCap.annulus ε = ThreeStageSmoothAtlas.annulus ε` for every ε.

It also verifies `T2Space (saSet T v)` by instance inference and typechecks the exact `NativeImmersedCap.cutLoop` with `X := saSet T v`, `Y := ⊤`, the literal `lChartedSpace (saFamily T v)` / `lIsManifold`, and `c := saMarkedChart T v hT j`, ε=`collarWidth/2 = 1/64`. Thus those aliases are no longer an uncertain model-interface blocker. The nullity and source inclusion in `nativeCutNullityGoal` are a **statement**, not proved by this probe. The source inclusion is already available from the existing marked-chart construction; the loop's nullity is not.

To use the cap theorem, the full original loop formula must first be matched: `saMarkedChart` on `((z:ℂ),(β:ℂ))` is the literal `innerTorPoint T v j (z,β)`. The existing `saMarkedChart`/`gMap_markFwd` and annulus marking formulas support this conversion, but this packet does not claim to have proved that final equality or to have produced a cap.

## Receipts and environment provenance

`SeamNullityTarget-001`: exit 0, peak RSS 3,632,416 KiB, clean log apart from requested `#print` declarations. It checks four definitions, not four proved mathematical targets.

`NativeCapCompatibility-001`: preserved failed import. The atlas-first dependency path selected an old partial DG alias and lacked `DifferentialGeometry.Topology.Morse.SmoothMorseChart.olean`. No mathematical failure and no dependency rebuild. The exact original environment bytes are retained in `environment/environment-001.json`.

`NativeCapCompatibility-002`: exit 0, peak RSS 3,748,448 KiB, no warnings. It uses the native-cap supplier's existing ordered dependency path before the remaining atlas fallbacks, with only this scope's objects and the sealed atlas objects prepended. The selected missing module's existing object hits are recorded in `environment/selected-missing-module.json`; no whole-bank inventory or copy was performed. Each probe was capped at 240 seconds / 5 GiB. Source snapshots, logs, receipts, the frozen source hashes, and historical environment bindings are retained.

The scope remains uncommitted and undispatched pending the parent's window. No infinite Casson standardness, immersed compression sphere, prescribed framing, pair separation, algebraic dual, DET or Poincaré result follows from this preparation.
