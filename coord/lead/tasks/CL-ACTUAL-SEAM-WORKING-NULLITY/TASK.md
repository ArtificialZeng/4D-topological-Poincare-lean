# CL-ACTUAL-SEAM-WORKING-NULLITY — two exact geometric leaves

Status: **ACTIVE ROOT CONTRACT for the existing Casson author.**

Suggested exclusive new author scope: `claude/research/git_claude/actual_seam_working_nullity/`. Keep the completed `actual_three_stage_smooth_atlas` source and all earlier nullity sources read-only. This is actual geometry in the original corrected quotient, not a repeated atlas audit.

## Inputs and frozen contract

Reuse sealed atlas `7106263cd` / ALL473 gate `1e295f3f9` / report `bfb0190a0`, and its actual `saSet T v`, `saFamily`, and `saMarkedChart`. The exact target source is:

`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_seam_atlas_nullity_dispatch/source/SeamNullityTarget.lean`

Its immutable content hash is in `TARGET_FREEZE.json`; `build/SeamNullityTarget-001.json` records official Lean 4.35 exit 0. Import this target from the packet's objects, or copy the source **byte-for-byte** into the new author scope and freeze it before proving anything. Preserve its namespace and statements. Do not change the parent relation, actual quotient, map, endpoint, or strict inequalities.

Prove these exact two declarations:

```lean
Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInteriorTarget
Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeamTarget
```

The first target takes only original `n`, sign, `SourceDisk` point x, `NormalDisk` point w and the strict original source/normal radius bounds. It proves actual `FiniteNormalPushOff.jointPush sign (x,w)` belongs to `blockInterior sign`.

The second takes only original `T`, depth-one v, actual depth-two child u and `(T.children 1 u).1 = v`. It proves all-time membership of the **fixed** `depthTwoRadial` in the **same** `saSet T v`, and constructs `F : C(I × loopCircle, saSet T v)` with the full literal formula, original corrected `depthTwoLoop` at time zero, and constant time-one endpoint. No successful nullity/image-in-W/avoidance premise is allowed.

## Concrete proof steps

1. Split the true finite source disk closed-piece cover. Use `FiniteNormalPushOff.pushOff_on_outerPiece` / `pushOff_on_holePiece` (jointPush is definitionally pushOff).
2. Outside: `ThreeStageSmoothAtlas.outsideInclusion_interior_iff`. Local patch: `localInclusion_interior_iff`, `GlobalPlumbingPushOff.localSheet_realization`, and `norm_planeTwist`; the strict normal bound is one realization coordinate for either sheet and either sign. Include `n=0` without an artificial positive-kink premise.
3. For `depthTwoRadial`, time zero is `outerMark (depthTwoMark ...)`, exactly the corrected seam with the original normal parameter. The old `depthTwoMark` uses `markingTwist`; `markingTwist_norm` preserves norm `meridianRadius = normalRadius/2`. Apply `seam_mem_saSet` to cover every angle, including both former junctions.
4. At positive time, `shrinkSource` has radius `(1-t)*outerRadius < outerRadius`; `shrinkNormal` has norm at most `meridianRadius < normalRadius`. Apply the first leaf and the existing child-interior inclusion into `saSet`. Use `depth2_mem` for actual low-spine avoidance; this includes time one with both coordinates zero.
5. Reuse the explicit continuity and endpoint calculations of `ChildTorus.depthTwoLoop_null` (lines 642–679), with `continuous_shrinkSource`, `continuous_shrinkNormal`, `continuous_depthTwoMark`, and `jointPush.continuous`. Build the real subtype-continuous F. Do not choose the old existential nullhomotopy and assert a new range bound for it.

## Acceptance

- Literal raw consumers for both exact targets, expanded to the original T/v/u and original jointPush formula.
- All owned declarations, including private/generated declarations, checked with the existing standard-three-axiom and safety protocol. No sorry, axioms, unsafe shortcuts or successful conclusion inputs.
- Official 4.35 bounded builds, preserve every attempt; use the existing atlas dependency environment read-only. No whole dependency rebuild. The optional native-cap compatibility probe in this spec is already successful and is not required to start or complete these leaves.
- Report exact source/object/log/receipt bindings and source manifest. Keep partial proof leaves if the final stronger codomain proof fails; state a concrete unresolved formula, never label the old complement-valued theorem as same-W success.

## Consumer and explicit stopping boundary

This is the missing working-interior version of the actual child-longitude contraction used in the `child_lineLoop_null` route. It supplies a real part of a future cap chain. It does **not** establish `originalMarkedCutNullityGoal` or `nativeCutNullityGoal`; both remain OPEN interface statements and are not acceptance targets for this bounded task.

The old marked torus proof uses `CoordinateLoops.wLoop_null_base → lemma41_meridian_filling`; its concrete construction enters the depth-zero parent (`LongitudeNull.longitudeAt`). Current `saSet T v` does not supply those depth-zero charts. The original face torus `childTor` also lies on physical boundary. Do not silently cast or push these paths into W, swap to another W, or claim a full original meridian contraction from the two leaves.

The already compiled adapter confirms `JFour = 𝓡∂4`, `ICoord = 𝓘(ℝ,ℂ×ℂ)`, equal annulus definitions, `T2Space (saSet T v)`, and type-correct `NativeImmersedCap.cutLoop ⊤ (saMarkedChart ...)` at `ε=1/64`. Once an actual same-W original cut nullity is supplied, the native cap is the genuine consumer. That remaining topology cannot be replaced by the model aliases.

No full smooth atlas, immersed compression sphere, pair separation, framing, infinite Casson standardness, DET or Poincaré claim.

Frozen exact specification commit: fb91fee87a42fa84d5be9b0dd01a563d8de18231. Do not treat the full marked cut loop goal as proved by these two genuine leaves.
