# Independent bounded semantic review — PASS

PASS for the exact three-module claim: a genuine full codimension-three circle tube produces bijectivity of the actual zero-section-complement inclusion on fundamental groups at every basepoint; ambient simple connectivity gives complement simple connectivity; the native specialization is the complement of the SAME original index-two attaching sphere in its SAME actual incoming level. No semantic defect found in this claim.

This review does not accept an original working-middle simple-connectivity theorem, a surgery-through-critical-point transport of pi1, a positive closed-tube complement theorem, Whitney/DET/cancellation, a product, or the original topological Poincare theorem.

## Independence and bounded scope

Reviewer authored none of the three target mathematical files. Reviewer previously authored the separate imported `open_cover_pi1_replacement` producer; that authorship is disclosed rather than described as independent review of that prerequisite. This review independently reads the three new target files and necessary direct semantics from `ActualIndexTwoCircleTube`, the original `ActualAttachingProductNeighborhood`, and DS109's `PuncturedThreeBallPi1`. It does not redo the prior global library audit or recompile those sources.

Reviewed target files, relative to `/Users/zeng/Lean4D-worktrees/codex/`:

| Source | SHA-256 |
|---|---|
| `research/git_codex/actual_attaching_circle_pi1/TubeComplementCoordinates.lean` | `919fa96370953bbffdebf1b9687c201a139988e890282d7460c6bf4371225d56` |
| `research/git_codex/actual_attaching_circle_pi1/ActualCircleComplementPi1.lean` | `767b0ab72ded3fc550507dcb7f0226828e90ef3975115b722551073e2e85985d` |
| `research/git_codex/actual_attaching_circle_pi1/NativeAttachingCirclePi1.lean` | `89a300deebbcd767da952b944a00f479f1911622178992258a8b2fc5ec50c6f5` |

No target math commit SHA was supplied or inferred. The review is bound to these exact source bytes, existing selected object hashes, author receipts, and this scope's fresh Audit receipt. `source-snapshot.json` records the absolute source paths, all hashes, exact selected import objects, and directly inspected prerequisite source hashes.

## Chain semantics

### 1. Full tube and literal overlap — PASS

`TubeComplementCoordinates.lean` has an honest input `hr : 0 < r`, actual `O : Opens X`, and actual full homeomorphism `T : (Ball3 r × Circle) ≃ₜ O`, where `Ball3 r = {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ < r}`. It assumes only `[TopologicalSpace X] [T2Space X]` with `X : Type`.

The zero section is `(T (normalZero hr,z)).val`, and `circleSet` is its full range. Continuity plus compactness of the actual `Circle` makes this set compact and hence closed in T2 X. The complement is the literal open complement. The proof `complement_union_tube` covers all X because the entire zero section lies in the actual tube.

`tube_mem_circle_iff` uses injectivity of the full T, so a tube point belongs to the zero section exactly when its actual first coordinate is zero. `puncturedTubeHomeomorph` explicitly constructs and verifies both inverses between `PuncturedBall3 r × Circle` and `O ∩ circleComplement`; it is the full intersection, not a smaller germ, abstract homotopy model, or disconnected replacement.

### 2. Actual inclusion square and fundamental groups — PASS

`ActualCircleComplementPi1.coverIntersectionHomeomorph` only swaps the order of the literal intersection via `Homeomorph.setCongr (inter_comm ...)`. Its `intersection_square` is an equality of actual ContinuousMaps: actual overlap inclusion after this actual homeomorphism equals T after DS109's literal `tubeInclusion r`. It is proved pointwise by rfl. Both sides retain the same normal vector, same radius and identical Circle parameter.

DS109 supplies `tubeInclusion_fundamentalGroup_map_bijective r hr z`, deriving the two actual three-ball-factor simple-connectivity statements and comparing the genuine projections to the unchanged Circle. Neither this model result nor the target proof assumes the desired overlap or global-complement pi1 bijection.

`intersection_inclusion_bijective` picks an actual preimage z under the overlap homeomorphism. It compares maps at their actual image basepoints using the proved composition identity. Homeomorphism-induced bijections and the actual commutative square yield both injectivity and surjectivity of the true overlap-to-O inclusion. The proof explicitly reconstructs group preimages; no unjustified identification of unrelated based groups occurs.

`tube_pathConnected` uses simple connectivity of the actual Ball3 r and path connectedness of the true Circle product. `intersection_pathConnected` uses simple connectivity of the actual punctured Ball3 r and the full overlap homeomorphism. Thus nonemptiness of the chosen overlap point is genuinely supplied.

`circleComplement_inclusion_bijective [PathConnectedSpace X]` internally constructs PathConnectedSpace(circleComplement) from the true open cover and actual overlap via the reverse-PC producer. It does not retain complement path connectedness or any target pi1 certificate as an input. It then invokes the existing actual open-cover bijection, which returns both injectivity and surjectivity at the arbitrary supplied original complement basepoint x.

`circleComplement_simplyConnected [SimplyConnectedSpace X]` has the correct stronger ambient premise and internally supplied tube/overlap connectedness. Its result is exactly simple connectivity of that literal complement. It never replaces ambient X by a different-dimensional space.

### 3. SAME original attaching circle — PASS

`ActualIndexTwoCircleTube` is a necessary direct supplier inspected for this review. `circleCellBoundaryHomeomorph : Circle ≃ₜ CellBoundary 2` is the existing complex unit-circle to real two-coordinate unit-sphere homeomorphism followed only by a predicate equality. Its explicit value is `Complex.orthonormalBasisOneI.repr z.val`; it is surjective onto the SAME old CellBoundary 2 parameter, not an arbitrary new circle.

`attachingCircleTubeHomeomorph D` is the original `attachingTubeHomeomorph D`, composed with identity on the original three-dimensional normal ball and that precise circle-parameter homeomorphism. `attachingCircleTubeOpen D` is the original independently specified inverse-chart tube region, proved open. No desired tube is an input of the native pi1 theorem.

The underlying original definitions are literal: `AttachingLevel D = {z : X // f z = c - handleHeight D}`; `attachingTubeMap D` uses the SAME `D.χ`, original `attachingNormalScale D` and original normal coordinates. The old `attachingTube_zero_section` is a proved identity with `attachingSphereAt D` at every old parameter. `circleSet_eq_attachingSphere_range D` proves equality with the ENTIRE original sphere range using surjectivity of the explicit Circle parameter homeomorphism.

`NativeAttachingCirclePi1.attachingSphere_complement_inclusion_bijective` takes the original `D : MorseChart 5 2 (by decide) c I f`, actual incoming-level `PathConnectedSpace (AttachingLevel D)`, and any x in the literal complement of `range(attachingSphereAt D)`. It constructs the actual full tube from D, uses the generic theorem, and rewrites only the proved zero-section range equality. The resulting map is literally DG `subsetToAmbient ((range(attachingSphereAt D))ᶜ)` into THAT AttachingLevel D. It retains no complement connectedness, desired target map, nullhomotopy or pi1 isomorphism premise.

`simplyConnected_attachingSphere_complement` instead explicitly requires `SimplyConnectedSpace (AttachingLevel D)` and concludes simple connectivity of that SAME complement. This is not an inference from simple connectivity of W to a level. It is a conditional geometric producer ready for a separately justified working-level hypothesis.

## Compilation and all-owned gate — PASS

The original successful receipts `TubeComplementCoordinates-001`, `ActualCircleComplementPi1-005`, and `NativeAttachingCirclePi1-001` all have exit 0. Current source hashes equal their recorded before/after hashes, each current corresponding environment matches its receipt hash, and the actual logs match their recorded hashes. The original Tube log contains 2 unused-section-variable warnings; Actual contains 6 style/unused-section-variable warnings; Native contains none. They are nonsemantic warnings, not proof failures. No zero-warning author claim is made.

This review compiled ONLY new `actual_attaching_circle_pi1_acceptance/Audit.lean` with the root `native_environment.json` LEAN_PATH bank and existing objects (own output prepended). It did not compile any target or prerequisite source. First-resolved objects for the three audited modules are exactly the target scope's current objects, not alternate shadowed module copies.

`build/Audit-001.json` and `.log`: official Lean 4.35.0, exit 0. All 39 declarations owned by the three target modules were discovered by module ownership, including generated/private proofs and simp lemmas: TubeComplementCoordinates 29, ActualCircleComplementPi1 8, NativeAttachingCirclePi1 2. Every transitive axiom lies in `{propext, Classical.choice, Quot.sound}`; no owned axiom, unsafe, partial or implementedBy declaration. The four principal terminal `#print axioms` commands separately report exactly the standard three. The exact original theorem signatures are printed in the same log.

The fresh Audit receipt records real process start/completion UTC, exact argv/cwd, before/after source hash, environment hash, log hash and elapsed time. The review checked that source/log binding after completion. No dependency rebuild, source modification, Git/index or shared-state operation occurred.

## Remaining frontier

PASS is bounded to the full open-tube zero-circle complement and the literal original D specialization above. The positive closed-tube complement and subsequent actual critical-level pi1 propagation are separate consumers under development; this report does not duplicate or assume them. An original M/h/p wrapper must still provide an actually justified incoming working-level hypothesis before claiming its original complement is simply connected. Simply connected five-dimensional W alone was not used and does not fill that gap. Global dual/control, Whitney disk, DET, handle cancellation and proper-product obligations remain open.
