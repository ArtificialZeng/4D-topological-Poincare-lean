# Actual closed-tube exterior and overlap coordinates

AUTHOR_COMPILED. One mathematical module and the all-owned audit pass official Lean 4.35.0 with zero warnings. All 37 owned declarations, including private/generated/internal declarations and generated names in imported namespaces, use only propext, Classical.choice, and Quot.sound.

The precise input is a Hausdorff topological space X, an open O in X, the SAME given full tube T : Ball3 r × Circle ≃ₜ O, and real radii 0≤s<r. There is no supplied closed tube, compactness/closedness certificate, clearance hypothesis, desired overlap map, fundamental-group identity, or simple-connectivity input. The construction keeps the literal Circle parameter of T.

`closedNormalInclusion hsr` is the normal-coordinate inclusion from the genuine Euclidean closed ball of radius s into the SAME original open ball of radius r. `closedTubeMap hsr O T` is literally T after that inclusion times the unchanged Circle. `closedTubeSet hsr O T` is its actual range K_s. Compactness follows from the compact closed ball times Circle and continuity of the literal map; Hausdorffness then proves closedness. Every image point belongs to O.

`tube_mem_closedTube_iff` proves, for every original tube coordinate w,

    (T w).val ∈ K_s  iff  norm(w.1.val) ≤ s.

The forward direction uses injectivity of the SAME T to recover the original normal coordinate. The reverse direction includes that actual coordinate into the closed normal ball. `circleSet_subset_closedTubeSet` additionally proves that the SAME given zero section belongs to K_s when 0≤s. Thus the requested nonnegative-radius geometry includes the degenerate s=0 case; a positive radius is a direct specialization.

`closedTubeExterior` packages the actual K_s complement as an open subset of X. `closedTubeOverlap` is that exterior intersected with the SAME original O, in that order. `closedTubeExterior_union_tube` proves the cover K_s complement union O = univ from K_s subset O. `closedTubeOverlap_eq` identifies its underlying set literally with K_s complement intersect O.

The model overlap is exactly

    Annulus3 s r := {x : EuclideanSpace R (Fin 3) // s < norm x and norm x < r}.

`annulusTubeHomeomorph hsr O T` is an actual homeomorphism from Annulus3 s r × Circle onto that actual overlap. Its forward map is the literal annulus-to-open-ball inclusion followed by T, with the Circle parameter unchanged. Its inverse is T.symm on the actual O coordinate; the exact closed-tube membership theorem proves its normal norm exceeds s. Both inverse laws and continuity in both directions are proved.

`annulusTube_inclusion` states the commuting square as a literal equality INSIDE O. `annulusTube_inclusion_ambient` states the same equality after the ambient subtype inclusion. Both reduce by reflexivity to T on (the original normal-coordinate inclusion, w.2). No model circle or replacement tube is selected. `closedTube_exterior_geometry` packages compactness, closedness, containment, the actual open cover, all-point membership equivalence, and inclusion of the unchanged zero section from 0≤s<r.

The basic geometric constructions and overlap equivalence actually require only s<r. The final requested bundle uses 0≤s, which also proves 0<r and places the zero section in K_s. This strengthens the contract without adding a desired-input premise.

## Source and build evidence

The selected mathematical receipt is `build/ClosedTubeComplementCoordinates-003.json`; its successful log is empty. The selected all-owned audit is `build/Audit-001.json`. Both have exit code 0, matching before/after/current source hashes, and matching current log/object/frozen environment fingerprints. The two unsuccessful attempts remain local diagnostic history, outside the selected host manifest. No mathematical source or frozen environment was changed after the selected successful builds.

Audit enumerates constants by owned module ID, not namespace prefix. It includes, for example, the generated `Poincare4D.CodimThreeCircleComplement.normalZero.eq_1` declaration owned by this new module. It rejects owned axioms, unsafe/partial declarations, implementedBy replacements, and all axioms outside the standard three. This checks all 37 new owned declarations; it is not a new whole-project or inherited-dependency audit.

The exact host manifest selects 11 files: the mathematical source, Audit, build.py, frozen environment, the two successful receipt/log pairs, REPORT, verification, and READY_FOR_COMMIT. Ten non-self files have SHA256 bindings. Objects, caches, .gitignore, and failed diagnostics are excluded. All source writes stayed within this exclusive scope; no Git/index/state, registry, old mathematical source, or dependency object was edited.

## Dependencies and ownership

The only directly imported owned prerequisite is the root's unchanged `TubeComplementCoordinates.lean`, source SHA256 919fa96370953bbffdebf1b9687c201a139988e890282d7460c6bf4371225d56. Its existing official435 first mathematical receipt matches the current source/log/environment, and verification.json binds the exact resolved object as well. The parent's native environment snapshot, SHA256 675e10b7f52ae9f041139fcc50c441b4da46be762bf3bfa01364a374807f3810 at copy time, supplies the original root object banks; only this task's own objects path and scope metadata were added. Reference compact-ball, Circle and topological facts were consumed through those existing official435 objects. No dependency or unchanged base was rebuilt.

The closed-tube geometry and actual overlap maps here are new Codex work. The parent owns the generic full-tube coordinate module and the global group assembly. DS110 separately owns the annulus-times-Circle fundamental-group supplier and is not imported or duplicated here. The original index-two attaching tube is already committed at fcfc2a6117c8d1fa5a5161b1858794b9d5882b06 and is available in the inherited environment; it is not directly imported by this generic geometry module.

The root's live whole-candidate host identity is not inferred or fabricated. Its actual prerequisite is source/receipt/object/environment bound; the parent owns its final host integration. No Git access was performed.

## Claim boundary

This provides the exact geometry needed to apply the separately proved annulus inclusion theorem. It does not prove a fundamental-group isomorphism, simple connectivity, or the final original-data identification with canonical59's positive closed attaching-tube image. The parent supplies that final original geometric identification and group assembly. No global surgery, duality, Whitney disk/framing extension/move, cancellation, product, Poincare, formal semantic acceptance, or original-theorem completion is claimed.
