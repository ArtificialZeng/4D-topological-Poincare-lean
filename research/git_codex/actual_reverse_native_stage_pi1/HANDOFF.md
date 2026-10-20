# Handoff — CX-ACTUAL-REVERSE-NATIVE-STAGE-PI1

Proof commit: `0fe73926f6c6af540bfa9addc30b2fd3d72153fa`.

The target theorem is `Poincare4D.ActualReverseNativeStagePi1.exists_same_original_reverse_native_stage_pi1` in `SameOriginalReverseStagePi1.lean`. Under the original `OriginalRealization`, injectivity of native critical values, physical-end regularity at each native critical value, a genuine original critical point of intrinsic index at most two, an arbitrary outer interval containing its value, and `η > 0`, it internally chooses the singleton window and actual negative indexed joint family. It internally uses the positive-height superlevel SDR and the proper-baseline all-cell attachment. Its conclusion gives an arbitrarily short symmetric original crossing interval, regular endpoints, path-connectivity transfer, and bijectivity of the fundamental-group map of the literal original superlevel inclusion for every incoming basepoint.

The final subtype conversion is proved through explicit `Homeomorph.setCongr` maps between the original cut and the two numerically equal sublevels. The natural inclusion is factored as those maps around `actualStageInclusion A`; the induced group maps compose, and the homeomorphisms induce bijections. This keeps the natural-inclusion conclusion explicit and avoids a dependent rewrite of the interval-order proof.

Validation evidence is in `verification.json`: Lean 4.35.0, Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`, all eight scoped sources compiled with their recorded hashes matching, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`. The scoped sorry/admit/custom-axiom scan passed.

This closes the singleton crossing producer for the actual finite reverse-slab consumer; it does not prove the complete finite reverse slab, DET, proper product, recognition, or the original Poincaré theorem. Next: consume this result in `CX-ACTUAL-FINITE-REVERSE-SLAB-PI1`, then continue toward the actual original proper product/recognition chain. The global theorem remains incomplete.
