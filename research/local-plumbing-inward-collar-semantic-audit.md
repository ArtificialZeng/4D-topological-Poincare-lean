# Independent semantic audit: LocalPlumbingInwardCollar

Result: **pass, no correction requested**. This is a fresh source and kernel audit; the author source was not edited.

Frozen source: `formal435/Poincare4D/LocalPlumbingInwardCollar.lean`, SHA-256 `06b4c04c20cfd4484121b6c9d63a444482f0bb3ec152eaf8585c035fdee73745`.

The source constructs its map and inverse explicitly. For time `0 ≤ t < 1`, signed lateral parameter `−r ≤ s ≤ r`, and two actual unit complex phases, the two radii are

```
a = (1−t)r + (1+t)max(s,0)
b = (1−t)r + (1+t)max(−s,0).
```

Their minimum is `(1−t)r`, their difference is `(1+t)s`, and both are positive and at most `2r`. Conversely, actual image coordinates recover `t = 1−min(norm z,norm w)/r`, `s = (norm z−norm w)/(1+t)`, and the two phases by normalization. The strict nonzero-coordinate domain justifies every normalization and denominator. Both inverse identities and their continuity are proved, rather than supplied as structure assumptions. `collarSet_iff_closedCross` identifies the target with the actual closed cross with both axes removed, including the common-radius locus.

The two openness contracts have different correct scopes. `isOpenEmbedding_localCollar` is an open embedding into the **relative** local patch, with time zero and the closed lateral endpoints retained. It does not assert that this full image is open in ambient complex 2-space or the whole global quotient. For the latter, `openSource` imposes `t>0` and `−r<s<r`; its image has strict minimum and outer-radius inequalities. The actual existing local quotient chart then gives `localOpenCollar`. Restricting both phases to genuine short angular windows gives `angularCollar`, an open embedding from a product of four real open intervals into the actual global space. Port faces and time zero are correctly excluded from this four-dimensional chart statement.

The signed swap acts on the actual coordinates and reverses the signed lateral parameter while twisting both phases. The whole port formula fixes its long base coordinate at radius `2r` and contracts only the normal coordinate. Thus this is a geometric gluing-compatible port formula, not a decorative sign. Finally, `localCollar_eq_localHomotopy` identifies the explicit collar with the original local homotopy on its actual initial lateral point, using the actual coefficient `C=2`.

No global inward collar inverse, complete boundary collar, prescribed framing, or general Casson-handle conclusion is asserted here. The endpoint `t=1` is excluded, as it collapses onto the axes.

Independent checks: direct elaboration of the complete source with Lean `4.35.0-rc3` exited 0 with an empty diagnostic log. Eight selected public axiom queries exited 0 and used only `propext`, `Classical.choice`, and `Quot.sound`. The source plus five relevant dependencies retained all six pre/post hashes. Evidence is in `research/local_plumbing_inward_collar_semantic/`, including the exact query list and machine-readable `verification.json`.
