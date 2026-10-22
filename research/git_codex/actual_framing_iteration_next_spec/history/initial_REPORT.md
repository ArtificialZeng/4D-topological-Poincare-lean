# From one actual Euler step to prescribed zero framing

The next original consumer is a **finite geometric correction with retained prescribed section**, not integer induction alone. The independent two-sign ambiguity identified in this diagnosis has now been genuinely proved in `actual_two_sign_transition_orientation` (ALL28); no iteration is claimed.

## Source status that changes the dependency graph

The unchanged `prescribedRelativeEulerTarget` takes genuine `RelativeTwistGeometry G` and full `RelativeCoordinateAgreement` to a supplied old `WholeBoundaryIntegerData D`, then asks for

`n_new = n_old - orientationSign(L(tau,1/4)) * modelIndex(sg)`.

C1's `actualRelativeMatchingTarget_holds` is proved and preserves the SAME old D on the entire unchanged complement for EVERY old ambient tangent vector. It remains conditional on G. The later C1 SAME-full-V original assembler was actually refuted: at q=(tau,-eta), the cutoff replacement is the baseline while the full-V G.new_patch asks for the uncut patch. This does not refute G or the physical insertion. Root's precise repair keeps the original support V,D intact and uses the smaller geometry set `Vg = D ∩ {q | -eta/2 < q.2}`, where cutoff=1 and the whole rectangle remains contained. Producing G on Vg is a separate pending C1 proof; this note does not certify it completed or modify its frozen predecessor.

The main original sources are PrescribedRelativeEulerTarget.lean (CD actual_prescribed_framing_consumer_spec), RelativeMatchingMain.lean and TwistGeometryObstruction.lean (C1). Their exact current hashes are in SOURCE_PINS.json.

## The independent sign leaf is now closed

Merely knowing `modelIndex false=-1`, `modelIndex true=1`, and each transition has determinant sign ±1 does not show that the two native twists change the same old integer in opposite directions: unrelated coordinate orientations could cancel the model-sign reversal.

The completed `ActualTwoSignTransitionOrientation.twoSignNativeOrientationTarget_holds` uses SAME original B/theta/room/tau/epsilon and old D, both real PatchDisk/transitions, and both full relative coordinate agreements. At the unchanged model anchor (0,0), the actual plus reading equals minus the negative reading on every Four-vector. The native all-vector matching identifies their old readings, so their transition maps differ by -id there. Its real determinant is positive. Genuine rectangle GL homotopy propagates equality of determinant signs to all points, including each center. Nothing assumes an orientation of ambient X or globally orients native tangent coordinates.

`original_two_sign_euler_direction_choice` consequently produces, for each k=±1, a Boolean sign whose actual scalar term `-(orientationSign Lsg * modelIndex sg)` is k. It consumes the compiled native theorem. Thus the choice required for reducing |n| by one is available AFTER the real single-step geometry/matching/Euler equation is supplied. No common orientation premise or e1-only comparison was used.

## Why the output cannot simply be fed back

The frozen inserted collar at commit `02cf7fdc2` produces `C : WholeCollar O T Q S a b A`, with its map exactly the literal replacement and both original ambient corner germs. It deliberately does not produce `OpenWholeCollar ... E`: the twist changes the bottom inward tangent while that older record fixes the normal-only ribbon formula on an open patch.

`ProtectedGenericDisk` itself is parametrized by a general WholeCollar, so saying that this record intrinsically requires OpenWholeCollar would be inaccurate. But the current `WholeBoundarySection`, `WholeBoundaryIntegerData`, `NativeRoom`, `fittingData`, G and original single-step consumers specialize it to `B : ProtectedGenericDisk W.collar F N` with `W : OpenWholeCollar ... E`. The new C by itself neither rebuilds every protected-disk field relative to C nor makes the changed disk an input to those specialized consumers. An equality of boundary values cannot establish equality on an open collar.

There is an additional concrete locality issue: `NativeRoom.center`, `SphereRoom.source_box`, `NativeRoom.baseline`, `affine` and `time` currently use the physical midpoint 1/2. After the first twist that same midpoint's inward germ is changed. Calling the original midpoint producer again is not justified. The actual existing room chart does give original baseline formulas throughout a positive interval around 1/2, so finitely many smaller distinct subrooms are geometrically feasible. The named sources do not yet export a finite disjoint shifted-room family or a closed repeated-step theorem.

A useful next geometric producer is therefore: from the SAME original NativeRoom and an arbitrary finite m, internally choose m distinct physical time centers and sufficiently small positive scales, prove actual chart/source membership and pairwise disjoint compact source supports, and prove that earlier literal replacements preserve the unused room germs. Use the existing room's full chart formula and baseline interval; do not assume a successful protected family or invent another disk. This requires genuine shifted affine/source formulas (currently hardcoded to 1/2), not another invocation of the unchanged fitting theorem.

That finite room producer alone still does not complete correction. The later consumer must express one step for the current globally smooth immersed disk and its actual prescribed whole-boundary section, using a retained untouched room; transport the original section and full matching coordinates across each step; and retain self-pairs, original corners, and the accumulating new sheet-intersection ledger. This is a local-step/state interface, not permission to redesign the global project or weaken the original prescription. An alternative simultaneous finite replacement would need its own whole-source matching/excision proof; disjoint supports alone do not provide the integer sum.

## Small dependency graph and exact final extension

1. C1 produces G on Vg for the SAME literal insertion, then applies its proved full coordinate matching.
2. Root's actual relative Euler formula plus the now proved two-sign direction lemma gives a single ±1 correction.
3. C2's new general WholeCollar preserves full original arcs and endpoint germs; a finite unused-room/step-closure producer must carry these through the finite correction.
4. Repeated genuine steps, with matched integer conventions, reduce the original integer to zero. Natural-number arithmetic is not the missing geometry.
5. The existing `ActualIntegerFramingData.extension_iff` consumes that actual zero. It supplies a continuous nowhere-zero section of the LITERAL derivative-normal quotient, equal to the prescribed boundary values. Whole-frontier surjectivity of the same `circleFrontier e he` converts its circle form to every physical frontier point.

For the final disk d and the transported ORIGINAL theta, the exact output is

```lean
∃ tau : ∀ z : complexLens, DiskNormalQuotient d z,
  Continuous (fun z => (⟨z,tau z⟩ : NormalTotal d complexLens)) ∧
  (∀ z, tau z ≠ 0) ∧
  ∀ p : Frontier, tau (frontierBase p) =
    Submodule.Quotient.mk (transportedOriginalTheta p)
```

Here `transportedOriginalTheta` is explanatory notation for the actual original native lift at the unchanged boundary base point, not a new arbitrary section. Current `HasNonzeroExtension` is an exact continuous extension criterion. An exact smooth relative native framing requires a suitable smooth prescribed germ and relative smoothing consumer; the existing WholeBoundarySection record only demands continuity, so smoothness cannot be inferred by changing its label.

The existing `actual_winding_twist_additivity` changes a section's coordinates by u^n and computes its obstruction. It does not preserve the original Whitney prescription and cannot replace this geometric correction. Likewise `∃ theta, winding(theta)=0` would allow a favorable new section and is not the intended original consumer.

No new repeated-insertion target is frozen here: its concrete geometric input/output interface must first account for the changed collar and the unused rooms. No dispatch, foreign write, Git/index operation, model call or dependency rebuild was performed for this diagnosis. The separate authorized two-sign proof packet is sealed with its own receipts. Prescribed smooth framing, embedded clean Whitney disks/moves, extra-sheet removal, DET, Casson standardness and the full theorem remain outside the proved scope. Original expert semantic certification: NOT_REVIEWED.
