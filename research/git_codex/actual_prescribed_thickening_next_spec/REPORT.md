# Prescribed first-column thickening: exact next producer

The executable new leaf is `Poincare4D.ActualPrescribedThickeningNextSpec.prescribedNativeThickeningTarget`, in `source/PrescribedThickeningTarget.lean`. It keeps the SAME map d, the SAME supplied native vector u, and produces a genuine smooth rank-four map on an open product neighborhood. Its full first jet is

`dH(z,0)(a,w) = dd(z)(a) + w.re • u(z) + w.im • second(z)`.

In particular, `dH(z,0)(0,1)=u(z)` is equality of native vectors, not just equality in the normal quotient. Neither H nor a normal frame nor a successful jet is a premise. The source open room is contained in the original room on which u is actually smooth. This is a missing prescribed consumer of existing constructions, not a new generic tubular-neighborhood proof.

## What already exists and what it does not say

1. C3 `actualPrescribedNormalCompletionTarget_holds` (`PrescribedNormalCompletion.lean:136`, expanded raw consumer at 174) preserves the original u and supplies a smooth second vector and an actual quotient basis on a smaller open room. Reuse it unchanged.
2. C4 `originalImmersedNormalThickeningTarget_holds` (`OriginalImmersedThickeningCore.lean:19`) constructs a new boundary-clean filling from A/D and then chooses a free normal frame. Calling it again would lose the already selected corrected disk and its prescribed first column. The internal `normalThickeningZeroJetTarget_holds` also chooses a free frame before constructing its map.
3. The required lower-level construction already accepts arbitrary smooth native columns: `constructed_normal_family_smooth` (`ConstructedNormalFamily.lean:34`), `weighted_master_normal_first_jet` (`WeightedNormalJet.lean:48`), and `native_product_jet_equiv` (`NativeProductJet.lean:17`). The finite atlas is produced by `subordinateNativeAtlasTarget_holds` (`SubordinateNativeAtlasCore.lean:12`). `native_normal_block` (`NativeNormalBlock.lean:13`) supplies the real block equivalence from the actual quotient basis, and `uniform_native_full_rank_room` (`NativeFullRankRoom.lean:79`) produces the positive uniform normal radius. These should be reused, not reproved.
4. C1 `actualFrameFromThickeningTarget_holds` goes in the reverse direction, from an existing H to its actual free vertical frame. Its first column can later be identified with u using the new literal jet. It cannot be used circularly to obtain the prescribed H. Its branch-jet and normalized-plumbing targets still require exact local endpoint equations; those are not consequences of a prescribed first jet.

## Exact original consumer

`originalSelectedPrescribedThickeningTarget` is frozen on the SAME
`Z : ActualOriginalZeroPrescribedFraming.ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m`.
Z is a genuinely produced record from the original zero theorem, not a new raw zero assumption. No extra zero, smooth germ, successful homotopy, frame or tube is an input. The output retains:

- Z.disk.beta itself on the entire zero section;
- a smooth native first vector on an open neighborhood of the full physical complexLens;
- a tube whose actual first jet equals this vector pointwise;
- a real smooth whole-frontier germ and equality of normal quotient classes on a produced OPEN frontier neighborhood;
- a nonzero same-base homotopy from the literal transported OLD theta to the tube's first quotient column, stationary on the actual prescribed anchors.

The selected frequency is unchanged. The result does not replace arbitrary `circleFrontier e he` by a smoother favorable parametrization. The source e is only a homeomorphism. The physical source and all original A/E/W/B/theta parameters remain in the raw type.

## Proof DAG, with current status honestly separated

- P1 (NEW): use C3 completion, form columns ![u,second], and reuse C4 finite chart motions to prove `prescribedNativeThickeningTarget`. This is independently executable now.
- G (separate author): the original all-integer prescribed smooth-germ producer, whose frozen target is `ActualIntegerSmoothGermNextSpec.integerSmoothPrescribedBoundaryGermTarget`. Its proof status must be obtained from its own actual receipts; this spec does not treat the target declaration as a theorem.
- ZG (separate author): C4 `homotopyZeroExtensionTarget` / anchored variant. Initial inspection found only the target and first section module. Parent later supplied actual PASS observations for `ActualHomotopyZeroExtension-002` and `ExactHomotopyZeroConsumers-002` at 18:07:24 UTC; the author gate was still running. Consume those actual proof bytes/receipts when resolving the dependency, not the target declaration. This converts the actual boundary homotopy plus Z.winding_zero into a smooth full-lens native vector preserving the germ's quotient class near the frontier.
- P2 (NEW assembly after G/ZG): apply G to Z's actual fitting/insertion/same_map, use Z.integer and Z.winding_zero in ZG, then P1 with d=Z.disk.beta and K=complexLens. Contractibility comes from the same original source disk homeomorphism, rank/interior from Z.disk. Intersect the produced frontier room with P1.omega. Its endpoints remain literally the OLD transported class and the actual first column; retain anchor equality.
- Further geometric leaves remain OPEN: a full nonzero-radius attaching collar with prescribed parameter markings, compatibility with finite double-point charts/branch jets, compact collision exclusion and the actual finite plumbing pair. A whole normal first jet does not yield these by definitional rewriting.

## Scope limits

The resulting H is immersed on a neighborhood; it is not globally embedded. No Whitney move, disk embedding theorem, 2/3 cancellation or final Poincare theorem follows from this packet alone. The normal quotient basis has two ordered columns, but no additional ambient-orientation compatibility or prescribed second boundary vector is silently claimed. On the full boundary the original nonsmooth representative is retained by nonzero homotopy, while actual anchors retain its value. The genuine smooth germ is retained as a QUOTIENT germ; tangent representatives of it need not be literally equal.

This is a bounded reuse/specification audit of existing project mathematics. Mathematical source correspondence is the same native normal-bundle completion and finite chart-motion construction already formalized by the listed suppliers, not an appeal to Freedman's core conclusion.

## Verification

Only frozen target elaboration is performed here. A target compiling does not prove either target. Failed namespace-resolution attempts are retained with their original logs and source snapshots; the final accepted receipt and target SHA are in TARGET_FREEZE.json. No foreign mathematical source, author session, index, branch, permissions or model process was changed.

Accepted target: `PrescribedThickeningTarget-003`, exit 0, zero warnings; SHA-256 `e218822927d40f113a12e41bb0ecfb164e1d70e33847fd53b2d4c5a1351945cf`. The two target definitions use only standard three axioms. This is type elaboration, not proof completion.

Parent is separately assembling the SAME zero-selected disk post-insertion ledger and actual whole collar in `actual_zero_correction_ledger`; C2 must not duplicate that work. This packet preserves the selected disk so those results remain composable.
