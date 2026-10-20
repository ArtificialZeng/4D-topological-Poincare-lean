# Genuine global critical-surgery complement gluing

Status: AUTHOR_COMPILED_ALL_OWNED_AUDITED. Four new mathematical modules produce an actual homeomorphism of the two genuine open unions, its actual inverse, all four branch evaluations, exact region/overlap correspondence and both physical-end set equivalences. The original M/h/p selected-realization consumer is proved. Independent semantic acceptance and Git integration belong to root. The original topological Poincare theorem remains incomplete.

## Exact original sets

All declarations are in `Poincare4D.ActualGlobalCriticalSurgeryComplement`. Fix the SAME index-two original chart Dq at c, h=`handleHeight Dq`, ell=c-h, upper=c+h/2 and T=upper-ell. The existing theorem h=`handleRadius Dq` squared identifies the original `BeltLevel Dq` with the literal full level upper without changing a point or its topology. Let rb=`barrierRadius Dq rho`, outer=`outerShellRadius Dq rho`, L=`chartComplementRadius Dq`, and r(x)=`morseNorm 5 (Dq.chi.symm x)`.

`incomingExterior` and `outgoingExterior` are exactly the original attaching/belt level subsets outside the SAME CLOSED rb chart ball. Both are relatively open.

`incomingLocal` is exactly `incomingActualRegion Dq (rho/2)` restricted by r(x)<outer. Its explicit description is: x is in the SAME chart target, `(rho/2)^2 < ||posPart(chi.symm x)||^2`, r(x)^2<L^2, and r(x)<outer.

`outgoingLocal` is exactly `outgoingActualRegion Dq (rho/2)` restricted by r(x)<outer. Its explicit negative-coordinate bound is `(rho/2)^2+h/2 < ||negPart(chi.symm x)||^2`, with the same chart target and upper radius bounds. The outgoing cutoff is genuinely asymmetric; equal source/target normal cutoffs are not assumed. `outerCollarOutgoing_mem_complement` derives this cutoff from the actual upper-level normal form and rb^2=2h+rho^2.

`incomingUnion` and `outgoingUnion` are the literal unions of their exterior and local regions. All four component regions and both unions are proved open. `incoming_overlap_eq` and `outgoing_overlap_eq` identify the intersections EXACTLY with the existing original open collar rb<r(x)<outer. Existing collar20 constructs an actual incoming point and its outgoing image, so these overlap/union regions are not made nonempty by a new premise.

## Actual map, inverse and gluing

`localComplementHomeomorph` restricts the preexisting SAME-chart `actualMorseComplementHomeomorph Dq (rho/2)`. Its two maps, inverse identities and continuity are proved. `localComplement_norm` derives exact norm preservation from the existing squared-norm law, and `localComplement_exterior_iff` proves that the restricted map preserves exterior membership in BOTH directions.

`exteriorComplementHomeomorph` is the existing protected actual endpoint homeomorphism, with only literal subtype reassociation. It evaluates the actual Phi at +T and -T. `exteriorComplementHomeomorph_eq_canonical_val` identifies its forward ambient values with `canonicalComplementHomeomorph`; no alternative transport or atlas is introduced.

`surgeryForward` uses this actual exterior map wherever the original source point is exterior and uses the actual local map on the rest of the union. `surgeryBackward` uses the corresponding exterior inverse or local inverse by the analogous target test. `surgeryBackward_forward` and `surgeryForward_backward` prove their two inverse identities using the actual existing inverse laws and the true exterior-membership iff. Neither inverse identity is an input.

For the real original `J`, `joint_branches_agree` derives agreement on EVERY source overlap point from `joint_endpoint_eq_local_complement_on_outer_collar`. This invokes the existing original native-interior/ODE uniqueness theorem on the true matching annulus intersected with safeSlab. It asserts no radial equality below rb or on a two-sided radial neighborhood. `joint_inverse_branches_agree` derives the target overlap equality from forward agreement, norm/exterior preservation and injectivity of the actual exterior homeomorphism.

`joint_surgeryForward_continuous` and `joint_surgeryBackward_continuous` use the two genuinely open preimage regions as covers of the union subtypes. Each restricted ambient composite is one of the actual continuous branch maps; the proved branch equalities identify the restrictions on all local points. Ordinary `ContinuousOn.union_of_isOpen` then proves continuity on each whole union, followed by literal subtype factorization.

The main object is

```lean
jointSurgeryUnionHomeomorph D0 J q hq hRho hRhoRadius Phi :
  incomingUnion (Dq := indexTwoChart (J.interior.D q) hq) ≃ₜ
    outgoingUnion (Dq := indexTwoChart (J.interior.D q) hq)
```

Its four `_apply_exterior`, `_symm_apply_exterior`, `_apply_local` and `_symm_apply_local` theorems give the literal ambient formulas on BOTH branches, including their entire overlap. The `_exterior_iff`, `_local_iff` and `_overlap_iff` theorems prove exact region correspondence in both directions, so a point cannot enter an unmatched part of the opposite overlap. `_ends` and `_symm_ends` preserve BOTH original physical-end SETS by iff. On the local-only part, both points lie in the actual closed rb ball, whose actual original-J disjointness from both ends is reused. No pointwise fixation of either end is claimed.

Mathlib `Topology/OpenPartialHomeomorph/Constructions.lean:173` supplies `OpenPartialHomeomorph.piecewise`, whose contract includes frontier-set matching. There is no compatible-open-union constructor in the inspected partial-homeomorphism files. This scope uses an actual geometric two-branch construction and the existing open-cover continuity theorem; it introduces no generic gluing framework or desired gluing certificate.

## Strong original M/h/p consumer

`exists_original_selected_surgery_union_homeomorph` takes only the original topological charted T2 four-manifold M, its homotopy equivalence h with Sphere4, and p in M. It reconstructs R0, obtains the true boundary-separated Rsep, exposes Rsep as an output, and explicitly sets R=`refinedOriginalRealization Rsep`. The original stage frames/collars and smooth buffer transports are retained.

At every actual index-two stage and valid positive clearance radius, the true lower/upper `RegularAt` statements, actual field F, complete flow Phi, union Homeomorph H, four branch evaluations and both forward/inverse physical-end equivalences are outputs. The field supplier and selected endpoint regularity theorem consume `Rsep.data` and `Rsep.inputs.family n`; the gluing consumes `R.data` and `R.inputs.family n`, which are exactly its one selected refinement. No opaque realization is identified with a convenient representation, and there is no second refinement, desired seam equality, endpoint regularity premise, regular band through q, arbitrary pullback atlas or shifted endpoint height.

## Validation and provenance

The pinned executable reports official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release. All four final mathematical logs are empty. The all-owned audit checks 117 declarations, including all generated/internal declarations: 44 in SurgeryOpenRegions, 47 in SurgeryUnionHomeomorph, 25 in JointSurgeryUnionHomeomorph and 1 in OriginalSelectedSurgeryUnion. Every transitive axiom is in `{propext, Classical.choice, Quot.sound}`. Owned axioms, unsafe/partial declarations and implementedBy are rejected. Both headline declarations use precisely the standard three axioms.

The final validation command is

```text
python3 compile.py SurgeryOpenRegions SurgeryUnionHomeomorph JointSurgeryUnionHomeomorph OriginalSelectedSurgeryUnion Audit
```

Every final receipt records the actual executable argv, cwd, UTC completion time, source hashes before/after, current environment hash, elapsed time, exit code, log path and log hash. `READY_FOR_COMMIT.json` binds those receipts, logs, all final sources and build tools. Earlier failed/interrupted receipts are retained and are not evidence for acceptance. The slow failed attempt used a section-variable local notation; removing it gave the explicit original-J statements and ordinary short successful checks. No such notation or profiler/diagnostic code remains in final source.

The initially precreated scope contained only task/build setup, with no mathematical WIP to overwrite. Existing official object banks were inherited. The own environment additionally includes collar20's already-built direct boundary-track dependency; no unchanged library was rebuilt. Root-recorded dependencies are collar20 `79e72852e1e498dbe5d5ef25e8a98a1ff13ea335`, selected canonical producer `e2225da72c370f4e23dc57af8d4fa1f51a583d47`, canonical smooth complement `eef31876c8204c39204d396caccd78f85bd39253`, actual inverse `5c25a7650665dcf9d8843dd4e5e979a74ca405d4`, and SAME-chart local complement `90dd70f66a796989c05ac6e8ce291b9befe79d04`.

Only this exclusive scope was written. No Git/index, old source, synced source, reference library, global environment, other worker or UI/session mutation was performed.

## Remaining mathematical boundary

The genuine open-union gluing is proved. Identification of its whole source with the literal level minus the original closed attaching-tube image at rho/2, and of its target with the literal outgoing level minus the corresponding closed belt-tube image, remains OPEN. The explicit outgoing coordinate threshold is already proved to be `(rho/2)^2+h/2`; its realization as the exact original closed belt-tube image still needs proof. No equality of two differently truncated tube images is assumed.

Canonical smoothness of the entire glued union, full handle attachment, corner rounding, cancellation, Whitney/Casson/DET, a global proper product and the original Poincare theorem are not claimed.
