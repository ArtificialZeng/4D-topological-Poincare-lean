# Theorems with an empty input on the critical path

The ledger's unit here is an actual producer on the selected branch. A compiled
reduction can remain in the dependency graph when its inputs are impossible.
It contributes zero closure credit on those indices. Source locators below use
the module and line in [INPUTS.md](INPUTS.md) and the [binder index](BINDER_INDEX.md).

## Accepted and checked Row 3/4 declarations

| Declaration | Source | Empty input and scope |
|---|---|---|
| `Row4Design.B4X.geometricDualNegligibleTarget_holds` | `codex/.../lead_row4_b4b_r16_cx/native/source/B4XNative.lean:97` | `E : Row3Geometry Q` with `LowNonterminal Q 2`. The proof eliminates E. Accepted as vacuous at gate `92582e78f5`. |
| `Row4Design.lemma31_of_parts` | `R4DAssembly.lean:230` | Its conclusion `lemma31Target` iterates over empty E on every low-nonterminal Q. Neither a moved core nor negligibility is produced on a real instance. |
| `Row4Design.theorem41Strong_of`, `theorem41Target_of` | `R4DAssembly.lean:256,269` | `hA9 : a9Target` would supply empty E for the inhabited canonical pinned tower. |
| `Row4Design.row4_of_leaves` | `R4DAssembly.lean:380` | `hA9` and the original `hB7a : subTowerTarget` are each refuted. B4 and B5 additionally quantify over empty E. |
| `Row4Revision2.row4_of_leaves` | `codex-2/.../lead_row4_refreeze_r16_cx/source/R4XAssembly.lean:51` | `hA9` remains refuted in the successful B7 refreeze. The sibling accepted revision retains the same A9 guard. |
| `Row4Design.Row3WhitneyDual.toOutput` | `R4DAssembly.lean:105` | Actual E and Whitney-dual input are empty on positive Q. The conversion is valid in its stated generality. |
| `r2_torus_forced` | `R3v2GeometryTopology.lean:22` | E paired with a selected depth-one port. On the actual low/nonterminal route, E is empty. |
| `row3Compression_torus_eq`, `row3Compression_torus_nativeRead`, `row3Compression_side_regular` | `GPLCompressionReads.lean:114,123,138` | E with the original torus port `a : PortIndex Q 1`. |
| `row3Compression_rim_overlap`, `row3Compression_chart_conflict` | `GPLCompressionSmoothTrace.lean:146,173` | E with the original torus port. The signed-model/rim statements independent of E remain valid producers for their own data. |
| `compressionCoreWindows_holds` and `timeOneCompressionWindow_holds` | `GPLRow4CompressionWindows.lean` | Supplied E/port-dependent chart operands. The generic compact-window and global transversality proofs with independent geometric inputs keep their own credit. |
| `Row4Design.theorem42Strong_of`, `theorem42Target_of`, `theorem44Strong_of`, `theorem44Target_of` | `R4DAssembly.lean:275,287,361,373` | Original universal `hsub : subTowerTarget` is impossible at the actual pinned unary counter-instance. Revised versions use a distinct, inhabited B7a premise. |

The new audit's `vacuous_moves`, `vacuous_neighbourhood`, `vacuous_lemma31`
and `vacuous_terminalReduction` are diagnostic theorems. A9 and the Row 3
geometric/algebraic-dual suppliers are **refuted producer contracts**.
Theorem 4.1 itself remains open. Its existing reductions through A9 lose
producer credit, so downstream proofs whose assumption is `theorem41Strong`
remain conditional on that precise open predicate.

## Graft and B2 indexing

- `Graft` is empty at the old boundary-meeting seam under `C : SeamCollar B s` and `s.d = 0` in
  `not_nonempty_graft_of_root_seam` (`B7BExactGraftBoundary.lean:104`).
  `graftPi1Target` and `addendumSevenTarget` can be true on such an index
  because their W binder is empty. The original `graftTarget` has an
  existential W conclusion. It is blocked as a producer at a seam carrying
  the obstruction and the remaining input data.
- `b2_of_leaves` and `consumer_of_leaves` (`B2SReduce.lean:22,37`) have an
  empty `B2S1 D` guard at the known singleton frontier-critical counterexample.
  On a protected-crossing instance, their `B2S7 D` guard is false.
  `B2S3 D`, `B2S6 D` and `B2S8Eliminate D` also take that guard.
  No inference has been made that all actual boundary data are obstructed.
- `b2R2_of_leaves` takes an admissibility-guarded `B2S2 D` and has no instance on the
  admissible ordering counterexample. `b2s7R2_holds` has explicit clearance
  inputs and is a different theorem. The compiled B2S4 and B2S5 producers and
  the dual-collar reversal retain their genuine closure credit.
- `row3NormalTube_isEmpty` is an obstruction, where applicable.
  Any theorem taking the everywhere two-sided `CompressionNormalTube` over an
  actual port has no witness for that hypothesis. Record the one-sided
  rounding theorem independently of that tube.

## Register consequences

| Register row | Revised credit |
|---|---|
| `R08.3.GEOMETRY`, `R08.3.DUAL` | Refuted frozen producers on positive/pinned Q. Zero closure credit. |
| `R08.3.COMPRESSION`, `R08.3.NATIVE_PROBLEM` | Input-dependent E lemmas contribute zero toward an actual compression bridge. Preserve independent homotopies and original chart reads. |
| `R08.3.TERMINAL` | The named frozen implication is vacuous from the impossible `torusTransverseOnceTarget` antecedent. Zero extension credit. |
| `R08.4.MOVES`, `R08.4.NEGL`, `R08.4.NBHD` | Vacuous at the input gate for every positive constructor instance. Zero credit for each frozen leaf. |
| `R08.4.SUB`, `R08.4.GRAFT`, `R08.4.GRAFTPI1`, `R08.4.SEVEN` | Old sub-tower universal refuted. Old graft scope obstructed. No credit for vacuous case splits on the forbidden seam. Keep independently proved topological B7a revision. |
| `R08.4.ALL`, `R08.T51`, `R16.H4.T1` | Remove actual-producer credit from the Row 4 assembly and any inherited credit toward the finite or placement milestones. The scoped implications are still valid. |
| `R15.H2.B2`, `R15.H2.B2.S1–S3`, `R15.H2.B2.S6–S8` | No new credit for proving implications on the obstructed data. R2 S7 clearance version and S8 reverse must be scored at their exact types. |
| Ledger 8 “book” estimate | Recompute with the affected leaves at zero. The accepted transfer of `Row3Output`, low-spine π₁, local signed chart/rounding work and global abstract GPL remain independent facts. |

## Later R16 gates

- `h2Target_of_leaves` and its R1 per-output assembly in `H2FFrame.lean` or
  `H2FExport.lean` have no old `H2LeavesAt O` input at a supplied
  `AnchoredOutput`. `not_old_h2LeavesAt` (`H2FRefutations.lean:92`,
  accepted gate `6d3428df50`) proves this from the positive neat window and
  the literal slab-inclusion field. The old `B3bTarget` also fails at states
  with an index-2 or index-3 critical point by `not_old_b3b_of_critical`
  (`H2FRefutations.lean:168`). Remove closure credit from old
  `R15.H2.B1`/the corresponding literal A2 and `R15.H2.B3B` producer edges.
  Keep the verified independent inputs and the refrozen `h2Target_of_leaves_R2`
  edge, whose geometric witnesses are still open.
- `A9XAssembly.lean:14,24`: `whitneyBridge_iff_compressionBridge` and
  `a9Target_of_compressionBridge` retain the old geometric dependency.
  The former analyzes supplied E on its stated scopes, with no positive
  input. The latter's actual compatibility supplier would yield the same
  empty `Row3Geometry Q` on the inhabited positive tower. Gate
  `83f65ab63f` counts the cap-fold result on its own chart inputs, not
  the unavailable A9 assembly.

- Accepted H1 reductions can use the verified interior and half sites. The
  mixed `HandleSiteR2` case is empty (`mixed_handleSiteR2_impossible`,
  `I3CMixedObstruction.lean:67)). The frontier hypothesis is empty on an
  arbitrary realization with a strictly above-four top. The actual selected
  anchored realization supplies its own frontier guard, so no credit is
  removed from that producer.

## New collar obstruction

`Poincare4D.VAX.torus_has_no_chart_at_rim` gives the same rim defect for every
literal port and every stage of a positive tree. `VAXCollars` proves the
following exact losses.

| Accepted declaration | Source | Empty input |
|---|---|---|
| `cleanCollarTarget_of_strong` | `R4DAssembly.lean:218` | `cleanCollarStrong` is refuted by `not_cleanCollarStrong`. |
| `cleanCollarTarget_of`, `cleanCollarStrong_of` | `R4DAssembly.lean:294,301` | The pair of frozen premises, shadow supplier plus collar-correction supplier, would give an impossible corrected collar on the actual pinned unary host. Either premise alone is open. |
| `collarChain_zero`, `collarChainTarget_of` | `R4DAssembly.lean:309,332` | `cleanCollarStrong` and the first `ImmersedCleanCollar` are empty. |
| `theorem43Strong_of`, `theorem43Target_of` | `R4DAssembly.lean:342,355` | `collarChainTarget` is refuted. Any proof under this guard is vacuous. |

At every positive host, `ImmersedCleanCollar`, `PortCollar` (with an
original port) and `CollarChain` are empty. `vacuous_collarChainStep` and
`vacuous_triangularStage` demonstrate the two vacant frozen producer
arrows. The existing register rows `R08.4.COLLAR`, `R08.4.CHAIN` and
`R08.4.TRIANGULAR` get no actual closure credit. `R08.4.FIVE` loses its
current route to a candidate V. `R08.4.SHADOW` can still be pursued with
its standalone topological premises. Theorem 4.3 remains open.

## Terminal classification

`Poincare4D.VAX.row3Geometry_nonempty_iff` shows that any inhabitant of the
frozen structure has no depth-one port and has a resident of the complement.
In that case all fields of the compressed dual family are indexed by the
empty port type. `vacuous_torusCompressionBridge` proves the original
`R2.torusCompressionBridgeTarget` globally, and supplies zero geometric
dual credit on `R08.3.COMPRESSION`. Each listed original compression theorem
taking both E and an actual depth-one port has an empty domain even without
a separate low-nonterminal guard.
