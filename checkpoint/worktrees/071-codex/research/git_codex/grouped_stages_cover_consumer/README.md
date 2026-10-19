# Grouped actual stages: closed-prefix coverage and smoothing consumer

Task `CX-GROUPED-STAGES-COVER-CONSUMER`.
Import `GroupedStagesSmoothingConsumer`; namespace
`LashofGroupedStagesCoverConsumer`.

The main terminal is
`exists_actual_puncture_smoothing_of_grouped_stage_ledger h p φ K s hcore hD hOld k b hplace hledger`.
It connects the actual stage builder's open-hole coverage to the exact original
closed-hole family used by the existing original puncture smoothing endgame.

## Exact missing interface

The cross-layer ledger input is literally

```
(⋃ i : (s (n+1)).Index,
  (s (n+1)).charts i '' closedBall 0 ((s (n+1)).radii i)) =
  ⋃ m : Fin (n+1), ⋃ j : Fin (k m.val), (b.holes m.val j).closedHoles
```

This is an equality of the same original holes. The only local abbreviation
`stateClosed` expands to that displayed left side and is definitionally
interchangeable with DS061's equivalent ledger abbreviation. DS061 is not
imported, rebuilt or assumed to have completed any proof.

The grouped batches b also require their explicit `Placement K`. The consumer
does not hide either missing geometric input in an equivalence, regularity,
or smoothing premise. The supplied actual s must retain its proved CoreCoverage,
carrier monotonicity and adjacent WholeOldRepresentativeAgreement.

## Open-to-closed coverage and index alignment

Every original open hole is contained in its original closed hole, by
`ball_subset_closedBall` followed by image and indexed-union monotonicity. Thus
removing closed holes can only shrink the set that must be covered.

After all batches of layer n, the actual ledger is state s(n+1). That state's
CoreCoverage covers K(n+2) outside its open holes. The endgame asks only for
K(n+1); the actual compact-exhaustion successor inclusion places it in K(n+2).
`shifted_grouped_closed_cover` performs this step with no arithmetic shift left
implicit.

DS060 `grouped_family_checkpoint` supplies the actual normalized chart source
inclusions, doubled separation, local finiteness, finite Prefix and exact
Prefix-union equality. The smoothing consumer uses

```
D n = (s (n+1)).D
f n = (s (n+1)).f
H n = (s (n+1)).H
J n = b.Prefix n
```

All are the original stages and original parameter interval. No global regular
map is supplied as an input. The result is a smooth atlas on the original
puncture topology, conditional on the displayed actual ledger and placement.

## Validation and boundary

Official Lean 4.35.0: both mathematical modules and Audit compile exit 0,
zero warnings. All five public declarations depend only on propext,
Classical.choice, Quot.sound. See verification.json and its three final receipts.
No unchanged producer was rebuilt or independently re-audited.

```sh
python3 research/git_codex/grouped_stages_cover_consumer/compile.py GroupedStageClosedCover GroupedStagesSmoothingConsumer Audit
```

Dependencies: actual stage sequence `5006f4bf`; original puncture construction
`71f39444`; DeepSeek DS060 `3177b092`; existing actual puncture endgame `70f62a9d`.
DeepSeek's grouped-family proof is consumed unchanged. This module does not
construct grouped batches from finite histories, prove their placement or ledger,
redo Nat recursion, or claim unconditional smoothing or Freedman's theorem.
It is author kernel/axiom evidence; assembled semantic review remains separate.
