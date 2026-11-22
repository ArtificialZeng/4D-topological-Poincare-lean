# LEAD-R16-H1-FRONTIER-CLOSE handoff

## T1 — realization index

[LANE_STATUS.md](LANE_STATUS.md) records the exact accepted producer and H1
consumer types and the fixed-realization bindings for H1, H2 and H6. The
accepted producer proves `stagesMeetFrontier` for its chosen anchored witness.
The dependent interfaces enforce that H1, H2 and H6 share one realization.
Anchoring is a choice at the entry to that chain. The frozen `H1Target R`
takes a realization as its argument and asks for `Nonempty (H1Output R)`.

[H1FCMain.lean](source/H1FCMain.lean) certifies the distinction at a fixed
index. `not_stagesMeetFrontier_of_topStrictlyAboveFour` gives a conditional
failure of the actual frontier property at stage 0, tail 1.
`anchored_ne_of_not_stagesMeetFrontier` proves that a realization missing the
frontier property differs from its anchored re-choice.
`exists_anchored_h1Target_of_i3_i4_i5` packages one witness at the puncture
with both frontier evidence and the H1 implication indexed by that witness.

## T2–T3 — compiled assembly

The namespace is `Poincare4D.H1.Handle.H1FC`. The main module
`H1FCMain` compiled with official exit 0 in
[H1FCMain-001.json](build/H1FCMain-001.json).

With `R := anchoredOriginalRealization seed`, the conclusions are

```lean
-- h1Improve_of_i3_i4_i5
i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
  ∀ k, k < 5 → improveTarget R k

-- h1Target_of_i3_i4_i5
i3GeometryW R → i4GeometryWR21 R → i5GeometryW R → H1Target R
```

The proof uses the accepted frontier consumer, the lead-accepted
`H1I2.R16.i2GeometryW_holds` from `I2CClosure`, and
`neatLevelTarget_holds` for the assembly of the frozen H1 target. The three
geometry hypotheses shown above are open in this lane. The fixed-index
variant `h1Target_of_i3_i4_i5_of_stagesMeetFrontier` accepts an arbitrary
supplied realization and names the additional premise `stagesMeetFrontier R`.

## Lead decision

Choose the anchor before binding the H1–H6 dependent inputs. If the
integration entry continues to take an arbitrary `R`, select its anchored
replacement inside that entry before starting the chain, or provide frontier
evidence at the fixed `R`. The current outer product callback concludes a
statement indexed by `U` and can choose an anchored realization internally.
Frozen statements were used at their existing indices.

## Official audit

[H1FCAudit.lean](source/H1FCAudit.lean) compiled with official exit 0 in
[H1FCAudit-001.json](build/H1FCAudit-001.json). It checks the frozen H1
definition, 8 exact theorem types and their module origins. The transitive
closure covers 95,252 declarations and uses exactly `propext`,
`Classical.choice` and `Quot.sound`. Both official receipts match their
source snapshots, object files, logs and environment.
