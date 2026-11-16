# Continuation 6 DAG -- global existence is still OPEN

Claude leads. Previous accepted modules and both freezes are unchanged.

```
accepted local disk/cutoff/Sard/stability results
  |
  +-- GPLPaste [COMPILED]
  |    arbitrary ambient chart extension with compact common support
  |    joint continuity AND joint smoothness in every chart, both directions
  |    identity/stationarity, regular-locus and chart-smallness transport
  |    compact chart-inverse modulus for ambient-metric smallness
  |
  +-- GPLTransport [COMPILED]
  |    slice smoothness + genuine coordinate local inverse
  |    -> DERIVED native ImmersedSurface with exactly the same source charts
  |
  +-- GPLCarrier [COMPILED]
  |    Geometry -> ambient T2
  |    ambient family -> joint native lift and joint inverse
  |    -> native identity/stationarity from original embedding
  |
  +-- GPLUpdate [COMPILED suppliers]
  |    smooth extension near compact sets
  |    tube lemma -> uniform parameter control
  |    -> actual uniform C1 slice control near {0} x K
  |    (smoothness only near the compact fibre suffices)
  |
  +-- accepted finite incidence enumeration [GPLIncidence local restatement]
  |
  +-- actual Problem-piece refinement and local improvement [OPEN]
       simultaneous obstacle branches, admissible support, prepared set,
       updated coordinate extensions and old-pair stability budgets
       -> GPLInduct finite-cover construction [OPEN]
       -> compact native isolated incidences + enumeration [not assembled]
       -> globalDiskTransversalityTarget_holds [NOT PROVED]
```

## What is now discharged

G1 has actual pasted families, not an assumed global producer. G2 has an actual
native immersion constructor: regularity, smoothness and rank are derived.
G3 has the global-extension and uniform local-C1 analytic ingredients, not yet
a theorem updating every field of the frozen Window/Piece data after a move.
G4 remains open. No conditional one-step producer is used to claim the goal.

The original chart goals remain closed and the global specification remains
frozen/nonvacuous. No native row-4 leaf or original theorem is closed.

## Consumers

| Row-4 leaf | New supplier available | Remaining original work |
|---|---|---|
| A9.4 / Row3WhitneyDual.intersections | arbitrary ambient chart pasting and SAME-source native immersion transport; enumeration available | actual compact surgery-sphere/core chart data, local-improvement/cover induction, finite native incidence proof, paired cap signs and group labels |
| B4a lemma31MovesTarget | jointly continuous track in SAME X; properness can be preserved by native homeomorphisms; source charts retained | immersed Whitney filling with boundary-normal/framing data, regular-interior/collar formulation where boundary arcs coincide, actual moves and diagonal duals |
| B8c collarCorrectionTarget | supported native chart families and native immersion transport while fixing the given protected region | choose actual annular/end-collar supports and chart pieces, complete finite induction, preserve geometric dual conditions |

## Smallness and stability

The frozen ChartSmall is EXISTENTIAL in the finite atlas, not a bound in every
chart. PastedFamily.chart_small uses the chart of the move; PastedFamily.symm
provides the inverse case. Chart inverse uniform continuity controls the
ambient metric on the fixed compact support. This does not yet prove chart
smallness after several moves in different charts. That requires a uniform
finite-atlas/compact-support constant, then summable ambient displacement.
A precise 40-70-line helper for it is stated in REPORT.md.

Artificial refinement disks also need care: diskTransversalityTarget has a
boundary-image-in-F premise that an arbitrary patch does not automatically
satisfy. Use the accepted underlying cutoff-transversality helper on arbitrary
parameter subsets, or prove boundary preparation first; do not strengthen the
global target with a new assumed preparation certificate.

Do not protect all earlier ambient IMAGE pieces solely because one branch is
already transverse: another branch at the same image may be tangent. Preserve
previous parameter-pair sets by the proved C1 bounds while allowing movement.

## Boundedness

All new source modules are <=300 lines; exact counts and hashes are in
VERIFICATION5.json. GPLPaste imports the existing compatible generic C0 support
extension; its base gluing uses ContinuousOn.union_of_isOpen. Our joint proof
uses continuous_iff_continuousAt and ContinuousAt.congr_of_eventuallyEq.
No incompatible CutoffIsotopy module is imported. GPLTransport's local rank
helper from the previous report is now proved, not a future task.

Previous DAG retained as PROOF_DAG.continuation5.md. No new dispatch made.
