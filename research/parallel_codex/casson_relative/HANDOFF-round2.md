# Round two: actual full-torus geometry prerequisite

**The setwise filled-parent solid-torus pair remains unproved.** No ambient
unknotting homeomorphism, invariant obstruction to that pair, or zero-framing
diagnosis is claimed. The corrected pointwise marking extension is also
unproved. This round does not extend round one's negative coordinate result.

## Exact remaining consumer

For each `sign : Fin 1 → Bool`, on the SAME
`FiniteSingleCancellation.Filled sign` already mapped to B⁴, construct a
homeomorphism to

```text
closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 1) ×
closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius
```

which sends the **entire range** of

```text
a ↦ CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteCorrectedOuterMark.correctedMark sign a)
```

onto the entire standard outer solid torus. This is an unproved setwise target,
not a new assumed certificate or a claimed theorem. Only after this should the
specific corrected parametrization's extension be decided. Freedman printed
p.394 footnote 8 was rechecked: its zero-framing test is B⁴ with an unknotted
attaching solid torus as a **pair**, not arbitrary pointwise marking.

## Checked positive prerequisite

The final consumer is
`Round2ActualRoofTori.actual_filled_torus_coordinate_completion`.
It establishes actual geometric information needed by a boundary construction:

- `Round2ActualOuterLift.filled_full_outer_preimage` identifies the full
  preimage of the corrected solid torus under the actual cut-to-filled map
  with **exactly** the two original complete `cutOuterHalf` bands.
- `filled_outer_rim_preimage` does the same for the entire normal-disk boundary
  circle. It explicitly uses preservation of the normal norm by the correction
  twist, with no discarded edge points.
- `sphereOuterHalf` places each complete band in the existing cut ball's actual
  S³; `sphereOuterHalf_gluing` proves their full-parameter folding equation.
- `range_roofBand` proves that each original complete band **together with its
  entire corresponding co-core foot** is the complete time-one roof of the
  existing half-outside collar.
- `whole_roof_torus_coordinates` computes each of these unions in the same
  cut crossing, on every parameter, as

  ```text
  (4 • z, w),           or signedSwap negative (4 • z, w),
  ‖z‖ = 1/4,           ‖w‖ ≤ 1/8.
  ```

  These are the two literal coordinate solid tori of the existing cross-ball
  boundary. No abstract Hopf-link recognition theorem is assumed.
- `actual_filled_torus_coordinate_completion` actually calls both the full
  filled-torus lift and the coordinate-union theorem. Thus it binds the
  calculation back to the actual filled quotient, instead of describing a
  separate torus model.

**The addition of the two complete feet in the final statement matters.** The
theorem does not identify the original filled attaching torus itself with a
standard torus. It supplies its exact two-band placement inside the two
coordinate solid tori before the actual generator surgery.

## Attempt and genuinely missing construction

The attempted positive route was to normalize the full cut boundary while
retaining the actual paired feet and generator tube. The new calculation
identifies the full original bands and feet and closes the missing range and
rim bookkeeping. It does not construct the needed boundary homeomorphism on
the complement of the dumbbell.

The next geometric step is to carry out the **actual framed band surgery**
between these two coordinate tori using the existing entire generator tube,
and identify the resulting single retained solid torus with an unknotted
one. Its full tube framing and the images of the two complete bands must be
controlled together. Recognizing the two completed coordinate tori, or their
core-circle linking, is insufficient. A subsequent Alexander extension is
available only after an actual full boundary-pair homeomorphism is proved.
No such boundary map or suitable global spanning surface has been constructed.

Do not require that an unknown pair homeomorphism preserve the present
co-core or current cancellation coordinates: that additional relative
condition has not been justified. No correction of the tube or twist integer
is proposed without an invariant calculation. No comparison with the older
chosen-tube `CandidateTargets.FilledParent` has been established.

## Reproduction and evidence

From this worker directory, sequential commands are:

```sh
python3 compile-round2.py Round2ActualOuterLift.lean
python3 compile-round2.py Round2ActualRoofTori.lean
python3 compile-round2.py AxiomAudit-round2.lean
```

The wrapper uses the absolute official Lean 4.35 executable and the pinned
Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, with
`environment-round2.json`. New objects are confined to `objects-round2`.
Both entire new sources compiled with exit code zero and empty diagnostics;
every public declaration was queried and has only `propext`,
`Classical.choice`, and `Quot.sound`.

`evidence-round2/verification.json` records exact final commands, diagnostics,
source hashes, and axiom queries. `evidence-round2/cache-reuse.json` and
`imported-caches.tsv` list exact reused cache paths; the old research caches
are the round-one list plus `OuterCutBands.olean`. Package, canonical, and
frozen research dependencies were reused, not recursively rebuilt. No old
object was overwritten. Round one's source, audit, objects, and static
evidence are unchanged; `round1-static-integrity.json` records the check.
Active coordinator event/stderr/stdout logs were excluded from that static
integrity assertion because they can be appended externally during this run.

Failed elaboration attempts are retained as timestamped logs/command records
under `evidence-round2`; the later wrapper also saves source snapshots. The
early failures were field-reference syntax, a missing continuous-map type
annotation, one hidden composition requiring `change`, and a nonexistent
frontier lemma name. They were repaired; no failed proof is advertised as a
geometric obstruction. No agents, global changes, or submission were made.

This run ends at this checked positive prerequisite for coordinator review;
the arbitrary geometric Casson theorem and four-dimensional Poincare are not
proved by it.
