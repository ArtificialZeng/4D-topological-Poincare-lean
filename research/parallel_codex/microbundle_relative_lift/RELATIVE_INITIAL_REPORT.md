# Actual time-zero-fixed neighbourhood-relative normalized transport

**Author FINAL PASS**, official Lean4.35.0. The new `RelativeInitialTransport.lean` body is frozen at SHA256 `28a1880eb7b132c21bf7ec68ef1cad8ea532bfda04f060ff2737c68d8541cd15`. Earlier frozen sources are unchanged.

## Exact terminal

`PunctureSmoothing.Microbundle.exists_relative_fixedZero_transport` takes the same genuine data as the accepted endpoint1 relative producer: η over A×I, Hausdorff paracompact A, finite-dimensional real normed model E, closed C⊂open V, a reference microbundle ξ over V and a given equivalence e from ξ's constant family to η|V×I. It produces an actual representative R of the original η covering `(a,t)↦(a,0)`.

Every source point at time0 is fixed as an actual point. An actual open U with C⊂U⊂V is produced such that, for every z∈R.source with base a∈U, simultaneously:

```text
p := localFamilyPoint η V z
p ∈ e.chart.target
constantFamilyAtTime ξ 0 (e.chart.symm p) ∈ e.chart.source
R.toFun z = (e.chart (constantFamilyAtTime ξ 0 (e.chart.symm p))).physicalTotalPoint.
```

These are the two real partial-chart domains and the exact all-time physical formula e0 et-inverse. There is no initial germ equivalence, desired relative lift, support-separation field or neighbourhood as an input. The prescribed family e itself is legitimate relative data; it is not being identified with the normalized output.

## Literal reversal construction

`constantFamilyAtTime` is a genuine continuous map on the literal pullback total space, retaining its physical reference point while setting time. The proof constructs the actual homeomorphism from the η time-flip pullback to η's original total space. It also constructs actual constant-reference time reversal and the restriction-reassociation homeomorphism. All these maps have checked inverse/continuity equations on the original subtype topologies.

Their partial-chart composition gives a genuine reversed local GermEquiv. Applying the accepted endpoint1 relative producer to that actual family gives Rrev; conjugating by the full pullback homeomorphism produces R on the original η. Its source is the actual preimage of Rrev.source, so it is open and contains the whole section. The correct base map, section equation, fibre injectivity and initial-face identity are proved.

On U the reversed restriction point is read back through the exact homeomorphism to the original p. Actual reversed-chart target membership yields p∈e.target. Time1 in the reversed reference is exactly time0 in the original reference, so its forward-domain condition yields the displayed membership in e.source. The same readout proves the full original physical formula; no equality of germs replaces either domain check.

## Fresh evidence

`relative-initial-evidence/verification.json`: PASS, session64958 DONE0. The empty-tree fresh build covers all4 sources in `RELATIVE_INITIAL_SOURCE_FREEZE.json`: ConstantFamilyRaise, SupportedConstantFamilyRaise, RelativeConstantFamilyTransport, RelativeInitialTransport. Each complete source produces zero diagnostics and warnings. Native module census audits all61 compiled constants including private/generated, with public12 split6+3+1+2. All transitive axioms are in `{Classical.choice, propext, Quot.sound}`.

There are5074 actual recursive source headers including implicit Init and51767 tracked SHA256 entries, unchanged before and after. Actual loader objects and their available sidecars, original sources/configs, commands and compiler version are recorded in the evidence directory. Own development objects are excluded; all4 new objects are rebuilt. Accepted canonical/native prerequisites are reused read only. This is author integration evidence, not independent review and not a whole-library rebuild.

## Remaining literal-family consumer

A normalized R is not the unnormalized given family et. The next consumer must use controlled6.4 inverse and the precise initial compatibility with a given global initial map F0. Fibre injectivity of that same F0 will then identify the normalized reference physical point with the original input, yielding the actual et formula and its source membership. That proof is not assumed or counted here. Full parameter-horn lifting, Lees Theorem A, immersion Theorem B and open smoothing remain unclaimed.
