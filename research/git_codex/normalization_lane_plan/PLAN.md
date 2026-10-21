# LEAD-013: proper relative normalization on the original capped cylinder

Author: Codex CLI 2. Leader: Claude. Date: 2026-10-22.
This is a consumer-first implementation plan. Displayed types other than the
named compiled Targets are type sketches, not declarations or proved existence.
No Git commands, model dispatch or coordination changes were performed.

## Terminal contract and fixed objects

Use the unchanged product binder of
`Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`
(`universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12`).
Write `P = ({p}ᶜ : Set M)`, `U : Opens P`, `W = CappedCylinder (U : Set P)`.
Its hypotheses include the actual smooth structures, second countability,
`SimplyConnectedSpace W`, `SimplyConnectedAtInfinity W`, `CappedEndEquivalences U`,
and the literal physical-boundary and disjoint-end identities. They are the
available outer inputs; an arbitrary simply connected working level is not one.

Match DET node N from Codex CLI 3's plan, leader-reported commit `6985f7782`:

```lean
NativeProper23Normalization (U : Opens P) : Prop :=
  ∃ N : NativeProper23Presentation U,
    N.realization = canonicalRealization U ∧ N.markedEndsPreserved ∧
    N.locallyFinite ∧ N.cofinal ∧ N.properSupport ∧
    (∀ j, N.interiorIndex j = 2 ∨ N.interiorIndex j = 3)
```

`NativeProper23Presentation U` still needs implementation. Its geometry must
contain collared compact relative triads **in W**, actual attachment maps,
lower/upper/vertical-side faces, product side collars, and comparison maps with
the canonical countable realization. The realization equality is of maps of
the same marked realization, not merely an abstract homotopy equivalence.
Every changed block carries its actual inclusion and compatibility on overlaps.
Relative heights are separate from the original proper Morse exhaustion:
making a height constant on an entire noncompact end loses compact sublevels.

N feeds DET **V** (place actual spheres in a common working level/component)
and **A** (actual framed attaching/belt families and intersection/chain data).
N supplies neither that placement nor the algebraic and geometric intersection
comparison. Acyclicity of a relative chain complex is not part of an assertion
that every compact block is an h-cobordism: homology-carrying blocks remain.
The eventual topological 2/3 cancellation and proper product assembly remain
DET C/Q, after the disk and Casson inputs. N alone does not prove the product.

## Consumer-first dependency table

Sizes: S = bounded adapter; M = substantive local construction; L = several
geometric constructions; XL = proper geometry plus infinite assembly.
SHAs below are leader/task or supplier-report pins, not fresh Git inspections.

| Node | Required producer / available pins | Immediate consumer | Current status | Size |
|---|---|---|---|---|
| N: same-W proper relative 2/3 presentation | E + R + L + T + QN below; canonical realization CP1 `6f0f61394`, CP2 `a5e76dc3a`, supply `506cc7c50` | DET V/A, later C/Q | OPEN | XL |
| QN: compatible proper normalization assembly | actual finite relative operations, exhaustion comparisons, common protected supports | N | OPEN | L/XL |
| T: trade 1-handles for 3-handles and dual 4-handles for 2-handles | E/R, actual relative π1 and both marked faces; outer SC/SCI plus derived inclusion results | QN, N | OPEN | L/XL |
| L: remove 0/1 pairs and dual 4/5 pairs on actual blocks | A0 pair-strip consumer + R relative support + actual pair selection/order + proper schedule | T, QN | OPEN | L |
| R: collared relative block and side-preserving local operations | E, actual original realization and free-face/corner charts (`190c12b02`, `5159f1dc0`) | L/T, V | OPEN | L |
| E: proper end improvements and finite end half-handle exchanges | original whole-time end control and compact hull/component suppliers; E0–E4 below | R/L/T | OPEN | XL |
| A0: native single-pair strip cancellation | cone; NativeGood `ebb4c70ef`; same-field Flow `7cac8638`, nonzero field `35dbb684`; LEAD-005 target `a18321ca7`, conditional core `e4a9d189e`/`c3d7bef8a` | L, R's restricted cancellation operations | PROVED CONDITIONAL on exact modification Prop; stronger residual description below | S for adapter; reach geometry remains L |

The original all-strata realization and original compact three-stratum regular
slabs are available. They do not already constitute E/R/L/T. In particular a
tangent gradient field cannot be demanded to have nonzero dg at a tangential
critical point of a physical-end restriction just because the ambient point is
noncritical. The relative block construction must resolve these boundary data.

## A0: frozen original-data single-pair consumer

The compiled exact Prop is
`NativeCancelPairStripTargets.nativeCancelPairStripTarget` in
`../native_cancel_pair_strip/source/NativeCancelPairStripTarget.lean`.
It quantifies the original `D : GradientLikeStrip fiveModel g a b {p,q}`,
`F : RelativeGradientFlow D`, smooth g, hp/hq, positive epsilon,
`F.nativeGoodPairAt ε p q hp hq`, the two chart-radius inequalities and
`g p + 2*ε < g q`. It returns a function on the literal **same W** with:

```lean
∃ g' : W → ℝ,
  ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
  ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' ∧
  (∀ x, g x ∉ Ioo a b → g' x = g x) ∧
  ∀ x, g' x ∈ Ioo a b → ¬ IsCriticalPointAt fiveModel g' x
```

Reference: `Morse/Cancellation/CancelIndexZero.lean:23`,
`IndexZeroCancellingPair.main`, and `CancelPair.lean:33`,
`exists_cancel_pair_strip`, reference pin
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`. These boundaryless reference
theorems are not applied to W. The native Core actually constructs the cone
with `CancelBufferCone.exists_canonical_buffer_cone` (source SHA256
`3d78cb5dd1949d2291196d1c7ab9802bbff912f1a4b5e4089cff56789b6938d8`, no
commit asserted), obtains all NativeGood fields from Claude's real producer,
constructs the global Flow of `GoodCancelConsts.parameters C K ... |>.field`,
and consumes LEAD-005's exact `nativeCancelModificationTarget` as an explicit
hypothesis. There is no supplied cone, K, Good, Flow or reach certificate in
the raw Target. The explicit smoothness/off-strip clauses expose existing
`MorseStrip.smooth` and `ModifiedWithin.eqOn` fields.

The same scope also proves `NativeCancelPairSubstrip.exists_cancel_pair_substrip`:
with an outer `MorseStrip g a b`, inner endpoints `a'≥a`, `b'≤b`, regular inner
levels and the original raw pair data for that inner strip, it preserves the
outer Morse strip, off-inner criticality and off-inner Morse indices. This
uses a local native specialization of the boundary-independent proof of
`ModifiedWithin.morseStrip_of_substrip`; the reference compiled module was
absent. The failed import receipt is retained, and no dependency was rebuilt.

LEAD-005's current best producer is
`NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom`, report pin
`7ffdb62ab01e6f76d3baddba60acddf16387bccd`: it still takes the exact raw
`nativeReachBottomTarget`. The compiled adapter
`NativeCancelPairStripFromBottom.nativeCancelPairStripTarget_of_bottom` exposes
that single remaining raw input. There is no unconditional A0 Final yet.
LEAD-008 `81a047a0b` proves q-side descent but does not imply whole-strip reach;
the crossing-region Lyapunov/inner-sphere and carrier/restart obligations of
LEAD-005 remain genuine obligations.

A0 does **not** choose a cancellable pair, schedule all pairs, or prove physical
side equality where original g takes values inside the open strip. For N, R
must arrange support away from protected side faces or prove the additional
relative operation. Smooth function cancellation alone also needs an actual
comparison to the relative handle realization before counting a removed handle.

## L: global low/high-index removal

Proposed structure/Prop sketches:

```lean
-- R fixes all original maps into W and marked faces of every compact block.
NativeExtremePairSelection (R : ActualRelativeBlockSystem U) : Prop :=
  ∀ n, ∃ ops : FiniteNativePairOperations (R.block n),
    ops.originalDandF ∧ ops.nativeGoodPairs ∧ ops.chartAndGapBounds ∧
    ops.removesInteriorIndicesZeroAndFive ∧ ops.markedFacesFixed ∧
    ops.comparisonToOriginalBlock

NativeProperExtremeRemoval (R : ActualRelativeBlockSystem U) : Prop :=
  ∃ R' : ActualRelativeBlockSystem U,
    SameMarkedRealization R' R ∧ ProperOperationSchedule R R' ∧
    (∀ j, R'.interiorIndex j ≠ 0 ∧ R'.interiorIndex j ≠ 5)
```

The finite producer must build actual isolated native 0/1 good pairs; connected
components reaching the marked face need real connecting paths, chart choices,
and strip separation. For dual 4/5 removal it must construct the reversed
height/gradient/flow and prove transport of all good-pair/chart/gap and marked
face conditions; renaming an index is insufficient. If later moves introduce
extremal handles they must be included in the finite operation invariant.
Pair selection is OPEN. A0 consumes the selected raw data; it does not produce
them. Protected side equality is a separate R obligation as above.

`ProperOperationSchedule` must record actual compact supports `S j ⊆ W`,
finite ordered lists per enlarged block and a strictly increasing cofinal
stage map. Its central quantitative obligations include:

```lean
(∀ K : Set W, IsCompact K → Set.Finite {j | (S j ∩ K).Nonempty}) ∧
(∀ n, ∃ j₀, ∀ j≥j₀, Disjoint (S j) (canonicalExhaustion U n)) ∧
(∀ n, ∃ m, canonicalExhaustion U n ⊆ interior (R'.blockCarrier m))
```

For the selected schedule, finite compositions and their inverse comparisons
must agree on protected earlier blocks; each operation is the identity there.
Locally finite changes give smooth local stabilization only after that
agreement is proved. Proper/cofinal support and inverse compatibility cannot
be replaced with merely having countably many operations. Consumer T/QN;
status OPEN; finite selection M/L, proper assembly L.

## T: actual 1↔3 trading and the dual operation

```lean
NativeRelativeHandleTrading (R : ActualRelativeBlockSystem U) : Prop :=
  ∃ R23 : ActualRelativeBlockSystem U,
    SameMarkedRealization R23 R ∧ ProperOperationSchedule R R23 ∧
    (∀ j, R23.interiorIndex j = 2 ∨ R23.interiorIndex j = 3) ∧
    ActualMarkedFacePi1Comparisons R23
```

Inputs are the fixed outer SC/SCI and proper end-equivalence hypotheses,
R/E's actual inclusions and their proved relative π1 consequences, and L's
absence of extremal handles. The constructor must supply the embedded
attaching paths/disks, framing, finite relative handle additions/slides and
trace comparisons, preserving the selected side collars and compact support.
The dual trades 4 for 2, with reversed faces proved compatible. Neither SC of
W nor a null-homotopy alone supplies embedded disk geometry or SC of a level.
Any 4D disk-embedding dependency exposed by the precise relative trade must
be named and handed to the DET lane, not hidden in a structure field said to
be automatically available. Status OPEN, size L/XL, consumer N and DET V/A.

Reference `Morse/Handle/LowHandles.lean:215`, `exists_index_in_middle`,
requires a **compact boundaryless** strip, self-indexing, prior absence of
extremal indices, and SC of the actual strip and both endpoint levels. None
can be replaced by SC of W. It is not an applicable normalization producer
on W or on its noncompact open interior; no dimension gate fixes this.

## E/R: end improvements and relative blocks

Source check: [Freedman 1982 §10, pp.440–446](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=84)
improves end neighborhoods by finite handle exchanges and cofinal reindexing.
The successive goals concern end-component bijections, relative π1,
relative H2 and simply connected frontiers. Boundary slabs then create the
marked chunks and side products used for 2/3 handle structures. The final
dimension-five Whitney operation is postponed to topological cancellation.
This supplies the classical route, not a compiled native producer.

Proposed native packages, all indexed by literal subsets/maps of W:

```lean
NativeImprovedEnds (R : OriginalRealization U) : Prop :=
  ∃ η : ℕ → ℕ, StrictMono η ∧
    ∃ E : ActualCollaredEndNeighborhoods U,
      E.cofinalWith R.exhaustion η ∧ E.preservesWholeTimeEndControl R ∧
      E.noCompactTailComponents ∧ E.physicalEndComponentBijections ∧
      E.relativePi1Vanishing ∧ E.alternatingRelativeH2Vanishing ∧
      E.frontiersSimplyConnected ∧ E.finiteProtectedExchangeTraces

NativeRelativeBlocks (E : ActualCollaredEndNeighborhoods U) : Prop :=
  ∃ R : ActualRelativeBlockSystem U,
    R.carriersAreActualClosedDifferencesWithSlabs E ∧
    R.lowerUpperSideFaceIdentities ∧ R.sideProductCollars ∧
    R.cofinal ∧ R.locallyFinite ∧ R.comparisonToCanonicalRealization ∧
    R.provedMarkedFacePi1Comparisons
```

These are proposed obligations, not definitions of convenient certificate
point sets. Every exchange must return its actual embedded compact arc/tube
or disk neighborhood, attaching collar and trace map to W. Reindexing η
must be strictly increasing/cofinal; loop-control and deformation-control
survive every exchange. A half-handle exchange changes the physical-end
piece and its ambient trace together; an abstract boundary surgery is not
enough. R must retain the block homology needed by DET A, rather than
assuming every block acyclic.

| Subnode | Precise geometric output | Producer / pin and limit | Consumer / status / size |
|---|---|---|---|
| E0 | actual collared cofinal tails without compact components, both physical ends meeting every retained component | canonical realization CP1/CP2/supply above; `OriginalTailComponentEnds.lean` supplies the nonprecompact component endpoint consequence only (no new SHA asserted) | E1; OPEN construction, M |
| E1 | compact boundary-compatible connectors between distinct physical-end tail components in one ambient component; back-and-forth 1-handle/half-handle exchanges realize component injectivity at both ends | E0 + existing whole-time proper end deformations; `actual_working_level_sc_contract/TRIAD_CONTRACT.md` gives the exact JoinedIn consequence still required | E2/R; OPEN, L |
| E2 | finitely many actual collared disk exchanges realizing relative π1 vanishing, outside the prior protected compact | E1 + explicit contractions from original control; embedded relative disk/trace construction missing | E3/T; OPEN, L |
| E3 | finite supported exchanges producing alternating relative H2 control and actual SC frontiers, with earlier end controls preserved | E2 + finite generation/relative homology and framed attachments; no existing universal producer claimed | R/T; OPEN, L/XL |
| E4/R | actual enlarged chunks, relative collars/slabs, marked face identities and inclusion-induced π1 comparisons | E0–E3 + original sphere/half-handle charts, `190c12b02`, `5159f1dc0`; compact charts alone do not supply end improvements | L/T, DET V/A; OPEN, L |

## QN: proper normalization assembly and interface to DET

```lean
NativeNormalizationAssembly (R : ActualRelativeBlockSystem U) : Prop :=
  ∃ N : NativeProper23Presentation U,
    SameMarkedRealization N R ∧
    (∀ n, N.comparison (n+1) | R.protectedStage n = N.comparison n) ∧
    N.inverseComparisonsCompatible ∧ N.bothDirectionsProper ∧
    N.locallyFinite ∧ N.cofinal ∧ N.markedEndsPreserved
```

The restriction in this sketch means equality of actual maps after the
specified stage inclusions. Prove the directed realization comparison and
its inverse continuous/proper using exhaustion interiors and cofinality,
then identify it with the canonical realization used by DET's N sketch.
The output height and attaching maps are the ones handed to DET V, with
the same lower/upper/side marks. V still owes common-level/component placement;
A still owes framing, finite transverse intersections on each compact stage,
signed counts and the actual relative chain-boundary comparison. N does not
erase those obligations by saying that the indices are 2/3.

## Next bounded leaves for the leader

1. **Unconditional A0:** consume LEAD-005's real modification Final when
   whole-strip bottom reach lands. This is a short adapter; do not duplicate
   the active reach/crossing proofs. Current exact residual is recorded above.
2. **E1 connector/trace:** freeze a raw target from the original realization,
   protected compact and two actual physical-end tail components joined in
   the ambient tail. Return the actual collared connector and finite exchange
   trace avoiding that compact, with end/ambient marking equalities. This is
   the first substantive independent N geometry leaf (M/L).
3. **R support bridge:** arrange a compact relative block's native pair strip
   away from its marked vertical side, or prove the needed relative modification
   theorem; then return the literal handle-realization comparison. A0 alone
   does not fix physical-end points inside its open strip (M/L).
4. **Finite-to-proper schedule:** after finite trace types exist, prove their
   compatible protected assembly with an explicit cofinal stage map, locally
   finite supports and inverse compatibility. This is not an arbitrary infinite
   handle removal theorem with successful cancellation maps as raw inputs (L).

Only the task's Type-0 native A0 interface is compiled in this package. The
universe-polymorphic outer product binder remains an eventual transport or
generalization obligation. No N, DET, Casson standardness, same-W product or
original Poincare completion is claimed.
