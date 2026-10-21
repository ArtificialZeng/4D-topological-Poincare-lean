# LEAD-016: the proper h-cobordism blueprint and grand cancellation

Author: Codex CLI 4. Leader: Claude. 2026-10-22.
This is a consumer-first plan for Freedman, Theorem 10.3, pp.442-451
(p.452 is bibliography). OPEN type sketches below are not Lean declarations,
axioms, or existence proofs. Only the first Q bookkeeping leaf is compiled.
No Git, model dispatch, or coordination-file writes are part of this task.

## Fixed consumer and actual objects

Use the unchanged binder of
`Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`
in `codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12`.
Let `P = ({p}ᶜ : Set M)`, `U : Opens P`, and **literally**
`W = ProperCobordism.CappedCylinder (U : Set P)`.
The smooth structure is the outer binder's `CappedBoundary.cappedChartedSpace`
and its `IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ W` instance.
Use the original proper Morse/countable handle realization on this W; any
altered presentation includes its comparison maps to W, end markings, and
equalities on overlaps. Do not put a global `Boundaryless` instance on W.
Topological handle cancellation after DET does not supply smooth Whitney disks.

The direct consumer is the existing CL-Q-CORE at leader-reported `10df0444e`:

```lean
Poincare4D.ProperExhaustionProduct.CompatibleExhaustionHomeomorphs
  (CappedCylinder (U : Set P)) (P × unitInterval)
```

Its fields are `K`, `L`, `e`, `K_mono`, `K_cover`, `L_cover`, `compat`.
Both covers are by interiors. Target nesting and inverse compatibility are
already derived by CL-Q-CORE. Its
`sameWBareProductOfExhaustionTarget_holds` gives exactly the endpoint product
binder. Do not reprove that global assembly theorem.

## Named upstream contracts: precisely what is requested

The following are **the type sketches in the supplier plans**, not existing
compiled Props. Names are kept unchanged to avoid pretending an interface has
already been implemented or agreed by its owner.

* LEAD-013 E: `NativeImprovedEnds (R : OriginalRealization U)` supplies an actual
  collared cofinal end system E, strictly increasing reindexing, all whole-time
  end control, no compact tail components, both physical-end component
  bijections, relative pi1 vanishing, alternating relative H2 vanishing,
  simply connected frontiers and finite protected exchange traces.
* LEAD-013 R: `NativeRelativeBlocks E` supplies actual closed differences with
  slabs, lower/upper/side identities, side product collars, cofinality/local
  finiteness and comparison with the canonical realization. It is not assumed
  to make each block acyclic. These general collared blocks are raw material
  for our special B_i/slab blueprint, not a producer of Specifications 0-5.
* LEAD-013 N / DET N: `NativeProper23Normalization U` supplies the actual proper
  relative 2/3 presentation, with the same marked realization. The supplier
  still owes E/R, index removal/trades and proper assembly. No unconditional
  N is currently available.
* LEAD-014/DET V: `ActualWorkingMiddle N` places **the actual** relevant spheres
  in a common level/component; the proved W02 component atlas alone does not.
* DET A: `ActualAlgebraic23Data N V` supplies actual framed transverse families,
  finite signed intersections, chain-boundary comparison and actual slide
  realizations. For B_i the boundary map is zero, not an acyclic complex.
* DET G/T: `ActualDETHypotheses V F g` and `ActualWhitneyTowerInput A` supply the
  actual negligibility, geometric/even duals, pi1 and framing data. For this
  proper blueprint, also request **local application contracts**
  `ActualLemma101MainSections` and `ActualTheorem101MultipleDeath` below.
  These two names are proposed requests, not compiled or already supplied.
* DET D: `ActualEmbeddedDisksWithDuals F g` retains actual boundary maps,
  induced framing and geometric duals. The blueprint application additionally
  needs the actual framed topological 2-handle neighborhoods of the tower
  cores and their relative collars; bare disk existence does not supply them.
* DET C: `ActualGeometric23Cancellation N` is the precise frozen sketch in the
  supplier's C node, with lower-face, side and protected-compact equalities.
  Its local marked topological pair-cancellation construction is a LEAD-014
  candidate; that TASK has not frozen a compiled Prop name for the local
  theorem. C3 requests this supplier, not an invented existing theorem.
* CH (Claude, LEAD-011): exact existing Prop
  `Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard`, still OPEN.
  DET owes comparison of actual zero-framed towers to this candidate and the
  conversion from setwise attaching-pair preservation to the required relative
  boundary/framing data. No pointwise marking is silently inferred.

Do not duplicate LEAD-013's improvements #1-#5 or LEAD-014's local tower,
Whitney disk and handle-pair cancellation construction. Our C nodes below
apply those local theorems to the actual blueprint and schedule their supports.

## Dependency table, ordered from consumer backwards

Sizes: S bounded bookkeeping, M substantial bounded construction, L several
geometric steps, XL major package. Each OPEN row needs real producers.

| Node / source | Exact output or type sketch on this W | Producers consumed | Immediate consumer | Status / size |
|---|---|---|---|---|
| Q3 | `CompatibleExhaustionHomeomorphs W (P × unitInterval)` | Q2 compact charts + Q1 gluing | CL-Q-CORE, original endpoint | OPEN geometry, M/L |
| Q1 first leaf | Compact block charts with actual matching incidences and overlap equality produce homeomorphisms on finite unions, agreeing with every block chart, compatible under inclusion | Mathlib finite closed pasting; actual compact charts are an explicit residual Prop, not a producer claimed here | Q3 | AUTHOR VERIFIED Core, M; actual charts OPEN; see leaf REPORT |
| Q2, p.451 | `ActualGrandCancellationBlockCharts U B`: compact blocks and compact product pieces, charts obtained by following product lines through at most two Z_i, overlap equality, matching target incidences, both finite-union interior covers, marked traces | C3 + B0 incidence and proper/cofinal supports | Q1/Q3 | OPEN, L |
| C3, p.451 | `ActualCancelledZiProducts U B`: every actual exchanged Z_i is a marked topological product; relative lower/side equalities and shared-face transition maps | C2 + LEAD-014 local marked geometric 2/3 cancellation (DET C) | Q2 | OPEN, L |
| C2, pp.450-451 | `ActualGrandWhitneyIsotopy U B`: locally finite supported ambient topological isotopies at all N_i^1 and M_i^2; X_i handles off B_i/B_(i+1); new Z_i have singleton transverse geometric intersections | C1 + T_B/T_X, actual handle traces | C3 | OPEN, XL |
| C1, p.450 | `ActualThreadedTowerTransport U B`: framed topological 2-handles in every original tower, transported back along the original nonsingular gradient tracks with actual collar/support/overlap equalities | DET D + CH comparison/collar output; actual protected transport | C2 | OPEN, L |
| T_X, pp.449-450 | `ActualXiWhitneyTowers U B`: disjoint negligible towers in M_i^2 pairing excess intersections, retaining K_i^+ / K_(i+1)^- and main sections | X1/X2, Spec5, proposed `ActualLemma101MainSections` and `ActualTheorem101MultipleDeath` | C1/C2 | OPEN, XL application |
| X2, p.450 | `ActualXiUnimodularPairing U B`: ascending A and descending D have nonsingular integral pairing, handle slides realize delta, and first death converts it to group-ring delta | B1/B2, DET A, actual W×I comparison and Siebenmann/excision argument | T_X | OPEN, L/XL |
| X1, p.449 | `ActualPushedTowerSpines U B`: actual K^± surgery/gradient images in d^± B, then actual M_i^1; separate negligibility, main sections and normal framings | T_B, B2, DET V/A/G, actual gradient transport | X2/T_X | OPEN, L |
| T_B, p.448 | `ActualBiWhitneyTowers U B`: negligible disjoint towers in actual N_i^1, bounding the paired zero-intersection dX/a circles | B1/B2/Spec5, D0, DET Lemma10.1/Theorem10.1 application inputs | X1/C1 | OPEN, L |
| D0, pp.448-449 | `ActualBiSphericalDuals U B`: Lemma10.2 homology duals in N_i, becoming spherical duals in N_i^(1/7), preserving evenness and group-ring-zero intersections | LEAD-013 `NativeImprovedEnds`, B1, DET A/V, actual Lefschetz duality and primitivity over Z/Z_p | T_B | OPEN, L/XL |
| B2 / Spec4, pp.446-447 | actual carved X_i, its 2/3 presentation and both marked boundary pi1 isomorphisms | LEAD-013 R/N, B1, actual underneath-slides and reversed handles | X1/X2/T_X | OPEN, L |
| B1 / Spec3, pp.445-446 | compact actual B_i with relative 2/3 handles, zero C3→C2, C3 basis realizing H3(W_i,d^-W_i;Z), both boundary pi1 isomorphisms | LEAD-013 E/R/N, actual finite homology basis, slides and deleted-handle comparison | D0/T_B/B2 | OPEN, L/XL |
| B0 / Spec0-2, pp.442-444 | actual z_i, B_i and collared slabs S_i^j mapped to W, Diagram10.6 incidence, product lines and marked boundaries; alternating parity faces and actual comparison diffeomorphisms after slab addition/removal | LEAD-013 `NativeImprovedEnds`, `NativeRelativeBlocks`, original realization | all B/T/C/Q | OPEN, L |
| Spec5, pp.444-447 | the three families of actual boundary inclusions factor through seven nested compact four-manifolds with each induced pi1 map zero; slabs except S_i^3 inherit subdivisions | LEAD-013 E/R whole-time and pi1-death control; compact finite terminus selection and strict cofinal reindexing | D0/T_B/T_X | OPEN, L |

Here the source notation X_i=z_i\B_i means the collared closed region
remaining after carving the interior of B_i; the actual carrier, common
frontier and collar-comparison maps must be specified before its native
structure is implemented. A raw difference of two closed sets is not silently
asserted compact.

`NativeProper23Normalization` is not enough to infer B1's zero boundary or X2's
unimodularity. These are different applications, with different homology.
X2 is not replaced by demanding that the original homology-carrying B_i are
h-cobordisms. The six-dimensional W×I argument must be formalized or replaced
by a proved same-pairing algebraic/excision argument; it is not a dimension
antecedent imposed on the five-dimensional W.

## Specifications 0-5 and the two local DET requests

The source was read at txt lines 3263-3950. Diagram10.6 and the formulas on
printed pp.444-445 were also visually checked from the local PDF; renders are
in `evidence/`. In bar notation the three Spec5 inclusions are:

1. bar(0,1_0,2_0) → bar(0,1_0,2_0,3_0);
2. bar(5_i,6_i) → bar(4_i,5_i,6_i,7_i), i≥1;
3. bar(9_i,1_i,2_i) → bar(8_i,9_i,1_i,2_i,3_i), i≥1.

Each has **seven arrows** (eight stages including the source), with the final
stage the indicated target. A precise sketch, for every actual inclusion:

```lean
SevenDeath (A Z : Set W) : Prop :=
  ∃ H : Fin 8 → Set W, H 0 = A ∧ H 7 = Z ∧
    (∀ j : Fin 7, H j.castSucc ⊆ H j.succ) ∧
    (∀ j, ActualCompactFourManifoldWithBoundary (H j)) ∧
    (∀ j : Fin 7, InclusionInducesZeroPi1 (H j.castSucc) (H j.succ))
```

`InclusionInducesZeroPi1` must quantify actual basepoints/components and the
literal inclusion-induced maps. A homomorphism merely isomorphic to zero
without the map comparison is insufficient. Disconnected slabs are allowed;
their component trees and van Kampen hypotheses must be supplied.

The proposed **LEAD-014 requests** are bounded, geometry-indexed Core theorems:

```lean
ActualLemma101MainSections : Prop :=
  ∀ (V : ActualSmoothFourPiece W) (A D : ActualFiniteMainSectionComplexes V),
    SeparatelyNegligibleWithActualGeometricDuals A D →
    ActualCrossDualIntersectionsPairOverPi1 A D →
    ∃ moves, ActualCassonMovesBetweenMainSections moves A D ∧
      UnionPi1Negligible (moves.apply A) D ∧
      PreservesActualGroupRingPairingAndProtectedBoundary moves

ActualTheorem101MultipleDeath : Prop :=
  ∀ (H : ActualNestedSmoothFourPieces W (Fin 7))
    (X : ActualFiniteMainSectionComplexes (H 0)),
    SixActualPi1Deaths H → ActualNegligibilityWithEvenGeometricDuals X →
    ActualFramedPairedWhitneyCircles X →
    ∃ towers, ActualDisjointSixStageWhitneyTowersIn (H 6) towers X ∧
      Pi1NegligibleInSheetComplement towers ∧ RelativeProtectedGeometry towers
```

Spec5's first arrow supplies the group-ring/spherical-dual setup; the remaining
six supply Theorem10.1's multiple-death chain. T_B and T_X retain the different
N_i^(1/7), N_i^1, M_i^1, M_i^(8/14), M_i^2 inclusions and their literal maps.
The source's T_X text compresses the Lemma10.1 preparation; do not omit the
union-negligibility/main-section hypotheses required by Theorem10.1.
These are requested local theorems, not extra axioms or declared facts.

## Reuse and first leaf

Supplier/task pins are reported provenance, not fresh Git inspections:
CP1 `6f0f61394`, CP2 `a5e76dc3a`, supply `506cc7c50`; original sphere/framing
`ef4cb442216f3afce458c88bec5077d75cdc0c4f`,
`6527eb7a516d07a518db5a667399a6ae058fc342`,
`cfcf37afdb783e177c1ed85c2753ef45fb92f5db`; level atlas `17c3f983`,
full level `b448b10e`, lifting `4227aab7`, tangent `e4f8183c`;
half-handle/free-face charts `190c12b02`, `5159f1dc0`;
protected finite attachments `a378ebaa5`, same-field transport `b00416460`.
These give actual realizations/transport in their bounded scopes; none gives
the grand cancellation charts. NativeGood `ebb4c70e` and the native p/q lane
feed LEAD-013, rather than being recast as a 2/3 topological product.

Q1 is chosen because finite closed pasting and homeomorphisms are available
now, independent of N's unimplemented geometry types. New scope:
`../compact_block_stage_gluing/`. Its frozen raw Target is on literal W and
P×I at **arbitrary universe u**, with arbitrary actual compact blocks, actual
block homeomorphisms, pointwise overlap equality, matching incidences, and
both finite-union interior covers. The proof constructs the finite-union
homeomorphisms and their compatibility; none is a raw input.
The named residual `ActualCompactBlockCharts U` remains OPEN. This leaf closes
only Q1, not Q2, C or the original product. A separate generic implementation
is allowed for reuse, but its exact raw consumer must specialize to this W.

Next dispatchable geometry (for the leader to decide): B0 slab/marked-incidence
comparison once LEAD-013 E/R land; D0's primitivity/duality on actual B_i; X2's
same-pairing six-dimensional comparison; C1 tower-handle transport after the
DET/CH collar interface. Do not redispatch LEAD-014's active local leaves.

Primary source: [Freedman (1982), §10](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=86).
The plan is our engineering decomposition of that source, not a claim that
the sketched native structures already exist or that conditional assembly
proves Poincare.
