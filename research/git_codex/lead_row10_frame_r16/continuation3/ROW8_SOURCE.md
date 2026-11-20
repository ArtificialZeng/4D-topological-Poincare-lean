# Theorem 5.1 on the actual unary source

The input is the corrected six-layer host `Unary.host`; `Unary.data` is exactly
`ActualStableStage.definingData unary unary_nonterminal`. The terminal request
is still `R10F.SourceChoice unary unary_nonterminal`, with its actual defining-data equality
(and `sourceTheorem51TargetR4` on the designated host).

| Compiled slice | Status |
|---|---|
| `R10FUnarySource`: finite-prefix embedding, coherence, full root and inverse read of all four spines | NON-VACUOUS on the canonical unary data |
| `R10FUnaryPin.host_blockPin` | NON-VACUOUS on the actual six-layer host. R3 invokes the pin at each block. |
| `R10FUnaryTail`: actual first-child branch, entire carrier and actual attaching seam, with its recursion through all finite tails | NON-VACUOUS in the actual host; this checks the topology of this B7a slice |
| `R10FUnaryMitosis.nativeUpperSix_package` | NON-VACUOUS. The native depths 6–11 carrier is exactly the first shifted six-layer package, path-connected and null on π₁ on entering the original depth-12 stage. |
| `R10FUnaryMitosis.firstProtectedUpper`: compact path-connected upper component at depth 6, disjoint from the boundary and protected spine, with null inclusion on π₁ | CONDITIONAL, actual input inhabitance UNKNOWN; the depth-6 vertex exists from the nonterminal hypothesis |
| `R10FUnarySource.no_whole_prefix_inverse_source` | NON-VACUOUS obstruction to extending the entire finite inverse; the actual positive frontier point lies outside every finite prefix |

The first missing successor at the Theorem 4.5 interface is
`Nonempty Unary.FirstMitosisPlacement`. This is a smooth marked thirteen-layer internal
tower in `Unary.host`, with the full root and boundary equations and all four protected
spines. The accepted nullity proof then supplies the first upper component in the
protected complement.

Freedman obtains a thirteen-layer placement by seven applications of Theorem 4.4. Its
first application still needs a relative seven-layer re-embedding from the R3 inputs
below. Depths 6–11 form the upper component, and depth 12 supplies the nullity. The
printed agreement and final R3 `addendumSevenTarget` conclusion preserve the first
three stages of spines (`AgreesUpTo 2`). The pre-addendum graft has `AgreesUpTo 3`.
The fourth-spine agreement for the selected R4 placement needs a relative construction
through the addendum and iteration.

Theorem 5.1 next needs relative engulfing into disjoint small closed 4-balls, with the
same markings, followed by coherent iteration and shrinking. The compact realization
must have exact positive-frontier equality and the required smooth chart on the
regular retained locus.

## Exact Row 8 R3 dependencies

The formal assembly is in `R3CAssembly.lean` (`theorem43Strong_of`, `theorem44Strong_of`).
Names and status below follow `lead_row34_contract_r3/LEAVES_R3.md`.

- The direct inputs of `theorem44Strong_of` are `theorem43Strong`, B7a
  `subTowerTarget` (proved as `R3CGraftInhabit.subTowerTarget_holds`), B7b
  `graftTarget` (open), and B10′ `addendumSevenTarget` (open).
- The direct inputs of `theorem43Strong_of` are B8a `restrictTowerTarget`
  (proved in `R3CInhabit`), `collarChainTarget`, B9 `triangularStageTarget`,
  and B10 `addendumFiveTarget`. The last three remain open. The chain construction
  uses B8s `embeddedShadowStrong`, B8c `collarCorrectionTarget`, and B8
  `collarChainStepTarget`, all open.
- A construction that produces the shadow by Theorem 4.2 also owes B7c
  `graftPi1Target` and the Theorem 4.1 prerequisites `a9Target`
  (`CompatibleInwardGeometryTarget`, `CapInteriorSmoothingTarget`,
  `ParallelCapWhitneyPairingTarget`), `lemma31MovesTarget`,
  `geometricDualNegligibleTarget`, and `towerNeighbourhoodTarget`.
  These are upstream of that shadow construction, beyond the direct inputs of `theorem44Strong_of`.

Primary text read locally in `integration/research/sources/freedman1982.txt`: Theorem 4.5
at lines 1485–1532 and the proof of Theorem 5.1 at lines 1673–1717.
