# LEAD-CX-ROW3-OUTPUT

## Results

| Item | Status | Owned consumers |
| --- | --- | --- |
| A6 | Proved under `LowNonterminal T 2` | `row3Compression`, `row3DualCap`, `row3DualCap_boundary` |
| A7 | Proved with the exact frozen target | `row3OutputTarget_holds` |
| A3 | Proved for both second-meridian filling and A2 | `row3SecondMeridianNullTarget_holds`, `row3LowSpinePi1Target_holds` |
| Throwing audit | PASS | `Row3Audit` |

All consumers are in `Poincare4D.Thm51Rows34`.

## A6 geometry

`sourceNear` chooses a non-centre point of either source sheet. Its membership and non-centre proofs use the source-disk radius bound and separation of the finitely many plumbing centres. `jointPush_sourceNear` identifies its normal family with the literal local-sheet map.

For the first generator, `firstSheet_eq` identifies the torus circle at phase `one` with the normal circle on the true sheet at `faceSource`. `circleTwist` accounts for conjugation in negative plumbing. The source-circle nullhomotopy is pushed through `transferMap` to the corrected carrier.

For the dual generator, `slidePatch` moves the second coordinate radially from `faceRadius` to `normalRadius`, keeping the first coordinate equal to `normalRadius`. `slideRadius_bounds` keeps the second coordinate nonzero and inside the closed plumbing chart. `slidePatch_not_core` and the accepted `child_mem` theorem place the entire homotopy in the earlier low-spine complement. At the endpoint it is the false-sheet normal circle at `normalSource`. `transferMap` transports this homotopy to the corrected complement.

The disk-extension theorem converts both nullhomotopies into continuous unit-disk maps. The compression phase is `one`. Their boundary identities have exactly the `compression` and `dualCap_boundary` field types.

## A7 assembly

The frozen declaration is supplied directly.

```lean
theorem row3OutputTarget_holds : row3OutputTarget
```

Expanded, its target is

```lean
∀ T : LevelTree, LowNonterminal T 2 →
  Nonempty (Row3Output (carriedSpines T 2))
```

`filling` uses `secondMeridianFilling_of_lowNonterminal`. `torus` uses the accepted `torusOffTarget_holds` certificate. The remaining fields use the A6 constructions.

## A3 hypothesis analysis

The final proof in `MeridianDisk.lemma41_meridian_filling` discards its global nonterminal argument. `row3MeridianFilling` reproduces that construction using the frozen tube descent, torus commutator and square-loop nullity lemmas. `row3SourceMeridianNull` reproduces the existing source-path and radius interpolation proof with this filling. Both auxiliary results hold for every `LevelTree` and the indicated depth-1 vertex.

For A2, the global hypothesis in `CollarInj` flows through the normal-slice nullity call. `row3SlicePathRigid`, `row3CollarFreeGoodBasis` and `row3CollarInjObligation` reproduce the existing collar argument with the strengthened source-circle supplier. These auxiliary results also hold for every tree. The old-carrier nonemptiness proof uses only `hT 0 (by omega) (rootVertex T)`. The supplied collar-surjectivity obligation has no nonterminal premise. The predecessor's complement-homeomorphism and fundamental-group square then transport the bijectivity statement to the corrected carrier.

```lean
theorem secondMeridianFilling_of_lowNonterminal
    (T : LevelTree) (hT : LowNonterminal T 2) (v : Vertex T 1) :
    Nonempty (CircleFilling (carriedSpines T 2) 1
      (linkingCircle T 2 1 one_le_two v))

theorem row3SecondMeridianNullTarget_holds : secondMeridianNullTarget

theorem lowSpinePi1_of_lowNonterminal
    (T : LevelTree) (hT : LowNonterminal T 2) :
    (lowerSpine (carriedSpines T 2) 1)ᶜ.Nonempty ∧
    ∀ x : SpineComplement (carriedSpines T 2) 1,
      Function.Bijective (FundamentalGroup.map
        (spineInclusion (carriedSpines T 2)
          (j := 0) (k := 1) (by decide)) x)

theorem row3LowSpinePi1Target_holds : lowSpinePi1Target
```

The strengthened supplier proofs live together in `Row3LowNonterminal`. The proof reuse and stronger auxiliary statements were implementation decisions within the assigned A3 scope.

## Scope and review

This packet proves the frozen auxiliary nullhomotopy-data output. Its caps are continuous disk maps. The algebraic-dual intersection output belongs to the lead's separate revision. The original `poincare_4d_topological` theorem remains INCOMPLETE. Independent semantic review of this new packet is pending.

## Evidence and execution

Every Lean invocation used the supplied probe or official wrapper. The supplied 240-second, 8-GiB and 8-million-heartbeat limits were retained. Source files, object files, logs and receipts stay inside the assigned scope. The environment and frozen suppliers were read-only throughout this run.

`build/Row3DependencyBindings.json` records source and object digests for ten relevant frozen/supplier modules. Official receipts bind each owned source and object. Probe failures and snapshots remain under `dev/probe/runs`.

Early read-only inspection output exceeded the requested 8 KB output cap. Subsequent inspection output was bounded. This execution deviation is recorded for the lead.

## Final official verification

| Module | Final receipt | Exit code | Seconds | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| `Row3LowNonterminal` | `Row3LowNonterminal-002.json` | 0 | 12.8 | 4181072 |
| `Row3Caps` | `Row3Caps-002.json` | 0 | 11.3 | 4142176 |
| `Row3Output` | `Row3Output-001.json` | 0 | 11.3 | 3997872 |
| `Row3Audit` | `Row3Audit-001.json` | 0 | 94.0 | 4796960 |

All six official invocations succeeded. The first `Row3LowNonterminal` receipt covered the meridian and source-circle strengthening. Its second receipt also covers the A2 strengthening. `Row3Caps-002` was rebuilt against that final supplier before the final output and audit builds.

The official audit checks exact consumer types, module ownership, declaration safety, implemented-by attributes on owned declarations, and an explicit transitive constant walk over types, opaque values, inductive constructors and recursor rules. Missing modules, unknown constants, unsafe/partial declarations and nonstandard axioms throw errors. All 16 selected roots passed. All 73 owned proof-module declarations passed, with a union closure of 83,205 constants and exactly `propext`, `Classical.choice`, `Quot.sound`.

Failed probe counts were 2 for `Row3Caps`, 3 for `Row3LowNonterminal`, 0 for `Row3Output` and 0 for `Row3Audit`. The separate diagnostic `Row3Inspect` had one failed probe while checking API names. Counting that diagnostic against A6 gives 3 failed A6 probes. Official failed-build counts were 0 for every module. Every watchdog completed normally.

Final checks matched each owned source to its successful probe, official source snapshot, receipt and object digest. The ten supplier source/object bindings also matched the pre-final-build digest capture. Verification is scoped to this packet and the supplied imported objects. Independent semantic review remains pending.
