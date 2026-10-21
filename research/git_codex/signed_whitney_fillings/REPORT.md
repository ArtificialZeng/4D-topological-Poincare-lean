# Signed Whitney fillings — author-compiled Final

Task `CX-CODEX3-SIGNED-WHITNEY-FILLINGS`, Codex CLI3. User-provided dispatch `9c6b0cfd4`; preserved predecessor host commit `2b387eaf0d05afcb57be49b1f2ef50f99aef6a6d`; DS204 host commit `d33bc0420c14375b4769e5bf0590f6c64e6ba80a`. These are provided references, not Git queries. No Git, model dispatch, push, account/API changes or foreign-scope writes occurred.

**CP1, CP2 and CP3 are complete at author level.** The actual CLI4 supplier arrived during the run and is consumed by the Final. Independent review and integration acceptance are not claimed.

## Actual raw inputs and outputs

The original maps are `f g : C(SphereTwo,V)` into the same Hausdorff V. The point type is the **entire actual intersection**

```lean
ActualIntersection f g := {x : V // x ∈ Set.range f ∩ Set.range g}
```

The raw Final inputs are their injectivity, finiteness of that actual intersection, fixed actual `SheetWhiskers f g`, `sign : ActualIntersection f g → ℤ`, all signs ±1, and the true zero equation

```lean
∑ x : ActualIntersection f g,
  Finsupp.single (actualIntersectionLabel W x) (sign x)
    = (0 : FundamentalGroup V W.base →₀ ℤ)
```

The Fintype instance comes from the finiteness proof of the original set. No pairing, representative, clean arc, simultaneous network, loop-nullhomotopy, circle-nullhomotopy or disk is a raw input. There is no ambient-SC or Boundaryless-W input.

`signedWhitneyFillingsFinalTarget_holds` produces:

- an actual equivalence σ of that original intersection subtype, involutive and fixed-point-free;
- preservation of each **actual** group label and reversal of its sign;
- exactly one positive original intersection per unordered pair, formalized by `∀ x, ∃! p : {x // sign x = 1}, x = p.val ∨ x = σ p.val`;
- a whole family of genuine `CleanArcPair V`, one per positive representative, on the original f/g sheets, with endpoints the original matched common-image points and interiors avoiding the entire actual intersection;
- the original embedded `circleMap` for each pair and a continuous original complex closed unit-disk map with its **exact full boundary equation**;
- pairwise disjoint **whole Circle boundary ranges** for the entire family.

The intersection and its positive subtype may be empty. No inhabitance assumption or artificial witness is added.

## Checkpoint 1: canonical actual labels

`leftPreimage` and `rightPreimage` choose actual source preimages internally from membership in the original ranges. `canonicalLeftSourcePath` and `canonicalRightSourcePath` choose source paths from the fixed whisker anchors, using the existing proved simple connectivity of the genuine S².

`actualIntersectionLabel W x` calls the previous genuine `whiskeredIntersectionLabel` on those original preimages and source paths. Its definition depends only on W and the one common point x; it does not mention a partner, sign, matching, arc or circle.

`actual_label_eq_any_choices` uses original-map injectivity to identify any supplied preimages and then invokes the unchanged predecessor `whiskered_label_source_choice`. Thus the canonical class equals the label from **any** such actual original choices. No equal-label premise is assumed. The stronger choice-independence result does not require finiteness. CP1 passed **ALL17** before the next checkpoint.

## Checkpoint 2: actual signed zero produces the filled-pair family

The Core directly calls DS204's real `exists_label_preserving_opposite_pairing` with `G := FundamentalGroup V W.base` and the canonical actual label family. DS204 supplies σ, not the caller. No coefficient/pairing proof is duplicated.

`positive_representatives_unique` is only orbit bookkeeping on that already produced sign-reversing involution. The Core then consumes the existing clean-sphere-arc and same-label Whitney-filling producers, supplying their actual preimages and source paths internally. `fill_chosen_actual_arcs` factors the genuine previous filling argument so the simultaneous Final can keep an already constructed network unchanged.

The Core alone makes no disjointness claim. Its first checkpoint passed **ALL28**; the factored current Core and its original-type consumer are also compiled and included in the final audit.

## Checkpoint 3: genuine CLI4 supplier consumed

CLI4's author-compiled `SimultaneousSphereArcs.original_sheets_of_endpoint_enumeration` became available during this run. Its selected receipt/source/object bindings were checked and preserved in [CLI4_SUPPLIER.json](CLI4_SUPPLIER.json). Its hard planar/sphere-network proof is not duplicated or rebuilt.

`positiveEndpoints_bijective` enumerates the original intersection exactly once as positive points and their σ-partners. This supplies the actual injective endpoint map and proves its entire image is `range f ∩ range g`. The Final feeds that enumeration to CLI4's genuine original-sheet network theorem.

The Final **retains those same network arcs**. It applies the factored previous same-label producer to each one to choose its continuous disk. The old exact `circleMap_range` identity transfers CLI4's disjoint whole two-arc boundary unions to the whole original Circle ranges. Independent elbows/circles are not claimed to be disjoint.

`native_signed_whitney_final` instantiates the full raw result on the literal original `LevelComponent U g c v₀`, with its actual based fundamental group, original sheet maps, original circle values and disk values. The ambient is not replaced.

## Source-bound kernel and safety evidence

Official Lean **4.35.0 Release**, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, ran through [environment/build.py](environment/build.py). Each module has a 240-second timeout and 8,000,000-heartbeat bound. Builds are sequential; predecessor, DS204 and CLI4 dependencies are read-only and are not rebuilt/re-audited.

The final all-owned gate is **ALL35** over eleven mathematical modules, including **eight internal/generated declarations**, zero private declarations, and names selected by actual module ownership. It rejects nonstandard transitive axioms, unsafe/partial declarations, `implementedBy` and owned axioms. All owned mathematical declarations use only `propext`, `Classical.choice` and `Quot.sound`.

| Current source | Final receipt |
| --- | --- |
| ActualIntersectionLabelTarget | [002](build/ActualIntersectionLabelTarget-002.json) |
| ActualIntersectionLabels | [002](build/ActualIntersectionLabels-002.json) |
| RawCanonicalLabelConsumer | [002](build/RawCanonicalLabelConsumer-002.json) |
| AuditCanonicalLabels | [002](build/AuditCanonicalLabels-002.json) |
| SignedWhitneyFillingsTarget | [003](build/SignedWhitneyFillingsTarget-003.json) |
| PositivePairRepresentatives | [003](build/PositivePairRepresentatives-003.json) |
| PositiveEndpointEnumeration | [003](build/PositiveEndpointEnumeration-003.json) |
| SignedWhitneyFillings | [005](build/SignedWhitneyFillings-005.json) |
| NativeSignedWhitneyConsumer | [003](build/NativeSignedWhitneyConsumer-003.json) |
| RawSignedWhitneyConsumer | [003](build/RawSignedWhitneyConsumer-003.json) |
| AuditSignedWhitneyFillings | [003](build/AuditSignedWhitneyFillings-003.json) |
| SimultaneousSignedWhitneyFillings | [003](build/SimultaneousSignedWhitneyFillings-003.json) |
| RawSimultaneousSignedWhitneyConsumer | [002](build/RawSimultaneousSignedWhitneyConsumer-002.json) |
| AuditSimultaneousSignedWhitney | [002](build/AuditSimultaneousSignedWhitney-002.json) |

All fourteen final sources have matching source/snapshot/log/environment/object hashes and zero warnings. The **one failed compile** (`SignedWhitneyFillings-001`, a local λ identifier syntax error) remains with its original source snapshot and full log. All successful intermediate attempts are also preserved. The initial environment is archived as `environment/environment-cp12.json`; the final environment adds CLI4's actual read-only object paths.

Both current Target files are byte-identical to their first pre-proof frozen snapshots. An intermediate comment edit was restored verbatim from the original Target snapshot, with every attempt retained. The raw mathematical contracts were not weakened. [verification.json](verification.json) binds all evidence and verifies eight selected predecessor source identities; it does not repeat predecessor proof audits or run a project census.

Reproduce receipt verification from the worktree root with `python3 research/git_codex/signed_whitney_fillings/environment/verify_packet.py`. Exact supplier/API provenance is in [SOURCE_LEDGER.md](SOURCE_LEDGER.md) and [DEPENDENCIES.json](DEPENDENCIES.json).

## Honest residual scope

The actual sign function and true group-ring **zero remain substantive inputs**. This packet does not identify them with an original h-cobordism's geometric intersection pairing, prove actual vanishing, or produce the actual on-W sheets/geometric dual spheres. Mathlib's vertex-group multiplication reverses chronological path composition (`FundamentalGroup.mul_def`); the missing geometric sign/whisker/convention comparison is not silently asserted.

Only the Circle boundary ranges are proved pairwise disjoint. Disk interiors may intersect, and the continuous fillings may be singular. Smooth immersion, the prescribed Whitney framing, embedded Whitney disks, disk-interior separation, Whitney moves, DET formalization, geometric handle cancellation and the final same-W product are not proved here. The original Poincaré formalization remains incomplete; this is not a claim that the classical DET is an open mathematical problem.
