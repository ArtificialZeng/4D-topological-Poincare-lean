# Actual integer-frequency twist patch: completed author proof

All three frozen exports are proved and actually compiled:

- `Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyGeometryTarget_holds`
- `Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyIncidenceTarget_holds`
- `Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyPatchTarget_holds`

The result quantifies over every `m : ℤ`, including zero and negative values. No successful geometry, finite-hit, transverse, winding, or framing input is introduced. `IntegerFrequencyConsumer.lean` actually compiles both the exact raw target and a consumer that repeats its entire literal geometry/incidence conjunction.

## Unchanged source and actual geometry

`source/IntegerFrequencyPatchTarget.lean` is byte-for-byte the frozen specification, SHA-256 `950cde72b30148b01720e278394e8cbf8d751b02ee6c01e70c5ed51f18a87a71`. `build/IntegerFrequencyPatchTarget-001.json` passed officially before Core; `TARGET_FREEZE.json` binds those exact bytes and receipt. The target was never edited.

The literal `multiPatch` keeps the same original amplitude, flat clock, actual Plane = real product and Four = Fin 4 to reals. The proofs establish `multiPatch 0 = straightBaseline` and `multiPatch 1 = completePatch`. The original support container bounds the relative support; support equality is not asserted at zero frequency.

`FrequencyDifferential.lean` proves the actual global Frechet derivative by scalar chain/product rules, with angular speed `2*pi*(m:ℝ)*deriv flatTime u`. The continuous linear derivative and all four expanded coordinates are present, not supplied as hypotheses. It also proves global smoothness.

`FrequencyEmbedding.lean` generalizes precisely the original frequency-independent nonzero vertical-column and injectivity proofs: the sine/cosine identity and unchanged amplitude inequalities give an injective derivative at EVERY source point, even when m=0. The first coordinate retains u; the same amplitude argument proves injectivity on v>=0. No rank or embedding premise occurs.

`FrequencyGeometry.lean` uses actual integer periodicity for the right fixed germ, the original left clock identity and upper amplitude cutoff for the other germs, and proves original support containment and all bottom value/tangent/inward derivative laws. Compactness of the entire original rectangle plus actual continuous injectivity yields its embedding.

## Exact incidence, finite actual hits, and every crossing

`FrequencyIncidence.lean` proves a slightly stronger incidence statement for every real u and every v>=0:

```
multiPatch m (u,v) in sheet iff
  v=0 or (v=1/2 and sin(angle_m m u)=1).
```

The original incidence algebra is retained through the derivation v=1/2 and sine=1; the old unique-tau conclusion is removed. This yields the exact actual `addedSource` equality in the frozen target. At every sine-one point, integer periodicity excludes both flat clock plateaus and zero frequency. Thus m is nonzero, 1/4<u<3/4, and the original flat-clock derivative is positive.

The actual sheet-reading derivative is proved from the full map derivative and the original linear coordinate projection:

```
(a,b) maps to
 (-pi*m*flatTime'(u)*a, pi*m*flatTime'(u)*a/2+b/2).
```

Its bijectivity is proved by injectivity and an explicit inverse for both signs of m. No transversality certificate is assumed.

`FrequencyFinite.lean` proves `addedSource 0 = empty`. For arbitrary sine-one points it uses the already-imported `Real.cos_eq_one_iff` with the pi/2 shift to obtain an integer k with `m*flatTime u = k+1/4`. The original bounds 0<=flatTime<=1 imply `-|m|-1 <= k <= |m|+1`. For nonzero m, the original `flatTime_strict` gives at most one u in each level fiber on [1/4,3/4]. The finite union of these subsingleton fibers, mapped by u to (u,1/2), contains the actual addedSource. Finiteness follows from the literal map; no finite-preimage input or cardinality formula is used. The empty frequency-zero branch is an actual theorem and is consumed by this proof.

`IntegerFrequencyFinal.lean` assembles every actual added-point conclusion and both checkpoints. It retains exactly the frozen original propositions. The full expanded consumer takes no successful target hypothesis.

## Actual checkpoints and safety

Checkpoint 1: `CHECKPOINT1.json`, `build/FrequencyGeometry-001.json`, `build/AuditFrequencyCP1-001.json`. ALL34, global geometry for every integer, standard three axioms and safety. The usable API is `integerFrequencyGeometryTarget_holds` from module `FrequencyGeometry`; its local object is `objects/FrequencyGeometry.olean`. CP1 object snapshots are preserved in `checkpoint1_objects/`, excluded from the host commit.

Checkpoint 2: `CHECKPOINT2.json`, `build/FrequencyIncidence-002.json`, `build/FrequencyFinite-002.json`, `build/IntegerFrequencyFinal-001.json`, `build/IntegerFrequencyConsumer-001.json`, `build/AuditIntegerFrequencyPatch-001.json`. The final all-owned module-origin census is ALL56 across all 10 owned modules, including all 18 generated declarations. No private declarations were present. Only `propext`, `Classical.choice`, `Quot.sound` occur. Owned axiom/unsafe/partial/implementedBy and every other axiom are rejected. The gate also checks actual supplier proof-body edges and original module origins. All selected current builds have zero warnings.

Official Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, was checked during this run (`provenance/COMPILER_CHECK.json`). Every compile used the source-bound bounded wrapper with 240s, 8,000,000 heartbeats and a live 5GiB RSS limit. Selected local import build order and every source/object/log/receipt/environment/snapshot hash are checked. No dependencies were rebuilt and no full-bank sweep was performed.

One failed proof attempt (`build/FrequencyIncidence-001.*`) is preserved with exact source snapshot, log and receipt: the explicit inverse needed its already-proved nonzero flat-clock derivative passed to denominator simplification. `-002` fixes that. The earlier successful `FrequencyFinite-001.*`, with three unused simp-argument warnings, is also preserved; `-002` removes only those unused arguments and is the selected warning-free proof. No failed or obsolete output is treated as accepted evidence.

`provenance/DIRECT_SUPPLIERS.json` binds the eight pinned original source/object/successful-receipt triples and their real LEAN_PATH resolution. `provenance/TRIG_API_PIN.json` binds the existing Basic trigonometric API source/object; the pi/2 cosine route uses its existing object, without rebuilding or importing a missing Complex object. `environment/verify_delivery.py` checks both checkpoints, every attempt, the frozen target chronology, compiler identity, direct suppliers, actual import order, final gate, deadline and immutable handoff. `HOST_COMMIT_FILES.json` lists exact nonbinary host paths and hashes, `RECEIPT.json` pins that list, and `MANIFEST.json` pins the evidence with explicit self-reference exclusions.

## Honest residual and limits

This completes the explicit integer-frequency model contract. It does not prove an actual prescribed Whitney normal integer change m, an original native-room fitting/insertion for this map, its native quotient/perimeter index, or its global selfpair ledger. Those are separate successors. The canonical prescribed whole-boundary Euler/excision/integer comparison and framing-zero conclusion remain open here. Repeated insertion on an old full open collar is not justified by this result. No source-circle winding theorem is substituted for these geometric inputs.

No new manifold or Boundaryless assumption occurs. No Whitney move, DET, Casson standardness or Poincare conclusion is claimed. `REMAINING_DAG.json` records the separate remaining inputs.

No Git, new models, UI, network/API/account change, foreign writes or push were used. All predecessor sources were preserved. This scope is ready for the coordinator's host commit; no author Git SHA is claimed and no unrelated successor was started.
