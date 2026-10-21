# Relative finite cancellation and exact remaining critical data

Both authorized checkpoints of `CX-CODEX2-RELATIVE-FINITE-CRITICAL-SET` are
author-compiled. The final all-owned gate passed for **21 declarations**, with
both expanded original-data consumers. No named relative modification,
endpoint-regularity or unchanged-criticality input remains in either raw Final.
The coordinator handles commits; no Git, model dispatch, other-author write,
integration edit or push was performed.

## Frozen original-data contracts

`source/NativeFiniteRelativeCancelTarget.lean` defines both raw Props:

- `NativeFiniteRelativeCancelTargets.nativeFiniteRelativeCancelTarget`;
- `NativeFiniteRelativeCancelTargets.nativeFiniteCriticalSetTarget`.

They reuse the **same existing** `RawCancelPair` family, original g, literal
`CappedCylinder (U : Set P)` and pairwise disjoint **closed numerical windows**
from the preceding finite-batch Target. Neither stores modified functions or
successful per-pair cancellation/regularity certificates in its raw family.
Original smoothness and original D_i/F_i/good-pair/chart/gap data are the inputs.

Both Targets passed together as `NativeFiniteRelativeCancelTarget-001` before
proof construction and remain frozen. `TARGET_FREEZE.json` binds source SHA256
`ef3abef67c4da46e732cf41e47623978c5b40a8624b018fd7cc85a9539f7e59a`.
The Target source has not been edited after that successful first compilation.

## Checkpoint 1: literal physical-end equality

`NativeFiniteRelativeCancel.nativeFiniteRelativeCancelTarget_holds` returns a
single function g* with all the previous literal `BatchConclusion` fields:
global fiveModel C∞ smoothness, equality off the original open-window union,
per-window open/closed preimage equality, literal MorseStrip on each window,
and no critical point with modified value in the open-window union. It also
returns:

```lean
EqOn g* g (range (bottom (U : Set P)) ∪ range (top (U : Set P)))
```

This includes original physical-end points whose height is inside an open
window. The new generic `assemble_eqOn` proves that the **existing** finite
sum preserves equality on any common set S. It is consumed directly for the
two physical ends.

`exists_relative_assembly` obtains every individual function from the actual
`NativeRelativeCancelPairStrip.nativeRelativeCancelPairStripTarget_holds`
producer in the root desktop scope. It reuses the old `assemble` and
`assemble_conclusion` proofs. No finite gluing, root relative support or
single-pair cancellation proof was duplicated. The strong assembly witness
retains the actual f_i and ModifiedWithin facts for checkpoint 2.

Target001, Relative001, expanded RelativeConsumer001 and Audit001 passed.
`CHECKPOINT1.json` records the **12-declaration** author checkpoint before
checkpoint-2 proof construction, followed immediately by the authorized next
checkpoint without a review wait.

## Checkpoint 2: exact actual criticality and actual Morse indices

`NativeFiniteCriticalFinal.nativeFiniteCriticalSetTarget_holds` returns the
same relative assembly with:

```lean
∀ x, IsCriticalPointAt fiveModel g* x ↔
  IsCriticalPointAt fiveModel g x ∧ g x ∉ ⋃ i, Ioo (a i) (b i)

∀ x, IsCriticalPointAt fiveModel g x →
  g x ∉ (⋃ i, Ioo (a i) (b i)) →
  morseIndex fiveModel g* x = morseIndex fiveModel g x
```

These use the actual manifold derivative and actual reference `morseIndex`.
Selected p_i/q_i lie in their original open windows by D_i.inStrip, so the
criticality equivalence also implies their disappearance. Every remaining
original critical point retains its actual Morse index.

The endpoint argument is explicit and boundary-valid:

1. `original_endpoint_regular` derives old endpoint regularity from the actual
   raw D_i. D_i.inStrip puts every member of its critical finset strictly
   inside the window, excluding an endpoint point from that finset. D_i.neg
   then gives strict descent there; a zero manifold derivative contradicts it.
2. `assemble_eventually_eq_off_closed` uses continuity of original g and
   finiteness to obtain a neighborhood avoiding **all closed** windows, then
   applies the existing `assemble_eq_off`. This is genuine neighborhood
   equality, not differentiation of pointwise EqOn at a window endpoint.
3. For a new critical point, preimage preservation and no-criticality in the
   modified open windows exclude the original open union. If it were on a
   window endpoint, pointwise off-union equality identifies its value, and the
   new MorseStrip's endpoint regularity gives a contradiction. Neighborhood
   equality then supplies the original criticality.
4. For an old critical point outside the open union, the **derived old** endpoint
   regularity excludes every closed window. Neighborhood equality transfers
   criticality and the actual Morse index.

The congruence steps reuse `MonotoneShift.isCriticalPointAt_congr_nhds` and
`MonotoneShift.morseIndex_congr_nhds`, the same actual APIs used by the previous
native substrip proof. Its outer-strip wrapper requires an outer MorseStrip
not present in this raw family; no additional such input was introduced here.
No Boundaryless instance on W or dimension gate is used.

## Selected receipts and safety

| Current module | Passing receipt |
|---|---|
| Both frozen Targets | `build/NativeFiniteRelativeCancelTarget-001.json` |
| Relative assembly and first raw Final | `build/NativeFiniteRelativeCancel-001.json` |
| Expanded relative original-data consumer | `build/NativeFiniteRelativeConsumer-001.json` |
| Checkpoint-1 all-owned gate | `build/AuditNativeFiniteRelative-001.json` |
| Actual endpoint/criticality/index Core | `build/NativeFiniteCriticalCore-002.json` |
| Exact remaining critical set/index Final | `build/NativeFiniteCriticalFinal-001.json` |
| Expanded critical-set original-data consumer | `build/NativeFiniteCriticalConsumer-001.json` |
| Final all-owned gate | `build/AuditNativeFiniteRelativeFinal-001.json` |

Both expanded consumers state all original D_i/F_i/p_i/q_i/hp_i/hq_i/epsilon/
good-pair/chart/gap inputs and expand the output clauses. No successful
per-pair function, relative equality or endpoint-regularity certificate is
supplied as a raw Final input.

The final gate counts Target 6, Relative 4, RelativeConsumer 2, CriticalCore 6,
CriticalFinal 1, CriticalConsumer 2, and zero declarations in each audit module:
**21 total**, including all private and generated declarations. It allows only
`propext`, `Classical.choice`, `Quot.sound` and rejects owned axioms, unsafe,
partial and implementedBy. Original module provenance and direct proof-term
consumption of the real relative producer, old assembly, D.neg and D.inStrip
also passed. All selected source builds have zero warnings.

The sole failed attempt, `build/NativeFiniteCriticalCore-001.json`, its full
log and source snapshot are preserved. A rewrite needed explicit unfolding of
preimage membership; the corrected source passed as Core002. No build hit
its watchdog and no killed gate was rerun unchanged.

Every compile used the official Lean **4.35.0 Release**, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, through this scope's wrapper with
240-second and 5 GiB RSS bounds. Version evidence is in
`provenance/lean-version.txt`; each JSON receipt binds the source, snapshot,
environment archive, full log, wrapper and compiled object and records RSS.

`RECEIPT.json` and `MANIFEST.json` seal the delivery. Reproduction is in
`REPRODUCE.md`; `python3 environment/verify_delivery.py` validates current
source/object/log/snapshot bindings, frozen Targets, gate coverage/counts,
read-only inputs and preserved failures without rebuilding dependencies.

## Provenance and honest residual

`provenance/ACTUAL_SUPPLIER.json` binds the root relative single-pair source
and actual imported object to `NativeRelativeCancelPairStrip-001.json`, exit 0.
The assignment explicitly authorizes this real producer while its separate
full gate is packaging; no review wait was inserted. Its proof dependencies
are also covered transitively by the std3 checks on the new theorems. The
reported relative-support pin is `b3e44ddee`; the previous finite packet's
reported host commit is `57cefbeea`. No Git inspection was performed.
`provenance/READ_ONLY_INPUTS.json` records the exact old finite Target/Core,
old substrip API, actual gradient-strip definition and supplier source reads.
All previous scopes retain their bytes.

There is no missing named proof input for either bounded raw Target. A given
finite raw pair family, smooth original g and disjoint closed windows remain
the honest hypotheses. Pair selection/window separation, marked handle trace
and realization comparisons, proper protected infinite scheduling, trading,
end improvements and normalization N remain separate. No locally finite or
proper patching was duplicated. DET, the same-W product and the original
Poincare theorem are not supplied by this finite packet. The native interfaces
remain Type 0; universe-polymorphic outer assembly remains separate.
